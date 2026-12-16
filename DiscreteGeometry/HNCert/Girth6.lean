/-
Fast girth-6 and McGee coloring-cover verification in pure Lean 4 (zero sorry, zero native_decide).
Uses depth-5 4-way trie (BT4), 654-bit adjacency bitmasks, Nat-packed colorings, S_3 edge pinning, and 1024-bit bad5 mask.
-/

import HNCert.Coloring

namespace HNCert

private theorem hasUndirEdge_comm {edges : List (Nat × Nat)} {u v : Nat} :
    hasUndirEdge edges u v = hasUndirEdge edges v u := by
  simp only [hasUndirEdge, Bool.or_comm]

-- 0. Depth-5 4-way trie (supports 0..1023 in 5 steps) and 2-bit packed Nat helpers

inductive BT4 (α : Type) where
  | empty : BT4 α
  | leaf : α → BT4 α
  | node : BT4 α → BT4 α → BT4 α → BT4 α → BT4 α

def bt4Get [Inhabited α] : BT4 α → Nat → Nat → α
  | .empty, _, _ => default
  | .leaf v, _, _ => v
  | .node _ _ _ _, 0, _ => default
  | .node a b c d, k + 1, u =>
    match u &&& 3 with
    | 0 => bt4Get a k (u >>> 2)
    | 1 => bt4Get b k (u >>> 2)
    | 2 => bt4Get c k (u >>> 2)
    | _ => bt4Get d k (u >>> 2)

def bt4SetBit : BT4 Nat → Nat → Nat → Nat → BT4 Nat
  | t, 0, _, bit =>
    let m := match t with | .leaf old => old | _ => 0
    .leaf (m ||| (1 <<< bit))
  | t, k + 1, u, bit =>
    let (a, b, c, d) := match t with | .node a b c d => (a, b, c, d) | _ => (.empty, .empty, .empty, .empty)
    match u &&& 3 with
    | 0 => .node (bt4SetBit a k (u >>> 2) bit) b c d
    | 1 => .node a (bt4SetBit b k (u >>> 2) bit) c d
    | 2 => .node a b (bt4SetBit c k (u >>> 2) bit) d
    | _ => .node a b c (bt4SetBit d k (u >>> 2) bit)

private theorem testBit_one_shiftLeft_eq {bit b : Nat} :
    (1 <<< bit).testBit b = true → b = bit := by
  intro h
  simp only [Nat.testBit_shiftLeft] at h
  by_cases hle : bit ≤ b
  · have hsub : Nat.testBit 1 (b - bit) = true := by simpa [hle] using h
    by_cases hne : b - bit = 0
    · omega
    · have hpow : 2 ≤ 2 ^ (b - bit) :=
        Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ b - bit))
      have hf : Nat.testBit 1 (b - bit) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega : 1 < 2) hpow)
      rw [hf] at hsub
      exact Bool.noConfusion hsub
  · simp [hle] at h

theorem bt4SetBit_sound (t : BT4 Nat) :
    ∀ k u v bit b, (bt4Get (bt4SetBit t k u bit) k v).testBit b = true →
      (bt4Get t k v).testBit b = true ∨ (b = bit ∧ u % 4 ^ k = v % 4 ^ k) := by
  intro k
  induction k generalizing t with
  | zero =>
    intro u v bit b h
    simp only [Nat.pow_zero, Nat.mod_one, and_true]
    cases t with
    | leaf old =>
      simp only [bt4SetBit, bt4Get, Nat.testBit_or] at h
      rcases Bool.or_eq_true_iff.mp h with hold | hbit
      · exact Or.inl hold
      · exact Or.inr (testBit_one_shiftLeft_eq hbit)
    | _ =>
      simp only [bt4SetBit, bt4Get, Nat.zero_or] at h
      exact Or.inr (testBit_one_shiftLeft_eq h)
  | succ k ih =>
    intro u v bit b h
    have h4mod : ∀ x, x &&& 3 = x % 4 := fun x => by
      simpa using Nat.and_two_pow_sub_one_eq_mod x 2
    have hshr : ∀ x, x >>> 2 = x / 4 := fun x => by simp [Nat.shiftRight_eq_div_pow]
    have hpow4 : 0 < 4 ^ k := Nat.pow_pos (by omega)
    have hmod_expand : ∀ x, x % 4 ^ (k + 1) = x % 4 + 4 * ((x / 4) % 4 ^ k) := by
      intro x
      have hx1 : x = 4 * (x / 4) + x % 4 := (Nat.div_add_mod x 4).symm
      have hx2 : x / 4 = 4 ^ k * ((x / 4) / 4 ^ k) + (x / 4) % 4 ^ k := (Nat.div_add_mod (x / 4) (4 ^ k)).symm
      have hlt : x % 4 + 4 * ((x / 4) % 4 ^ k) < 4 ^ (k + 1) := by
        have hm1 : x % 4 < 4 := Nat.mod_lt x (by omega)
        have hm2 : (x / 4) % 4 ^ k < 4 ^ k := Nat.mod_lt (x / 4) hpow4
        rw [Nat.pow_succ']
        omega
      have hx3 : x = 4 ^ (k + 1) * ((x / 4) / 4 ^ k) + (x % 4 + 4 * ((x / 4) % 4 ^ k)) := by
        calc
          x = 4 * (x / 4) + x % 4 := hx1
          _ = 4 * (4 ^ k * ((x / 4) / 4 ^ k) + (x / 4) % 4 ^ k) + x % 4 := by
            congr 2
          _ = (4 * 4 ^ k) * ((x / 4) / 4 ^ k) + (x % 4 + 4 * ((x / 4) % 4 ^ k)) := by
            rw [Nat.mul_add, ← Nat.mul_assoc]; omega
          _ = 4 ^ (k + 1) * ((x / 4) / 4 ^ k) + (x % 4 + 4 * ((x / 4) % 4 ^ k)) := by
            rw [← Nat.pow_succ']
      calc
        x % 4 ^ (k + 1) = (4 ^ (k + 1) * ((x / 4) / 4 ^ k) + (x % 4 + 4 * ((x / 4) % 4 ^ k))) % 4 ^ (k + 1) :=
          congrArg (· % 4 ^ (k + 1)) hx3
        _ = (x % 4 + 4 * ((x / 4) % 4 ^ k)) % 4 ^ (k + 1) := Nat.mul_add_mod _ _ _
        _ = x % 4 + 4 * ((x / 4) % 4 ^ k) := Nat.mod_eq_of_lt hlt
    have hsplit : ∀ x y, x % 4 = y % 4 → (x / 4) % 4 ^ k = (y / 4) % 4 ^ k → x % 4 ^ (k + 1) = y % 4 ^ (k + 1) := by
      intro x y hm hd
      rw [hmod_expand x, hmod_expand y, hm, hd]
    have hu4 : u &&& 3 < 4 := by rw [h4mod]; exact Nat.mod_lt u (by omega)
    have hv4 : v &&& 3 < 4 := by rw [h4mod]; exact Nat.mod_lt v (by omega)
    cases t with
    | empty =>
      dsimp only [bt4SetBit] at h
      rcases (by omega : u &&& 3 = 0 ∨ u &&& 3 = 1 ∨ u &&& 3 = 2 ∨ u &&& 3 = 3) with hu | hu | hu | hu <;>
        rcases (by omega : v &&& 3 = 0 ∨ v &&& 3 = 1 ∨ v &&& 3 = 2 ∨ v &&& 3 = 3) with hv | hv | hv | hv <;>
        simp [hu, hv, bt4Get] at h
      all_goals
        have hih := ih _ _ _ _ _ h
        rcases hih with hold | ⟨hbeq, hmod⟩
        · simp [bt4Get] at hold
        · refine Or.inr ⟨hbeq, hsplit u v ?_ ?_⟩
          · rw [← h4mod u, ← h4mod v, hu, hv]
          · simpa [hshr] using hmod
    | leaf _ =>
      dsimp only [bt4SetBit] at h
      rcases (by omega : u &&& 3 = 0 ∨ u &&& 3 = 1 ∨ u &&& 3 = 2 ∨ u &&& 3 = 3) with hu | hu | hu | hu <;>
        rcases (by omega : v &&& 3 = 0 ∨ v &&& 3 = 1 ∨ v &&& 3 = 2 ∨ v &&& 3 = 3) with hv | hv | hv | hv <;>
        simp [hu, hv, bt4Get] at h
      all_goals
        have hih := ih _ _ _ _ _ h
        rcases hih with hold | ⟨hbeq, hmod⟩
        · simp [bt4Get] at hold
        · refine Or.inr ⟨hbeq, hsplit u v ?_ ?_⟩
          · rw [← h4mod u, ← h4mod v, hu, hv]
          · simpa [hshr] using hmod
    | node a0 b0 c0 d0 =>
      dsimp only [bt4SetBit] at h
      rcases (by omega : u &&& 3 = 0 ∨ u &&& 3 = 1 ∨ u &&& 3 = 2 ∨ u &&& 3 = 3) with hu | hu | hu | hu <;>
        rcases (by omega : v &&& 3 = 0 ∨ v &&& 3 = 1 ∨ v &&& 3 = 2 ∨ v &&& 3 = 3) with hv | hv | hv | hv <;>
        simp [hu, hv, bt4Get] at h
      all_goals
        first
        | exact Or.inl (by simpa [bt4Get, hv] using h)
        | (have hih := ih _ _ _ _ _ h
           rcases hih with hold | ⟨hbeq, hmod⟩
           · exact Or.inl (by simp [bt4Get, hv, hold])
           · refine Or.inr ⟨hbeq, hsplit u v ?_ ?_⟩
             · rw [← h4mod u, ← h4mod v, hu, hv]
             · simpa [hshr] using hmod)

def buildBT4Mask : List (Nat × Nat) → BT4 Nat
  | [] => .empty
  | (u, v) :: rest => bt4SetBit (bt4SetBit (buildBT4Mask rest) 5 u v) 5 v u

theorem buildBT4Mask_sound (edges : List (Nat × Nat))
    (hbd : edges.all (fun p => p.1 < 1024 && p.2 < 1024) = true) :
    ∀ u v, u < 1024 → (bt4Get (buildBT4Mask edges) 5 u).testBit v = true →
      hasUndirEdge edges u v = true := by
  induction edges with
  | nil =>
    intro u v _ h
    simp [buildBT4Mask, bt4Get] at h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro u v hu h
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbd
    obtain ⟨⟨ha, hb⟩, hrest⟩ := hbd
    have h4 : 4 ^ 5 = 1024 := by decide
    rcases bt4SetBit_sound _ 5 b u a v h with h2 | ⟨hva, hmod⟩
    · rcases bt4SetBit_sound _ 5 a u b v h2 with h4_bt | ⟨hvb, hmod2⟩
      · have hr := ih hrest u v hu h4_bt
        simp only [hasUndirEdge, Bool.or_eq_true, List.contains_iff_mem] at hr ⊢
        rcases hr with hl | hr
        · exact Or.inl (List.Mem.tail _ hl)
        · exact Or.inr (List.Mem.tail _ hr)
      · subst hvb
        rw [h4, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt ha] at hmod2
        subst hmod2
        simp [hasUndirEdge]
    · subst hva
      rw [h4, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hb] at hmod
      subst hmod
      simp [hasUndirEdge]

def maskOfList : List Nat → Nat
  | [] => 0
  | x :: xs => maskOfList xs ||| (1 <<< x)

theorem mem_imp_maskOfList_testBit {x : Nat} {xs : List Nat} (hx : x ∈ xs) :
    (maskOfList xs).testBit x = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [maskOfList, Nat.testBit_or]
    rcases List.mem_cons.mp hx with rfl | hmem
    · simp [Nat.testBit_shiftLeft]
    · simp [ih hmem]

theorem and_pred_eq_zero_unique (m : Nat) :
    ∀ b d, m &&& (m - 1) = 0 → m.testBit b = true → m.testBit d = true → b = d := by
  intro b d hand hb hd
  induction b generalizing m d with
  | zero =>
    cases d with
    | zero => rfl
    | succ d' =>
      have hm1 : m % 2 = 1 := by simp [Nat.testBit, Nat.and_one_is_mod] at hb; omega
      have hm_div : (m - 1) / 2 = m / 2 := by omega
      have ht1 : (m - 1).testBit (d' + 1) = m.testBit (d' + 1) := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hfn : ∀ x, x / 2 ^ (d' + 1) = (x / 2) / 2 ^ d' := fun x => by
          rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
        rw [hfn (m - 1), hfn m, hm_div]
      have hz := congrArg (fun x => x.testBit (d' + 1)) hand
      simp only [Nat.testBit_and, Nat.zero_testBit] at hz
      rw [ht1, hd] at hz
      exact absurd hz (by decide)
  | succ b' ih =>
    cases d with
    | zero =>
      have hm1 : m % 2 = 1 := by simp [Nat.testBit, Nat.and_one_is_mod] at hd; omega
      have hm_div : (m - 1) / 2 = m / 2 := by omega
      have ht1 : (m - 1).testBit (b' + 1) = m.testBit (b' + 1) := by
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hfn : ∀ x, x / 2 ^ (b' + 1) = (x / 2) / 2 ^ b' := fun x => by
          rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
        rw [hfn (m - 1), hfn m, hm_div]
      have hz := congrArg (fun x => x.testBit (b' + 1)) hand
      simp only [Nat.testBit_and, Nat.zero_testBit] at hz
      rw [ht1, hb] at hz
      exact absurd hz (by decide)
    | succ d' =>
      by_cases hm0 : m % 2 = 1
      · have hm_div : (m - 1) / 2 = m / 2 := by omega
        have ht1 : (m - 1).testBit (b' + 1) = m.testBit (b' + 1) := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hfn : ∀ x, x / 2 ^ (b' + 1) = (x / 2) / 2 ^ b' := fun x => by
            rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
          rw [hfn (m - 1), hfn m, hm_div]
        have hz := congrArg (fun x => x.testBit (b' + 1)) hand
        simp only [Nat.testBit_and, Nat.zero_testBit] at hz
        rw [ht1, hb] at hz
        exact absurd hz (by decide)
      · have hm_pos : m > 0 := by
          by_cases h0 : m = 0
          · rw [h0] at hb; simp at hb
          · omega
        have heven : m % 2 = 0 := by omega
        have hm1_div : (m - 1) / 2 = m / 2 - 1 := by omega
        have hand' : (m / 2) &&& (m / 2 - 1) = 0 := by
          apply Nat.eq_of_testBit_eq
          intro k
          have hz := congrArg (fun x => x.testBit (k + 1)) hand
          simp only [Nat.testBit_and, Nat.zero_testBit] at hz
          have hshift : ∀ x, x.testBit (k + 1) = (x / 2).testBit k := fun x => by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', Nat.div_div_eq_div_mul]
          rw [hshift m, hshift (m - 1), hm1_div] at hz
          simpa [Nat.testBit_and, Nat.zero_testBit] using hz
        have hb' : (m / 2).testBit b' = true := by
          simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', Nat.div_div_eq_div_mul] using hb
        have hd' : (m / 2).testBit d' = true := by
          simpa [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ', Nat.div_div_eq_div_mul] using hd
        exact congrArg Nat.succ (ih (m / 2) d' hand' hb' hd')

-- 1. Verified girth >= 6 checker via BT4 (List Nat × Nat) bitmasks

def checkAdjBT4 (n : Nat) (edges : List (Nat × Nat)) (adjBT : BT4 (List Nat × Nat)) : Bool :=
  edges.all (fun (u, v) =>
    u < v && v < n &&
    (bt4Get adjBT 5 u).1.contains v && (bt4Get adjBT 5 v).1.contains u) &&
  (List.range n).all (fun u =>
    let r := bt4Get adjBT 5 u
    maskOfList r.1 == r.2)

theorem checkAdjBT4_sound {n : Nat} {edges : List (Nat × Nat)} {adjBT : BT4 (List Nat × Nat)}
    (h : checkAdjBT4 n edges adjBT = true) :
    ∀ {u v : Nat}, hasUndirEdge edges u v = true →
      u < n ∧ v < n ∧
      v ∈ (bt4Get adjBT 5 u).1 ∧ u ∈ (bt4Get adjBT 5 v).1 ∧
      (bt4Get adjBT 5 u).2.testBit v = true ∧ (bt4Get adjBT 5 v).2.testBit u = true := by
  intro u v he
  simp only [checkAdjBT4, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    List.mem_range, beq_iff_eq] at h
  obtain ⟨hedge, hmask⟩ := h
  simp only [hasUndirEdge, Bool.or_eq_true, List.contains_iff_mem] at he
  rcases he with hmem | hmem
  · have hm := hedge (u, v) hmem
    dsimp only at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨huv, hvn⟩, hvu_mem⟩, huv_mem⟩ := hm
    have hun : u < n := by omega
    have hmu := hmask u hun
    have hmv := hmask v hvn
    exact ⟨hun, hvn, hvu_mem, huv_mem,
      hmu ▸ mem_imp_maskOfList_testBit hvu_mem,
      hmv ▸ mem_imp_maskOfList_testBit huv_mem⟩
  · have hm := hedge (v, u) hmem
    dsimp only at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨⟨⟨hvu, hun⟩, huv_mem⟩, hvu_mem⟩ := hm
    have hvn : v < n := by omega
    have hmu := hmask u hun
    have hmv := hmask v hvn
    exact ⟨hun, hvn, hvu_mem, huv_mem,
      hmu ▸ mem_imp_maskOfList_testBit hvu_mem,
      hmv ▸ mem_imp_maskOfList_testBit huv_mem⟩

def checkNoTriangleBT4 (edges : List (Nat × Nat)) (adjBT : BT4 (List Nat × Nat)) : Bool :=
  edges.all fun (a, b) => ((bt4Get adjBT 5 a).2 &&& (bt4Get adjBT 5 b).2) == 0

theorem checkNoTriangleBT4_sound {n : Nat} {edges : List (Nat × Nat)} {adjBT : BT4 (List Nat × Nat)}
    (hadj : checkAdjBT4 n edges adjBT = true)
    (htri : checkNoTriangleBT4 edges adjBT = true) :
    ∀ a b c, hasUndirEdge edges a b = true →
      hasUndirEdge edges b c = true → hasUndirEdge edges c a = true → False := by
  simp only [checkNoTriangleBT4, List.all_eq_true, beq_iff_eq] at htri
  intro a b c hab hbc hca
  have hc2 := checkAdjBT4_sound hadj hbc
  have hc3 := checkAdjBT4_sound hadj hca
  simp only [hasUndirEdge, Bool.or_eq_true, List.contains_iff_mem] at hab
  have hand_zero : (bt4Get adjBT 5 a).2 &&& (bt4Get adjBT 5 b).2 = 0 := by
    rcases hab with hmem | hmem
    · exact htri (a, b) hmem
    · rw [Nat.and_comm]; exact htri (b, a) hmem
  have hz := congrArg (fun x => x.testBit c) hand_zero
  simp only [Nat.testBit_and, Nat.zero_testBit] at hz
  rw [hc3.2.2.2.2.2, hc2.2.2.2.2.1] at hz
  exact Bool.noConfusion hz

def checkNoC4BT4 (n : Nat) (adjBT : BT4 (List Nat × Nat)) : Bool :=
  (List.range n).all fun a =>
    let rA := bt4Get adjBT 5 a
    rA.1.all fun b =>
      (bt4Get adjBT 5 b).1.all fun c =>
        if a < c then
          let m := rA.2 &&& (bt4Get adjBT 5 c).2
          m == 0 || (m &&& (m - 1)) == 0
        else true

theorem checkNoC4BT4_sound {n : Nat} {edges : List (Nat × Nat)} {adjBT : BT4 (List Nat × Nat)}
    (hadj : checkAdjBT4 n edges adjBT = true)
    (hc4 : checkNoC4BT4 n adjBT = true) :
    ∀ a b c d, a ≠ c → b ≠ d →
      hasUndirEdge edges a b = true → hasUndirEdge edges b c = true →
      hasUndirEdge edges c d = true → hasUndirEdge edges d a = true → False := by
  simp only [checkNoC4BT4, List.all_eq_true, List.mem_range] at hc4
  suffices aux : ∀ a b c d, a < c → b ≠ d →
      hasUndirEdge edges a b = true → hasUndirEdge edges b c = true →
      hasUndirEdge edges c d = true → hasUndirEdge edges d a = true → False by
    intro a b c d hac hbd hab hbc hcd hda
    rcases Nat.lt_trichotomy a c with hlt | heq | hgt
    · exact aux a b c d hlt hbd hab hbc hcd hda
    · exact absurd heq hac
    · exact aux c b a d hgt hbd (hasUndirEdge_comm.trans hbc) (hasUndirEdge_comm.trans hab)
        (hasUndirEdge_comm.trans hda) (hasUndirEdge_comm.trans hcd)
  intro a b c d hlt hbd hab hbc hcd hda
  have ha := checkAdjBT4_sound hadj hab
  have hb := checkAdjBT4_sound hadj hbc
  have hc := checkAdjBT4_sound hadj hcd
  have hd := checkAdjBT4_sound hadj hda
  have hm := hc4 a ha.1 b ha.2.2.1 c hb.2.2.1
  simp only [hlt, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hm
  have htb : ((bt4Get adjBT 5 a).2 &&& (bt4Get adjBT 5 c).2).testBit b = true := by
    simp only [Nat.testBit_and, ha.2.2.2.2.1, hb.2.2.2.2.2, Bool.and_self]
  have htd : ((bt4Get adjBT 5 a).2 &&& (bt4Get adjBT 5 c).2).testBit d = true := by
    simp only [Nat.testBit_and, hd.2.2.2.2.2, hc.2.2.2.2.1, Bool.and_self]
  rcases hm with hm0 | hm1
  · rw [hm0] at htb; simp at htb
  · exact hbd (and_pred_eq_zero_unique ((bt4Get adjBT 5 a).2 &&& (bt4Get adjBT 5 c).2) b d hm1 htb htd)

def checkNoC5SliceBT4 (edgesSlice : List (Nat × Nat)) (adjBT : BT4 (List Nat × Nat)) : Bool :=
  edgesSlice.all fun (c, d) =>
    let rC := bt4Get adjBT 5 c
    let rD := bt4Get adjBT 5 d
    rC.1.all fun b =>
      if b == d then true
      else (bt4Get adjBT 5 b).1.all fun a =>
        if a == c || a == d then true
        else ((bt4Get adjBT 5 a).2 &&& rD.2) == 0

theorem checkNoC5BT4_sound {n : Nat} {edges : List (Nat × Nat)} {adjBT : BT4 (List Nat × Nat)}
    (hadj : checkAdjBT4 n edges adjBT = true)
    (hc5 : checkNoC5SliceBT4 edges adjBT = true) :
    ∀ a b c d e, a ≠ c → a ≠ d → b ≠ d → b ≠ e → c ≠ e →
      hasUndirEdge edges a b = true → hasUndirEdge edges b c = true →
      hasUndirEdge edges c d = true → hasUndirEdge edges d e = true →
      hasUndirEdge edges e a = true → False := by
  simp only [checkNoC5SliceBT4, List.all_eq_true] at hc5
  suffices aux : ∀ c d b a e,
      (c, d) ∈ edges →
      a ≠ c → a ≠ d → b ≠ d →
      hasUndirEdge edges a b = true → hasUndirEdge edges b c = true →
      hasUndirEdge edges d e = true → hasUndirEdge edges e a = true → False by
    intro a b c d e hac had hbd hbe hce hab hbc hcd hde hea
    have hcd_mem := hcd
    simp only [hasUndirEdge, Bool.or_eq_true, List.contains_iff_mem] at hcd_mem
    rcases hcd_mem with hmem | hmem
    · exact aux c d b a e hmem hac had hbd hab hbc hde hea
    · exact aux d c e a b hmem had hac hce.symm
        (hasUndirEdge_comm.trans hea) (hasUndirEdge_comm.trans hde)
        (hasUndirEdge_comm.trans hbc) (hasUndirEdge_comm.trans hab)
  intro c d b a e hcd_mem hac had hbd hab hbc hde hea
  have ha := checkAdjBT4_sound hadj hab
  have hb := checkAdjBT4_sound hadj hbc
  have hd := checkAdjBT4_sound hadj hde
  have he := checkAdjBT4_sound hadj hea
  have h1 := hc5 (c, d) hcd_mem b hb.2.2.2.1
  have hbd_f : (b == d) = false := beq_false_of_ne hbd
  simp only [hbd_f, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
  have h2 := h1 a ha.2.2.2.1
  have hac_f : (a == c) = false := beq_false_of_ne hac
  have had_f : (a == d) = false := beq_false_of_ne had
  simp only [hac_f, had_f, Bool.or_self, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h2
  have hz := congrArg (fun x => x.testBit e) h2
  simp only [Nat.testBit_and, Nat.zero_testBit, he.2.2.2.2.2, hd.2.2.2.2.1, Bool.and_self] at hz
  exact Bool.noConfusion hz

def checkCycle6 (edges : List (Nat × Nat)) (v0 v1 v2 v3 v4 v5 : Nat) : Bool :=
  let vs := [v0, v1, v2, v3, v4, v5]
  vs.Nodup &&
  hasUndirEdge edges v0 v1 && hasUndirEdge edges v1 v2 &&
  hasUndirEdge edges v2 v3 && hasUndirEdge edges v3 v4 &&
  hasUndirEdge edges v4 v5 && hasUndirEdge edges v5 v0

-- 2. Nat-packed k-coloring checker (O(1) mpz shifts)

@[inline] def get2b (m i : Nat) : Nat := (m >>> (2 * i)) &&& 3
@[inline] def set2b (m v col : Nat) : Nat := m ||| (col <<< (2 * v))

theorem get2b_set2b {m v col i : Nat} (hcol : col < 4) (hzero : get2b m v = 0) :
    get2b (set2b m v col) i = if i = v then col else get2b m i := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 2
  · have h3 : Nat.testBit 3 k = true := by rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide
    simp only [get2b, set2b, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, h3, Bool.and_true]
    by_cases hiv : i = v
    · subst hiv
      have hz : Nat.testBit m (2 * i + k) = false := by
        have := congrArg (fun x => Nat.testBit x k) hzero
        simpa [get2b, Nat.testBit_and, Nat.testBit_shiftRight, h3] using this
      simp [hz]
    · simp only [hiv, ite_false]
      have hge : ¬ (2 * v ≤ 2 * i + k) ∨ 2 ≤ 2 * i + k - 2 * v := by omega
      rcases hge with hlt | hbig
      · simp [hlt, h3]
      · have hpow : 4 ≤ 2 ^ (2 * i + k - 2 * v) :=
          Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hbig)
        have hc : Nat.testBit col (2 * i + k - 2 * v) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcol hpow)
        simp [hc, h3]
  · have hk2 : 2 ≤ k := by omega
    have hpow : 4 ≤ 2 ^ k := Nat.le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk2)
    have hc : Nat.testBit col k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hcol hpow)
    have h3 : Nat.testBit 3 k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) hpow)
    split <;> simp [get2b, Nat.testBit_and, h3, hc]

def checkColoringMask (n k : Nat) (edges : List (Nat × Nat)) (colMask : Nat) : Bool :=
  (k ≤ 4) &&
  (List.range n).all (fun v => decide (get2b colMask v < k)) &&
  edges.all (fun p => p.1 < n && p.2 < n && (get2b colMask p.1 != get2b colMask p.2))

theorem checkColoringMask_sound {n k : Nat} {edges : List (Nat × Nat)} {colMask : Nat}
    (h : checkColoringMask n k edges colMask = true) :
    Colorable n k edges := by
  simp only [checkColoringMask, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨_, hbd⟩, hed⟩ := h
  refine ⟨fun v => if v < n then get2b colMask v else 0, ?_, ?_⟩
  · intro v hv
    simp [hv, hbd v hv]
  · intro e he
    have hhe := hed e he
    simp only [hhe.1.1, hhe.1.2, ite_true]
    exact hhe.2

-- 3. Lemma 11.4 + 1024-bit base-4 bad5 mask + S_3 pinning + early-pruned DFS

def step9 (anc prev : Nat) (k : Nat → Bool) : Bool :=
  (anc != 0 && prev != 0 && k 0) ||
  (anc != 1 && prev != 1 && k 1) ||
  (anc != 2 && prev != 2 && k 2)

def canColorCycle9 (ca cb cc cd ce : Nat) : Bool :=
  [0, 1, 2].any fun y0 => (y0 != ca) &&
  step9 cb y0 fun y1 =>
  step9 cc y1 fun y2 =>
  step9 cd y2 fun y3 =>
  step9 ca y3 fun y4 =>
  step9 cb y4 fun y5 =>
  step9 cc y5 fun y6 =>
  step9 cd y6 fun y7 =>
    [0, 1, 2].any fun y8 => (y8 != ce) && (y8 != y7) && (y8 != y0)

theorem step9_sound {anc prev y : Nat} {k : Nat → Bool}
    (hy : y < 3) (ha : y ≠ anc) (hp : y ≠ prev) (hk : k y = true) :
    step9 anc prev k = true := by
  rcases (by omega : y = 0 ∨ y = 1 ∨ y = 2) with rfl | rfl | rfl
  · simp [step9, bne_iff_ne, Ne.symm ha, Ne.symm hp, hk]
  · simp [step9, bne_iff_ne, Ne.symm ha, Ne.symm hp, hk]
  · simp [step9, bne_iff_ne, Ne.symm ha, Ne.symm hp, hk]

theorem canColorCycle9_sound {ca cb cc cd ce y0 y1 y2 y3 y4 y5 y6 y7 y8 : Nat}
    (hy0 : y0 < 3) (hy1 : y1 < 3) (hy2 : y2 < 3) (hy3 : y3 < 3)
    (hy4 : y4 < 3) (hy5 : y5 < 3) (hy6 : y6 < 3) (hy7 : y7 < 3) (hy8 : y8 < 3)
    (ha0 : y0 ≠ ca) (ha1 : y1 ≠ cb) (ha2 : y2 ≠ cc) (ha3 : y3 ≠ cd)
    (ha4 : y4 ≠ ca) (ha5 : y5 ≠ cb) (ha6 : y6 ≠ cc) (ha7 : y7 ≠ cd) (ha8 : y8 ≠ ce)
    (he01 : y1 ≠ y0) (he12 : y2 ≠ y1) (he23 : y3 ≠ y2) (he34 : y4 ≠ y3)
    (he45 : y5 ≠ y4) (he56 : y6 ≠ y5) (he67 : y7 ≠ y6) (he78 : y8 ≠ y7) (he80 : y8 ≠ y0) :
    canColorCycle9 ca cb cc cd ce = true := by
  dsimp only [canColorCycle9]
  rw [List.any_eq_true]
  refine ⟨y0, ?_, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ha0, ?_⟩⟩
  · rcases (by omega : y0 = 0 ∨ y0 = 1 ∨ y0 = 2) with rfl | rfl | rfl <;> simp
  · refine step9_sound hy1 ha1 he01 (step9_sound hy2 ha2 he12 (step9_sound hy3 ha3 he23
      (step9_sound hy4 ha4 he34 (step9_sound hy5 ha5 he45 (step9_sound hy6 ha6 he56
      (step9_sound hy7 ha7 he67 ?_))))))
    rw [List.any_eq_true]
    refine ⟨y8, ?_, by simp [bne_iff_ne, ha8, he78, he80]⟩
    rcases (by omega : y8 = 0 ∨ y8 = 1 ∨ y8 = 2) with rfl | rfl | rfl <;> simp

def bad5Mask4 : Nat :=
  20065826040452474621738395244141115820123061381619162977212070095324448220432589806036630768881181530869130096998463189418656053728402986056578277759956515446887470843866535609241363447632492891173086560257

@[inline] def bad5Bit4 (ca cb cc cd ce : Nat) : Bool :=
  ((bad5Mask4 >>> ((ca <<< 8) ||| (cb <<< 6) ||| (cc <<< 4) ||| (cd <<< 2) ||| ce)) &&& 1) == 1

private theorem bad5Mask4_sound :
    ([0, 1, 2].all fun ca => [0, 1, 2].all fun cb => [0, 1, 2].all fun cc =>
      [0, 1, 2].all fun cd => [0, 1, 2].all fun ce =>
        !(bad5Bit4 ca cb cc cd ce) || !(canColorCycle9 ca cb cc cd ce)) = true := by
  decide

theorem bad5Bit4_eq_false {ca cb cc cd ce : Nat}
    (ha : ca < 3) (hb : cb < 3) (hc : cc < 3) (hd : cd < 3) (he : ce < 3)
    (hbit : bad5Bit4 ca cb cc cd ce = true) :
    canColorCycle9 ca cb cc cd ce = false := by
  have h := bad5Mask4_sound
  simp only [List.all_eq_true] at h
  have h1 := h ca (by rcases (by omega : ca = 0 ∨ ca = 1 ∨ ca = 2) with rfl | rfl | rfl <;> simp)
    cb (by rcases (by omega : cb = 0 ∨ cb = 1 ∨ cb = 2) with rfl | rfl | rfl <;> simp)
    cc (by rcases (by omega : cc = 0 ∨ cc = 1 ∨ cc = 2) with rfl | rfl | rfl <;> simp)
    cd (by rcases (by omega : cd = 0 ∨ cd = 1 ∨ cd = 2) with rfl | rfl | rfl <;> simp)
    ce (by rcases (by omega : ce = 0 ∨ ce = 1 ∨ ce = 2) with rfl | rfl | rfl <;> simp)
  simp only [hbit, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h1
  exact h1

theorem validColoring_pin_edge {n : Nat} {edges : List (Nat × Nat)} {c : Nat → Nat}
    (hc : ValidColoring n 3 edges c)
    (hed_bd : edges.all (fun p => p.1 < n && p.2 < n) = true)
    {u0 u1 : Nat} (hu0 : u0 < n) (hu1 : u1 < n)
    (he : hasUndirEdge edges u0 u1 = true) :
    ∃ c' : Nat → Nat, ValidColoring n 3 edges c' ∧ c' u0 = 0 ∧ c' u1 = 1 := by
  have hne : c u0 ≠ c u1 := validColoring_undir_ne hc he
  have h0 : c u0 < 3 := hc.1 u0 hu0
  have h1 : c u1 < 3 := hc.1 u1 hu1
  let σ : Nat → Nat := fun x => if x == c u0 then 0 else if x == c u1 then 1 else 2
  refine ⟨fun v => σ (c v), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro v _
    dsimp only [σ]
    split
    · omega
    · split <;> omega
  · intro e hee
    have hne12 : c e.1 ≠ c e.2 := hc.2 e hee
    have hep := List.all_eq_true.mp hed_bd e hee
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hep
    intro heq
    have hbd1 : c e.1 < 3 := hc.1 e.1 hep.1
    have hbd2 : c e.2 < 3 := hc.1 e.2 hep.2
    dsimp only [σ] at heq
    rcases (by omega : c u0 = 0 ∨ c u0 = 1 ∨ c u0 = 2) with a0 | a1 | a2 <;>
      rcases (by omega : c u1 = 0 ∨ c u1 = 1 ∨ c u1 = 2) with b0 | b1 | b2 <;>
      rcases (by omega : c e.1 = 0 ∨ c e.1 = 1 ∨ c e.1 = 2) with x0 | x1 | x2 <;>
      rcases (by omega : c e.2 = 0 ∨ c e.2 = 1 ∨ c e.2 = 2) with y0 | y1 | y2 <;>
      simp_all
  · simp [σ]
  · simp [σ, hne.symm]

def dfsOk4 (backOf : Nat → List Nat) (atOf : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat)) :
    Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, v, cur =>
    let back := backOf v
    [0, 1, 2].all fun col =>
      if back.any (fun u => get2b cur u == col) then true
      else
        let cur2 := set2b cur v col
        let atOk := (atOf v).all fun (_, a, b, c0, d, e) =>
          !bad5Bit4 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d) (get2b cur2 e)
        if !atOk then true
        else dfsOk4 backOf atOf fuel (v + 1) cur2

def collectAtDepth (backOf : Nat → List Nat) (atOf : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat)) :
    Nat → Nat → Nat → List Nat
  | 0, _, cur => [cur]
  | d + 1, v, cur =>
    let back := backOf v
    [0, 1, 2].flatMap fun col =>
      if back.any (fun u => get2b cur u == col) then []
      else
        let cur2 := set2b cur v col
        let atOk := (atOf v).all fun (_, a, b, c0, d0, e) =>
          !bad5Bit4 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d0) (get2b cur2 e)
        if !atOk then []
        else collectAtDepth backOf atOf d (v + 1) cur2

theorem dfsOk4_of_collect (backOf : Nat → List Nat) (atOf : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat)) :
    ∀ d fuel v cur,
      ((collectAtDepth backOf atOf d v cur).all (dfsOk4 backOf atOf fuel (v + d))) = true →
      dfsOk4 backOf atOf (d + fuel) v cur = true := by
  intro d
  induction d with
  | zero =>
    intro fuel v cur h
    simpa [collectAtDepth, Nat.zero_add, Nat.add_zero] using h
  | succ d ih =>
    intro fuel v cur h
    rw [Nat.succ_add]
    simp only [dfsOk4, List.all_eq_true]
    intro col hcol
    simp only [collectAtDepth, List.all_eq_true, List.mem_flatMap] at h
    split
    · rfl
    · split
      · rfl
      · rename_i hback_f hat_f
        have hsub : (collectAtDepth backOf atOf d (v + 1) (set2b cur v col)).all
            (dfsOk4 backOf atOf fuel ((v + 1) + d)) = true := by
          rw [List.all_eq_true]
          intro m hm
          have hres := h m ⟨col, hcol, by simp [hback_f, hat_f, hm]⟩
          rwa [show v + (d + 1) = (v + 1) + d by omega] at hres
        exact ih fuel (v + 1) (set2b cur v col) hsub

theorem dfsOk4_sound
    (backOf : Nat → List Nat)
    (atOf : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat))
    (c : Nat → Nat)
    (hc_bd : ∀ i < 24, c i < 3)
    (hc_ed : ∀ i < 24, ∀ w ∈ backOf i, w < i ∧ c w ≠ c i)
    (hc_at : ∀ i < 24, ∀ t ∈ atOf i,
      t.2.1 ≤ i ∧ t.2.2.1 ≤ i ∧ t.2.2.2.1 ≤ i ∧ t.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2 ≤ i ∧
      canColorCycle9 (c t.2.1) (c t.2.2.1) (c t.2.2.2.1) (c t.2.2.2.2.1) (c t.2.2.2.2.2) = true) :
    ∀ fuel v cur,
      v + fuel = 24 → (∀ i ≥ v, get2b cur i = 0) → (∀ i < v, get2b cur i = c i) →
      dfsOk4 backOf atOf fuel v cur = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ h
    simp [dfsOk4] at h
  | succ fuel ih =>
    intro v cur hv hzero hcur h
    have hv24 : v < 24 := by omega
    have hcv : c v < 3 := hc_bd v hv24
    simp only [dfsOk4, List.all_eq_true] at h
    have hc_in : c v ∈ [0, 1, 2] := by
      rcases (by omega : c v = 0 ∨ c v = 1 ∨ c v = 2) with hc0 | hc1 | hc2 <;> simp_all
    have hbr := h (c v) hc_in
    have hback_f : ((backOf v).any fun u => get2b cur u == c v) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      rw [List.any_eq_true] at htrue
      obtain ⟨w, hw_mem, hweq⟩ := htrue
      have ⟨hwlt, hwne⟩ := hc_ed v hv24 w hw_mem
      have hgw := hcur w hwlt
      simp only [beq_iff_eq] at hweq
      exact hwne (hgw.symm.trans hweq)
    rw [hback_f] at hbr
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr
    let cur2 := set2b cur v (c v)
    have hcur2_lt : ∀ i < v + 1, get2b cur2 i = c i := by
      intro i hi
      rw [get2b_set2b (by omega) (hzero v (Nat.le_refl v))]
      by_cases hiv : i = v
      · simp [hiv]
      · simp [hiv, hcur i (by omega)]
    have hzero2 : ∀ i ≥ v + 1, get2b cur2 i = 0 := by
      intro i hi
      rw [get2b_set2b (by omega) (hzero v (Nat.le_refl v))]
      simp [show i ≠ v by omega, hzero i (by omega)]
    have hat_t : ((atOf v).all fun (_, a, b, c0, d, e) =>
        !bad5Bit4 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d) (get2b cur2 e)) = true := by
      rw [List.all_eq_true]
      intro t ht
      rcases t with ⟨baseV, a, b, c0, d, e⟩
      obtain ⟨ha, hb, hc0, hd, he, hcan⟩ := hc_at v hv24 (baseV, a, b, c0, d, e) ht
      dsimp only at ha hb hc0 hd he hcan ⊢
      rw [hcur2_lt a (by omega), hcur2_lt b (by omega), hcur2_lt c0 (by omega),
          hcur2_lt d (by omega), hcur2_lt e (by omega)]
      by_cases hbad : bad5Bit4 (c a) (c b) (c c0) (c d) (c e) = true
      · have hfalse := bad5Bit4_eq_false
          (hc_bd a (by omega)) (hc_bd b (by omega)) (hc_bd c0 (by omega))
          (hc_bd d (by omega)) (hc_bd e (by omega)) hbad
        rw [hcan] at hfalse
        exact Bool.noConfusion hfalse
      · simp [hbad]
    rw [hat_t] at hbr
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbr
    exact ih (v + 1) cur2 (by omega) hzero2 hcur2_lt hbr

def checkAttEntryBT (n : Nat) (edgeMask : BT4 Nat) (order : Array Nat)
    (t : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let (baseV, a, b, c0, d, e) := t
  let va := order[a]!
  let vb := order[b]!
  let vc := order[c0]!
  let vd := order[d]!
  let ve := order[e]!
  (baseV + 8 < n) &&
  (bt4Get edgeMask 5 (baseV + 0)).testBit va &&
  (bt4Get edgeMask 5 (baseV + 1)).testBit vb &&
  (bt4Get edgeMask 5 (baseV + 2)).testBit vc &&
  (bt4Get edgeMask 5 (baseV + 3)).testBit vd &&
  (bt4Get edgeMask 5 (baseV + 4)).testBit va &&
  (bt4Get edgeMask 5 (baseV + 5)).testBit vb &&
  (bt4Get edgeMask 5 (baseV + 6)).testBit vc &&
  (bt4Get edgeMask 5 (baseV + 7)).testBit vd &&
  (bt4Get edgeMask 5 (baseV + 8)).testBit ve &&
  (bt4Get edgeMask 5 (baseV + 0)).testBit (baseV + 1) &&
  (bt4Get edgeMask 5 (baseV + 1)).testBit (baseV + 2) &&
  (bt4Get edgeMask 5 (baseV + 2)).testBit (baseV + 3) &&
  (bt4Get edgeMask 5 (baseV + 3)).testBit (baseV + 4) &&
  (bt4Get edgeMask 5 (baseV + 4)).testBit (baseV + 5) &&
  (bt4Get edgeMask 5 (baseV + 5)).testBit (baseV + 6) &&
  (bt4Get edgeMask 5 (baseV + 6)).testBit (baseV + 7) &&
  (bt4Get edgeMask 5 (baseV + 7)).testBit (baseV + 8) &&
  (bt4Get edgeMask 5 (baseV + 8)).testBit (baseV + 0)

def checkMcGeeDfsMeta (n : Nat) (edges : List (Nat × Nat)) (order : Array Nat)
    (backOf : Nat → List Nat) (atOf : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat)) : Bool :=
  let edgeMask := buildBT4Mask edges
  (24 ≤ n) && (n ≤ 1024) &&
  (order.size == 24) &&
  edges.all (fun p => p.1 < n && p.2 < n) &&
  (List.range 24).all (fun i => order[i]! < n) &&
  (bt4Get edgeMask 5 order[0]!).testBit order[1]! &&
  ((List.range 24).all fun i =>
    (backOf i).all fun w => w < i && (bt4Get edgeMask 5 order[i]!).testBit order[w]!) &&
  ((List.range 24).all fun i =>
    (atOf i).all fun t =>
      t.2.1 ≤ i && t.2.2.1 ≤ i && t.2.2.2.1 ≤ i && t.2.2.2.2.1 ≤ i && t.2.2.2.2.2 ≤ i &&
      checkAttEntryBT n edgeMask order t)

theorem checkMcGeeDfs_sound {n : Nat} {edges : List (Nat × Nat)} {order : Array Nat}
    {backOf : Nat → List Nat} {atOf : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat)}
    (hmeta : checkMcGeeDfsMeta n edges order backOf atOf = true)
    (hdfs : dfsOk4 backOf atOf 22 2 4 = true) :
    ¬ Colorable n 3 edges := by
  intro ⟨c, hc⟩
  simp only [checkMcGeeDfsMeta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨hn24, hn1024⟩, hsz⟩, hed_bd⟩, hord_bd⟩, h01⟩, hback⟩, hats⟩ := hmeta
  have hed_1024 : edges.all (fun p => p.1 < 1024 && p.2 < 1024) = true := by
    rw [List.all_eq_true]
    intro p hp
    have hpn := hed_bd p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpn ⊢
    omega
  have edgeOf : ∀ {u v : Nat}, u < 1024 → (bt4Get (buildBT4Mask edges) 5 u).testBit v = true →
      hasUndirEdge edges u v = true :=
    fun {u v} hu hv => buildBT4Mask_sound edges hed_1024 u v hu hv
  have hord0 : order[0]! < n := hord_bd 0 (by omega)
  have hord1 : order[1]! < n := hord_bd 1 (by omega)
  have hed_bd_all : edges.all (fun p => p.1 < n && p.2 < n) = true := by
    rw [List.all_eq_true]
    intro p hp
    have h := hed_bd p hp
    simp [h.1, h.2]
  obtain ⟨c', hc', hc0, hc1⟩ := validColoring_pin_edge hc hed_bd_all hord0 hord1 (edgeOf (by omega) h01)
  let cOrd : Nat → Nat := fun i => c' order[i]!
  have hcOrd_bd : ∀ i < 24, cOrd i < 3 := fun i hi => hc'.1 order[i]! (hord_bd i hi)
  have hcOrd_ed : ∀ i < 24, ∀ w ∈ backOf i, w < i ∧ cOrd w ≠ cOrd i := by
    intro i hi w hw
    have h1 := hback i hi w hw
    have hlt : w < i := h1.1
    have hio : order[i]! < 1024 := Nat.lt_of_lt_of_le (hord_bd i hi) hn1024
    have he := edgeOf hio h1.2
    exact ⟨hlt, Ne.symm (validColoring_undir_ne hc' he)⟩
  have hcOrd_at : ∀ i < 24, ∀ t ∈ atOf i,
      t.2.1 ≤ i ∧ t.2.2.1 ≤ i ∧ t.2.2.2.1 ≤ i ∧ t.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2 ≤ i ∧
      canColorCycle9 (cOrd t.2.1) (cOrd t.2.2.1) (cOrd t.2.2.2.1) (cOrd t.2.2.2.2.1) (cOrd t.2.2.2.2.2) = true := by
    intro i hi t ht
    rcases t with ⟨baseV, a, b, c0, d, e⟩
    have h1 := hats i hi (baseV, a, b, c0, d, e) ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ⟨⟨⟨⟨⟨ha, hb⟩, hc0⟩, hd⟩, he⟩, hchk⟩
    refine ⟨ha, hb, hc0, hd, he, ?_⟩
    simp only [checkAttEntryBT, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbv, ha_0⟩, ha_1⟩, ha_2⟩, ha_3⟩, ha_4⟩, ha_5⟩, ha_6⟩, ha_7⟩, ha_8⟩,
      he01⟩, he12⟩, he23⟩, he34⟩, he45⟩, he56⟩, he67⟩, he78⟩, he80⟩
    exact canColorCycle9_sound
      (hc'.1 (baseV + 0) (by omega)) (hc'.1 (baseV + 1) (by omega)) (hc'.1 (baseV + 2) (by omega))
      (hc'.1 (baseV + 3) (by omega)) (hc'.1 (baseV + 4) (by omega)) (hc'.1 (baseV + 5) (by omega))
      (hc'.1 (baseV + 6) (by omega)) (hc'.1 (baseV + 7) (by omega)) (hc'.1 (baseV + 8) (by omega))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_0))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_1))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_2))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_3))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_4))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_5))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_6))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_7))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_8))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he01)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he12)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he23)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he34)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he45)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he56)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he67)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he78)))
      (validColoring_undir_ne hc' (edgeOf (by omega) he80))
  have hzero4 : ∀ i ≥ 2, get2b 4 i = 0 := by
    intro i hi
    have h4lt : 4 < 2 ^ (2 * i) := by
      have : 4 ≤ 2 * i := by omega
      exact Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) this)
    have hdiv : 4 / 2 ^ (2 * i) = 0 := Nat.div_eq_of_lt h4lt
    simp [get2b, Nat.shiftRight_eq_div_pow, hdiv]
  have hcur4 : ∀ i < 2, get2b 4 i = cOrd i := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [cOrd, hc0] using (by decide : get2b 4 0 = 0)
    · simpa [cOrd, hc1] using (by decide : get2b 4 1 = 1)
  exact dfsOk4_sound backOf atOf cOrd hcOrd_bd hcOrd_ed hcOrd_at 22 2 4 rfl hzero4 hcur4 hdfs

-- 4. Mixed C_7 + C_9 McGee cover support (0-DOF 7-cycles + 9-cycles)

def canColorCycle7 (ca cb cc cd ce cf cg : Nat) : Bool :=
  [0, 1, 2].any fun y0 => (y0 != ca) &&
  step9 cb y0 fun y1 =>
  step9 cc y1 fun y2 =>
  step9 cd y2 fun y3 =>
  step9 ce y3 fun y4 =>
  step9 cf y4 fun y5 =>
    [0, 1, 2].any fun y6 => (y6 != cg) && (y6 != y5) && (y6 != y0)

theorem canColorCycle7_sound {ca cb cc cd ce cf cg y0 y1 y2 y3 y4 y5 y6 : Nat}
    (hy0 : y0 < 3) (hy1 : y1 < 3) (hy2 : y2 < 3) (hy3 : y3 < 3)
    (hy4 : y4 < 3) (hy5 : y5 < 3) (hy6 : y6 < 3)
    (ha0 : y0 ≠ ca) (ha1 : y1 ≠ cb) (ha2 : y2 ≠ cc) (ha3 : y3 ≠ cd)
    (ha4 : y4 ≠ ce) (ha5 : y5 ≠ cf) (ha6 : y6 ≠ cg)
    (he01 : y1 ≠ y0) (he12 : y2 ≠ y1) (he23 : y3 ≠ y2) (he34 : y4 ≠ y3)
    (he45 : y5 ≠ y4) (he56 : y6 ≠ y5) (he60 : y6 ≠ y0) :
    canColorCycle7 ca cb cc cd ce cf cg = true := by
  dsimp only [canColorCycle7]
  rw [List.any_eq_true]
  refine ⟨y0, ?_, Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr ha0, ?_⟩⟩
  · rcases (by omega : y0 = 0 ∨ y0 = 1 ∨ y0 = 2) with rfl | rfl | rfl <;> simp
  · refine step9_sound hy1 ha1 he01 (step9_sound hy2 ha2 he12 (step9_sound hy3 ha3 he23
      (step9_sound hy4 ha4 he34 (step9_sound hy5 ha5 he45 ?_))))
    rw [List.any_eq_true]
    refine ⟨y6, ?_, by simp [bne_iff_ne, ha6, he56, he60]⟩
    rcases (by omega : y6 = 0 ∨ y6 = 1 ∨ y6 = 2) with rfl | rfl | rfl <;> simp

abbrev Att7Entry := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

def dfsOk4Mixed (backOf : Nat → List Nat)
    (at9Of : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat))
    (at7Of : Nat → List Att7Entry) : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel + 1, v, cur =>
    let back := backOf v
    [0, 1, 2].all fun col =>
      if back.any (fun u => get2b cur u == col) then true
      else
        let cur2 := set2b cur v col
        let at9Ok := (at9Of v).all fun (_, a, b, c0, d, e) =>
          !bad5Bit4 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d) (get2b cur2 e)
        let at7Ok := (at7Of v).all fun (_, a, b, c0, d, e, f, g) =>
          canColorCycle7 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d)
            (get2b cur2 e) (get2b cur2 f) (get2b cur2 g)
        if !(at9Ok && at7Ok) then true
        else dfsOk4Mixed backOf at9Of at7Of fuel (v + 1) cur2

def collectAtDepthMixed (backOf : Nat → List Nat)
    (at9Of : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat))
    (at7Of : Nat → List Att7Entry) : Nat → Nat → Nat → List Nat
  | 0, _, cur => [cur]
  | d + 1, v, cur =>
    let back := backOf v
    [0, 1, 2].flatMap fun col =>
      if back.any (fun u => get2b cur u == col) then []
      else
        let cur2 := set2b cur v col
        let at9Ok := (at9Of v).all fun (_, a, b, c0, d0, e) =>
          !bad5Bit4 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d0) (get2b cur2 e)
        let at7Ok := (at7Of v).all fun (_, a, b, c0, d0, e, f, g) =>
          canColorCycle7 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d0)
            (get2b cur2 e) (get2b cur2 f) (get2b cur2 g)
        if !(at9Ok && at7Ok) then []
        else collectAtDepthMixed backOf at9Of at7Of d (v + 1) cur2

theorem dfsOk4Mixed_of_collect (backOf : Nat → List Nat)
    (at9Of : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat))
    (at7Of : Nat → List Att7Entry) :
    ∀ d fuel v cur,
      ((collectAtDepthMixed backOf at9Of at7Of d v cur).all (dfsOk4Mixed backOf at9Of at7Of fuel (v + d))) = true →
      dfsOk4Mixed backOf at9Of at7Of (d + fuel) v cur = true := by
  intro d
  induction d with
  | zero =>
    intro fuel v cur h
    simpa [collectAtDepthMixed, Nat.zero_add, Nat.add_zero] using h
  | succ d ih =>
    intro fuel v cur h
    rw [Nat.succ_add]
    simp only [dfsOk4Mixed, List.all_eq_true]
    intro col hcol
    simp only [collectAtDepthMixed, List.all_eq_true, List.mem_flatMap] at h
    split
    · rfl
    · split
      · rfl
      · rename_i hback_f hat_f
        have hsub : (collectAtDepthMixed backOf at9Of at7Of d (v + 1) (set2b cur v col)).all
            (dfsOk4Mixed backOf at9Of at7Of fuel ((v + 1) + d)) = true := by
          rw [List.all_eq_true]
          intro m hm
          have hres := h m ⟨col, hcol, by simp [hback_f, hat_f, hm]⟩
          rwa [show v + (d + 1) = (v + 1) + d by omega] at hres
        exact ih fuel (v + 1) (set2b cur v col) hsub

theorem dfsOk4Mixed_sound
    (backOf : Nat → List Nat)
    (at9Of : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat))
    (at7Of : Nat → List Att7Entry)
    (c : Nat → Nat)
    (hc_bd : ∀ i < 24, c i < 3)
    (hc_ed : ∀ i < 24, ∀ w ∈ backOf i, w < i ∧ c w ≠ c i)
    (hc_at9 : ∀ i < 24, ∀ t ∈ at9Of i,
      t.2.1 ≤ i ∧ t.2.2.1 ≤ i ∧ t.2.2.2.1 ≤ i ∧ t.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2 ≤ i ∧
      canColorCycle9 (c t.2.1) (c t.2.2.1) (c t.2.2.2.1) (c t.2.2.2.2.1) (c t.2.2.2.2.2) = true)
    (hc_at7 : ∀ i < 24, ∀ t ∈ at7Of i,
      t.2.1 ≤ i ∧ t.2.2.1 ≤ i ∧ t.2.2.2.1 ≤ i ∧ t.2.2.2.2.1 ≤ i ∧
      t.2.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2.2.2 ≤ i ∧
      canColorCycle7 (c t.2.1) (c t.2.2.1) (c t.2.2.2.1) (c t.2.2.2.2.1)
        (c t.2.2.2.2.2.1) (c t.2.2.2.2.2.2.1) (c t.2.2.2.2.2.2.2) = true) :
    ∀ fuel v cur,
      v + fuel = 24 → (∀ i ≥ v, get2b cur i = 0) → (∀ i < v, get2b cur i = c i) →
      dfsOk4Mixed backOf at9Of at7Of fuel v cur = true → False := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ h
    simp [dfsOk4Mixed] at h
  | succ fuel ih =>
    intro v cur hv hzero hcur h
    have hv24 : v < 24 := by omega
    have hcv : c v < 3 := hc_bd v hv24
    simp only [dfsOk4Mixed, List.all_eq_true] at h
    have hc_in : c v ∈ [0, 1, 2] := by
      rcases (by omega : c v = 0 ∨ c v = 1 ∨ c v = 2) with hc0 | hc1 | hc2 <;> simp_all
    have hbr := h (c v) hc_in
    have hback_f : ((backOf v).any fun u => get2b cur u == c v) = false := by
      rw [Bool.eq_false_iff]
      intro htrue
      rw [List.any_eq_true] at htrue
      obtain ⟨w, hw_mem, hweq⟩ := htrue
      have ⟨hwlt, hwne⟩ := hc_ed v hv24 w hw_mem
      have hgw := hcur w hwlt
      simp only [beq_iff_eq] at hweq
      exact hwne (hgw.symm.trans hweq)
    rw [hback_f] at hbr
    simp only [Bool.false_eq_true, ↓reduceIte] at hbr
    let cur2 := set2b cur v (c v)
    have hcur2_lt : ∀ i < v + 1, get2b cur2 i = c i := by
      intro i hi
      rw [get2b_set2b (by omega) (hzero v (Nat.le_refl v))]
      by_cases hiv : i = v
      · simp [hiv]
      · simp [hiv, hcur i (by omega)]
    have hzero2 : ∀ i ≥ v + 1, get2b cur2 i = 0 := by
      intro i hi
      rw [get2b_set2b (by omega) (hzero v (Nat.le_refl v))]
      simp [show i ≠ v by omega, hzero i (by omega)]
    have hat9_t : ((at9Of v).all fun (_, a, b, c0, d, e) =>
        !bad5Bit4 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d) (get2b cur2 e)) = true := by
      rw [List.all_eq_true]
      intro t ht
      rcases t with ⟨baseV, a, b, c0, d, e⟩
      obtain ⟨ha, hb, hc0, hd, he, hcan⟩ := hc_at9 v hv24 (baseV, a, b, c0, d, e) ht
      dsimp only at ha hb hc0 hd he hcan ⊢
      rw [hcur2_lt a (by omega), hcur2_lt b (by omega), hcur2_lt c0 (by omega),
          hcur2_lt d (by omega), hcur2_lt e (by omega)]
      by_cases hbad : bad5Bit4 (c a) (c b) (c c0) (c d) (c e) = true
      · have hfalse := bad5Bit4_eq_false
          (hc_bd a (by omega)) (hc_bd b (by omega)) (hc_bd c0 (by omega))
          (hc_bd d (by omega)) (hc_bd e (by omega)) hbad
        rw [hcan] at hfalse
        exact Bool.noConfusion hfalse
      · simp [hbad]
    have hat7_t : ((at7Of v).all fun (_, a, b, c0, d, e, f, g) =>
        canColorCycle7 (get2b cur2 a) (get2b cur2 b) (get2b cur2 c0) (get2b cur2 d)
          (get2b cur2 e) (get2b cur2 f) (get2b cur2 g)) = true := by
      rw [List.all_eq_true]
      intro t ht
      rcases t with ⟨baseV, a, b, c0, d, e, f, g⟩
      obtain ⟨ha, hb, hc0, hd, he, hf, hg, hcan⟩ := hc_at7 v hv24 (baseV, a, b, c0, d, e, f, g) ht
      dsimp only at ha hb hc0 hd he hf hg hcan ⊢
      rw [hcur2_lt a (by omega), hcur2_lt b (by omega), hcur2_lt c0 (by omega),
          hcur2_lt d (by omega), hcur2_lt e (by omega), hcur2_lt f (by omega), hcur2_lt g (by omega)]
      exact hcan
    dsimp only [cur2] at hat9_t hat7_t
    rw [hat9_t, hat7_t] at hbr
    simp at hbr
    exact ih (v + 1) cur2 (by omega) hzero2 hcur2_lt hbr

def checkAtt7EntryBT (n : Nat) (edgeMask : BT4 Nat) (order : Array Nat) (t : Att7Entry) : Bool :=
  let (baseV, a, b, c0, d, e, f, g) := t
  let va := order[a]!
  let vb := order[b]!
  let vc := order[c0]!
  let vd := order[d]!
  let ve := order[e]!
  let vf := order[f]!
  let vg := order[g]!
  (baseV + 6 < n) &&
  (bt4Get edgeMask 5 (baseV + 0)).testBit va &&
  (bt4Get edgeMask 5 (baseV + 1)).testBit vb &&
  (bt4Get edgeMask 5 (baseV + 2)).testBit vc &&
  (bt4Get edgeMask 5 (baseV + 3)).testBit vd &&
  (bt4Get edgeMask 5 (baseV + 4)).testBit ve &&
  (bt4Get edgeMask 5 (baseV + 5)).testBit vf &&
  (bt4Get edgeMask 5 (baseV + 6)).testBit vg &&
  (bt4Get edgeMask 5 (baseV + 0)).testBit (baseV + 1) &&
  (bt4Get edgeMask 5 (baseV + 1)).testBit (baseV + 2) &&
  (bt4Get edgeMask 5 (baseV + 2)).testBit (baseV + 3) &&
  (bt4Get edgeMask 5 (baseV + 3)).testBit (baseV + 4) &&
  (bt4Get edgeMask 5 (baseV + 4)).testBit (baseV + 5) &&
  (bt4Get edgeMask 5 (baseV + 5)).testBit (baseV + 6) &&
  (bt4Get edgeMask 5 (baseV + 6)).testBit (baseV + 0)

def checkMcGeeMixedDfsMeta (n : Nat) (edges : List (Nat × Nat)) (order : Array Nat)
    (backOf : Nat → List Nat) (at9Of : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat))
    (at7Of : Nat → List Att7Entry) : Bool :=
  let edgeMask := buildBT4Mask edges
  (24 ≤ n) && (n ≤ 1024) &&
  (order.size == 24) &&
  edges.all (fun p => p.1 < n && p.2 < n) &&
  (List.range 24).all (fun i => order[i]! < n) &&
  (bt4Get edgeMask 5 order[0]!).testBit order[1]! &&
  ((List.range 24).all fun i =>
    (backOf i).all fun w => w < i && (bt4Get edgeMask 5 order[i]!).testBit order[w]!) &&
  ((List.range 24).all fun i =>
    (at9Of i).all fun t =>
      t.2.1 ≤ i && t.2.2.1 ≤ i && t.2.2.2.1 ≤ i && t.2.2.2.2.1 ≤ i && t.2.2.2.2.2 ≤ i &&
      checkAttEntryBT n edgeMask order t) &&
  ((List.range 24).all fun i =>
    (at7Of i).all fun t =>
      t.2.1 ≤ i && t.2.2.1 ≤ i && t.2.2.2.1 ≤ i && t.2.2.2.2.1 ≤ i &&
      t.2.2.2.2.2.1 ≤ i && t.2.2.2.2.2.2.1 ≤ i && t.2.2.2.2.2.2.2 ≤ i &&
      checkAtt7EntryBT n edgeMask order t)

theorem checkMcGeeMixedDfs_sound {n : Nat} {edges : List (Nat × Nat)} {order : Array Nat}
    {backOf : Nat → List Nat} {at9Of : Nat → List (Nat × Nat × Nat × Nat × Nat × Nat)}
    {at7Of : Nat → List Att7Entry}
    (hmeta : checkMcGeeMixedDfsMeta n edges order backOf at9Of at7Of = true)
    (hdfs : dfsOk4Mixed backOf at9Of at7Of 22 2 4 = true) :
    ¬ Colorable n 3 edges := by
  intro ⟨c, hc⟩
  simp only [checkMcGeeMixedDfsMeta, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hmeta
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn24, hn1024⟩, hsz⟩, hed_bd⟩, hord_bd⟩, h01⟩, hback⟩, hats9⟩, hats7⟩ := hmeta
  have hed_1024 : edges.all (fun p => p.1 < 1024 && p.2 < 1024) = true := by
    rw [List.all_eq_true]
    intro p hp
    have hpn := hed_bd p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpn ⊢
    omega
  have edgeOf : ∀ {u v : Nat}, u < 1024 → (bt4Get (buildBT4Mask edges) 5 u).testBit v = true →
      hasUndirEdge edges u v = true :=
    fun {u v} hu hv => buildBT4Mask_sound edges hed_1024 u v hu hv
  have hord0 : order[0]! < n := hord_bd 0 (by omega)
  have hord1 : order[1]! < n := hord_bd 1 (by omega)
  have hed_bd_all : edges.all (fun p => p.1 < n && p.2 < n) = true := by
    rw [List.all_eq_true]
    intro p hp
    have h := hed_bd p hp
    simp [h.1, h.2]
  obtain ⟨c', hc', hc0, hc1⟩ := validColoring_pin_edge hc hed_bd_all hord0 hord1 (edgeOf (by omega) h01)
  let cOrd : Nat → Nat := fun i => c' order[i]!
  have hcOrd_bd : ∀ i < 24, cOrd i < 3 := fun i hi => hc'.1 order[i]! (hord_bd i hi)
  have hcOrd_ed : ∀ i < 24, ∀ w ∈ backOf i, w < i ∧ cOrd w ≠ cOrd i := by
    intro i hi w hw
    have h1 := hback i hi w hw
    have hlt : w < i := h1.1
    have hio : order[i]! < 1024 := Nat.lt_of_lt_of_le (hord_bd i hi) hn1024
    have he := edgeOf hio h1.2
    exact ⟨hlt, Ne.symm (validColoring_undir_ne hc' he)⟩
  have hcOrd_at9 : ∀ i < 24, ∀ t ∈ at9Of i,
      t.2.1 ≤ i ∧ t.2.2.1 ≤ i ∧ t.2.2.2.1 ≤ i ∧ t.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2 ≤ i ∧
      canColorCycle9 (cOrd t.2.1) (cOrd t.2.2.1) (cOrd t.2.2.2.1) (cOrd t.2.2.2.2.1) (cOrd t.2.2.2.2.2) = true := by
    intro i hi t ht
    rcases t with ⟨baseV, a, b, c0, d, e⟩
    have h1 := hats9 i hi (baseV, a, b, c0, d, e) ht
    rcases h1 with ⟨⟨⟨⟨⟨ha, hb⟩, hc0⟩, hd⟩, he⟩, hchk⟩
    refine ⟨ha, hb, hc0, hd, he, ?_⟩
    simp only [checkAttEntryBT, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbv, ha_0⟩, ha_1⟩, ha_2⟩, ha_3⟩, ha_4⟩, ha_5⟩, ha_6⟩, ha_7⟩, ha_8⟩,
      he01⟩, he12⟩, he23⟩, he34⟩, he45⟩, he56⟩, he67⟩, he78⟩, he80⟩
    exact canColorCycle9_sound
      (hc'.1 (baseV + 0) (by omega)) (hc'.1 (baseV + 1) (by omega)) (hc'.1 (baseV + 2) (by omega))
      (hc'.1 (baseV + 3) (by omega)) (hc'.1 (baseV + 4) (by omega)) (hc'.1 (baseV + 5) (by omega))
      (hc'.1 (baseV + 6) (by omega)) (hc'.1 (baseV + 7) (by omega)) (hc'.1 (baseV + 8) (by omega))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_0))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_1))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_2))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_3))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_4))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_5))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_6))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_7))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_8))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he01)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he12)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he23)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he34)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he45)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he56)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he67)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he78)))
      (validColoring_undir_ne hc' (edgeOf (by omega) he80))
  have hcOrd_at7 : ∀ i < 24, ∀ t ∈ at7Of i,
      t.2.1 ≤ i ∧ t.2.2.1 ≤ i ∧ t.2.2.2.1 ≤ i ∧ t.2.2.2.2.1 ≤ i ∧
      t.2.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2.2.1 ≤ i ∧ t.2.2.2.2.2.2.2 ≤ i ∧
      canColorCycle7 (cOrd t.2.1) (cOrd t.2.2.1) (cOrd t.2.2.2.1) (cOrd t.2.2.2.2.1)
        (cOrd t.2.2.2.2.2.1) (cOrd t.2.2.2.2.2.2.1) (cOrd t.2.2.2.2.2.2.2) = true := by
    intro i hi t ht
    rcases t with ⟨baseV, a, b, c0, d, e, f, g⟩
    have h1 := hats7 i hi (baseV, a, b, c0, d, e, f, g) ht
    rcases h1 with ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc0⟩, hd⟩, he⟩, hf⟩, hg⟩, hchk⟩
    refine ⟨ha, hb, hc0, hd, he, hf, hg, ?_⟩
    simp only [checkAtt7EntryBT, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbv, ha_0⟩, ha_1⟩, ha_2⟩, ha_3⟩, ha_4⟩, ha_5⟩, ha_6⟩,
      he01⟩, he12⟩, he23⟩, he34⟩, he45⟩, he56⟩, he60⟩
    exact canColorCycle7_sound
      (hc'.1 (baseV + 0) (by omega)) (hc'.1 (baseV + 1) (by omega)) (hc'.1 (baseV + 2) (by omega))
      (hc'.1 (baseV + 3) (by omega)) (hc'.1 (baseV + 4) (by omega)) (hc'.1 (baseV + 5) (by omega))
      (hc'.1 (baseV + 6) (by omega))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_0))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_1))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_2))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_3))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_4))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_5))
      (validColoring_undir_ne hc' (edgeOf (by omega) ha_6))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he01)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he12)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he23)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he34)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he45)))
      (Ne.symm (validColoring_undir_ne hc' (edgeOf (by omega) he56)))
      (validColoring_undir_ne hc' (edgeOf (by omega) he60))
  have hzero4 : ∀ i ≥ 2, get2b 4 i = 0 := by
    intro i hi
    have h4lt : 4 < 2 ^ (2 * i) := by
      have : 4 ≤ 2 * i := by omega
      exact Nat.lt_of_lt_of_le (by decide : 4 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) this)
    have hdiv : 4 / 2 ^ (2 * i) = 0 := Nat.div_eq_of_lt h4lt
    simp [get2b, Nat.shiftRight_eq_div_pow, hdiv]
  have hcur4 : ∀ i < 2, get2b 4 i = cOrd i := by
    intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [cOrd, hc0] using (by decide : get2b 4 0 = 0)
    · simpa [cOrd, hc1] using (by decide : get2b 4 1 = 1)
  exact dfsOk4Mixed_sound backOf at9Of at7Of cOrd hcOrd_bd hcOrd_ed hcOrd_at9 hcOrd_at7 22 2 4 rfl hzero4 hcur4 hdfs

end HNCert
