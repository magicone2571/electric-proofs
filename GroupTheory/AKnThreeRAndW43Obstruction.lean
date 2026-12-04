import AKnC2C3CoatReductionAllN
import AKnThreeRTrichotomy
import Dec01.AK3FourMulFiniteChecks
import Dec01.AK4ZnFiniteChecks

/-! AKnThreeRAndW43Obstruction · Akbulut–Kirby presentations. -/

set_option maxHeartbeats 1600000

namespace AKnThreeRAndW43Obstruction

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj)
open TheoremBAllN
open AKnTwoTAllN
open AKnThreeTAnalysis
open AKnZnQuotient
open AKnZnBridgeObstruction
open AKnThreeTDualObstruction
open AKnTwoRObstructionAndFourMul
open AKnCoatReductionAllN
open AKnC2C3CoatReductionAllN
open AKnThreeRTrichotomy
open Dec01.AK3FourMulFiniteChecks
open Dec01.AK4ZnFiniteChecks

-- ============================================================================
-- Section 1: Cyclic-Shift Equivalence (`IsRotEqv ↔ iterRot`) & Count Invariance
-- ============================================================================

theorem rotOne_isRotEqv {α : Type} (w : List α) : IsRotEqv (rotOne w) w := by
  cases w with
  | nil => exact Relation.EqvGen.refl []
  | cons x xs =>
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨[x], xs, rfl, rfl⟩)

theorem iterRot_isRotEqv {α : Type} :
    ∀ (k : ℕ) (w : List α), IsRotEqv (iterRot k w) w
  | 0, w => Relation.EqvGen.refl w
  | k + 1, w =>
      Relation.EqvGen.trans _ _ _ (iterRot_isRotEqv k (rotOne w)) (rotOne_isRotEqv w)

theorem isRotEqv_to_iterRot {α : Type} {u v : List α} (h : IsRotEqv u v) :
    ∃ r : ℕ, r ≤ v.length ∧ u = iterRot r v := by
  induction h with
  | rel x y hr =>
      obtain ⟨p, s, rfl, rfl⟩ := hr
      exact ⟨s.length, by simp, (iterRot_prefix_len s p).symm⟩
  | refl x =>
      exact ⟨0, Nat.zero_le _, rfl⟩
  | symm x y hxy ih =>
      obtain ⟨r, hr, hxeq⟩ := ih
      have hlen : x.length = y.length := isRotEqv_length hxy
      rcases hy0 : y.length with _ | m
      · have hy_nil : y = [] := List.eq_nil_of_length_eq_zero hy0
        subst hy_nil
        rw [iterRot_nil] at hxeq
        subst hxeq
        exact ⟨0, Nat.le_refl 0, rfl⟩
      · refine ⟨y.length - r, by omega, ?_⟩
        rw [hxeq, ← iterRot_add]
        have hsum : (y.length - r) + r = y.length := by omega
        rw [hsum, iterRot_self_len]
  | trans x y z _ _ ih1 ih2 =>
      obtain ⟨r₁, _, hxy⟩ := ih1
      obtain ⟨r₂, _, hyz⟩ := ih2
      rcases hz0 : z.length with _ | m
      · have hz_nil : z = [] := List.eq_nil_of_length_eq_zero hz0
        subst hz_nil
        rw [iterRot_nil] at hyz
        subst hyz
        rw [iterRot_nil] at hxy
        exact ⟨0, Nat.le_refl 0, hxy⟩
      · have hpos : 0 < z.length := by omega
        refine ⟨(r₁ + r₂) % z.length, by have := Nat.mod_lt (r₁ + r₂) hpos; omega, ?_⟩
        rw [hxy, hyz, ← iterRot_add, iterRot_mod_len hpos]

-- ============================================================================
-- Section 2: Soundness Bridges to `Dec01.AK3FourMulFiniteChecks`
-- ============================================================================

-- 2a. `SylZ` ↔ `SylZn` (`n = 3` and `n = 4`)

def fromSylZ : SylZ → SylZn
  | .x .x1 => (false, 1)
  | .x .x2 => (false, 2)
  | .x .x3 => (false, 3)
  | .y .y1 => (true, 1)
  | .y .y2 => (true, 2)
  | .y .y3 => (true, 3)
  | .y .y4 => (true, 4)

theorem fromSylZ_inj {a b : SylZ} (h : fromSylZ a = fromSylZ b) : a = b := by
  cases a with
  | x va =>
      cases b with
      | x vb => cases va <;> cases vb <;> first | rfl | cases h
      | y vb => cases va <;> cases vb <;> cases h
  | y va =>
      cases b with
      | x vb => cases va <;> cases vb <;> cases h
      | y vb => cases va <;> cases vb <;> first | rfl | cases h

theorem isYSylZ_eq_fst (s : SylZ) : isYSylZ s = (fromSylZ s).1 := by
  cases s with
  | x v => cases v <;> rfl
  | y v => cases v <;> rfl

def inDomZ (n : ℕ) (s : SylZ) : Prop :=
  s ∈ validSylsZFast n

private theorem actSylZ_map_3 {s : SylZ} (hs : s ∈ validSylsZFast 3) :
    ∀ {L : List SylZ}, (∀ x ∈ L, x ∈ validSylsZFast 3) →
      (actSylZ 3 s L).map fromSylZ = actSylList 3 (fromSylZ s) (L.map fromSylZ)
  | [], _ => rfl
  | h :: t, hL => by
      have hh : h ∈ validSylsZFast 3 := hL h (List.Mem.head t)
      simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hs hh
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        rcases hh with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem actSylZ_map_4 {s : SylZ} (hs : s ∈ validSylsZFast 4) :
    ∀ {L : List SylZ}, (∀ x ∈ L, x ∈ validSylsZFast 4) →
      (actSylZ 4 s L).map fromSylZ = actSylList 4 (fromSylZ s) (L.map fromSylZ)
  | [], _ => rfl
  | h :: t, hL => by
      have hh : h ∈ validSylsZFast 4 := hL h (List.Mem.head t)
      simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hs hh
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem actSylZ_preserves_dom {n : ℕ} (hn : n = 3 ∨ n = 4)
    {s : SylZ} (hs : s ∈ validSylsZFast n)
    {L : List SylZ} (hL : ∀ x ∈ L, x ∈ validSylsZFast n) :
    ∀ y ∈ actSylZ n s L, y ∈ validSylsZFast n := by
  rcases L with _ | ⟨h, t⟩
  · intro y hy
    simp only [actSylZ, List.mem_singleton] at hy
    rwa [hy]
  · have hh : h ∈ validSylsZFast n := hL h (List.Mem.head t)
    have ht : ∀ y ∈ t, y ∈ validSylsZFast n := fun y hy => hL y (List.Mem.tail h hy)
    rcases hn with rfl | rfl
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hs hh
      rcases hs with rfl | rfl | rfl | rfl | rfl <;>
        rcases hh with rfl | rfl | rfl | rfl | rfl <;>
        (intro y hy; simp only [actSylZ, fuseZn, fuseZ3, fuseX3, fuseY3, List.mem_cons] at hy;
         first
         | exact ht y hy
         | (rcases hy with rfl | hy';
            · simp [validSylsZFast]
            · first
              | exact ht y hy'
              | (rcases hy' with rfl | hy'';
                 · simp [validSylsZFast]
                 · exact ht y hy'')))
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hs hh
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (intro y hy; simp only [actSylZ, fuseZn, fuseZ4, fuseX4, fuseY4, List.mem_cons] at hy;
         first
         | exact ht y hy
         | (rcases hy with rfl | hy';
            · simp [validSylsZFast]
            · first
              | exact ht y hy'
              | (rcases hy' with rfl | hy'';
                 · simp [validSylsZFast]
                 · exact ht y hy'')))

private theorem redZFast_map {n : ℕ} (hn : n = 3 ∨ n = 4) :
    ∀ {L : List SylZ}, (∀ x ∈ L, x ∈ validSylsZFast n) →
      (∀ y ∈ redZFast n L, y ∈ validSylsZFast n) ∧
      (redZFast n L).map fromSylZ = redListZn n (L.map fromSylZ)
  | [], _ => ⟨by simp [redZFast], rfl⟩
  | s :: tl, hL => by
      have hs : s ∈ validSylsZFast n := hL s (List.Mem.head tl)
      have htl : ∀ x ∈ tl, x ∈ validSylsZFast n := fun x hx => hL x (List.Mem.tail s hx)
      obtain ⟨hdom_tl, hmap_tl⟩ := redZFast_map hn htl
      refine ⟨actSylZ_preserves_dom hn hs hdom_tl, ?_⟩
      simp only [redZFast, List.map_cons, redListZn, ← hmap_tl]
      rcases hn with rfl | rfl
      · exact actSylZ_map_3 hs hdom_tl
      · exact actSylZ_map_4 hs hdom_tl

private theorem initList_map {α β : Type} (f : α → β) :
    ∀ (x : α) (xs : List α), (initList x xs).map f = initList (f x) (xs.map f)
  | _, [] => rfl
  | x, y :: ys => congrArg (f x :: ·) (initList_map f y ys)

private theorem lastElem_map {α β : Type} (f : α → β) :
    ∀ (x : α) (xs : List α), f (lastElem x xs) = lastElem (f x) (xs.map f)
  | _, [] => rfl
  | _, y :: ys => lastElem_map f y ys

private theorem cycStepZ_map {n : ℕ} (hn : n = 3 ∨ n = 4)
    {L : List SylZ} (hL : ∀ x ∈ L, x ∈ validSylsZFast n) :
    (∀ L', cycStepZ n L = some L' → ∀ y ∈ L', y ∈ validSylsZFast n) ∧
    (cycStepZ n L).map (List.map fromSylZ) = cycStepZn n (L.map fromSylZ) := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · exact ⟨(fun _ h => nomatch h), rfl⟩
  · exact ⟨(fun _ h => nomatch h), rfl⟩
  · have hs1 : s₁ ∈ validSylsZFast n := hL s₁ (List.Mem.head _)
    have hlast_mem : lastElem s₂ tl ∈ validSylsZFast n := by
      have hmem : ∀ (a : SylZ) (as : List SylZ), lastElem a as ∈ a :: as := by
        intro a as
        induction as generalizing a with
        | nil => exact List.Mem.head []
        | cons b bs ih => exact List.Mem.tail a (ih b)
      exact hL _ (List.Mem.tail s₁ (hmem s₂ tl))
    have hinit_dom : ∀ y ∈ initList s₂ tl, y ∈ validSylsZFast n := by
      have hmem : ∀ (a : SylZ) (as : List SylZ) (y : SylZ),
          y ∈ initList a as → y ∈ a :: as := by
        intro a as
        induction as generalizing a with
        | nil => intro _ hy; cases hy
        | cons b bs ih =>
            intro y hy
            rcases hy with _ | ⟨_, htail⟩
            · exact List.Mem.head _
            · exact List.Mem.tail a (ih b y htail)
      intro y hy
      exact hL y (List.Mem.tail s₁ (hmem s₂ tl y hy))
    have hsnoc_rhs :
        (s₁ :: s₂ :: tl).map fromSylZ =
          fromSylZ s₁ :: ((initList s₂ tl).map fromSylZ ++ [fromSylZ (lastElem s₂ tl)]) := by
      simp only [List.map_cons]
      congr 1
      rw [initList_map fromSylZ s₂ tl, lastElem_map fromSylZ s₂ tl, initList_append_lastElem]
    simp only [cycStepZ]
    let last := lastElem s₂ tl
    change (∀ L', (match fuseZn n last s₁ with
        | .diff => none | .zero => some (initList s₂ tl)
        | .merged m => some (m :: initList s₂ tl)) = some L' → _) ∧
      Option.map (List.map fromSylZ) (match fuseZn n last s₁ with
        | .diff => none | .zero => some (initList s₂ tl)
        | .merged m => some (m :: initList s₂ tl)) = _
    rw [hsnoc_rhs, cycStepZn_snoc]
    dsimp only [last] at hlast_mem ⊢
    rcases hn with rfl | rfl
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hs1 hlast_mem
      rcases hlast_mem with h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;>
        rcases hs1 with rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨?_, rfl⟩ <;>
        (intro L' hst y hy; dsimp only [fuseZn, fuseZ3, fuseX3, fuseY3] at hst;
         cases hst <;>
         first
         | exact hinit_dom y hy
         | (rw [List.mem_cons] at hy; rcases hy with rfl | hy';
            · simp [validSylsZFast]
            · exact hinit_dom y hy'))
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hs1 hlast_mem
      rcases hlast_mem with h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> rw [h1] <;>
        rcases hs1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        refine ⟨?_, rfl⟩ <;>
        (intro L' hst y hy; dsimp only [fuseZn, fuseZ4, fuseX4, fuseY4] at hst;
         cases hst <;>
         first
         | exact hinit_dom y hy
         | (rw [List.mem_cons] at hy; rcases hy with rfl | hy';
            · simp [validSylsZFast]
            · exact hinit_dom y hy'))

private theorem cycRedZAux_map {n : ℕ} (hn : n = 3 ∨ n = 4) :
    ∀ (fuel : ℕ) {L : List SylZ}, (∀ x ∈ L, x ∈ validSylsZFast n) →
      (cycRedZAux n fuel L).map fromSylZ = cycRedZnAux n fuel (L.map fromSylZ)
  | 0, _, _ => rfl
  | fuel + 1, L, hL => by
      obtain ⟨hdom_step, hmap_step⟩ := cycStepZ_map hn hL
      simp only [cycRedZAux, cycRedZnAux]
      cases hst : cycStepZ n L with
      | none =>
          rw [hst] at hmap_step
          dsimp only [Option.map] at hmap_step
          rw [← hmap_step]
      | some Lnext =>
          rw [hst] at hmap_step
          dsimp only [Option.map] at hmap_step
          rw [← hmap_step]
          exact cycRedZAux_map hn fuel (hdom_step Lnext hst)

private theorem cycRedZFast_map {n : ℕ} (hn : n = 3 ∨ n = 4)
    {L : List SylZ} (hL : ∀ x ∈ L, x ∈ validSylsZFast n) :
    (cycRedZFast n L).map fromSylZ = cycRedZn n (L.map fromSylZ) := by
  unfold cycRedZFast cycRedZn
  rw [List.length_map]
  exact cycRedZAux_map hn L.length hL

private theorem rotRZFast_map {n : ℕ} (hn : n = 3 ∨ n = 4) (idx : Fin 12) :
    (∀ x ∈ rotRZFast n idx.1, x ∈ validSylsZFast n) ∧
    (rotRZFast n idx.1).map fromSylZ = rotRZn n idx := by
  rcases hn with rfl | rfl <;> fin_cases idx <;>
    refine ⟨by intro x hx; simp [rotRZFast, rotRZ3, rotRZ4, validSylsZFast] at hx ⊢; tauto, rfl⟩

private theorem revInvZ_map {n : ℕ} (hn : n = 3 ∨ n = 4)
    {L : List SylZ} (hL : ∀ x ∈ L, x ∈ validSylsZFast n) :
    (∀ x ∈ revInvZ n L, x ∈ validSylsZFast n) ∧
    (revInvZ n L).map fromSylZ = revInvZn n (L.map fromSylZ) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    unfold revInvZ at hy
    rw [List.mem_reverse, List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hxd := hL x hx
    rcases hn with rfl | rfl
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hxd
      rcases hxd with rfl | rfl | rfl | rfl | rfl <;> simp [validSylsZFast, invSylZ3]
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hxd
      rcases hxd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [validSylsZFast, invSylZ4]
  · unfold revInvZ revInvZn
    rw [List.map_reverse, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x hx
    have hxd := hL x hx
    rcases hn with rfl | rfl
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hxd
      rcases hxd with rfl | rfl | rfl | rfl | rfl <;> rfl
    · simp only [validSylsZFast, List.mem_cons, List.not_mem_nil, or_false] at hxd
      rcases hxd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem validSyl_exists_sylZ {n : ℕ} (hn : n = 3 ∨ n = 4)
    {s : SylZn} (hs : validSyl n s = true) :
    ∃ sz ∈ validSylsZFast n, fromSylZ sz = s := by
  rcases s with ⟨b, e⟩
  have hv : 1 ≤ e ∧ e < modLim n b := of_decide_eq_true hs
  rcases hn with rfl | rfl
  · cases b
    · dsimp [modLim] at hv
      have hc : e = 1 ∨ e = 2 := by omega
      rcases hc with rfl | rfl
      · exact ⟨.x .x1, by simp [validSylsZFast], rfl⟩
      · exact ⟨.x .x2, by simp [validSylsZFast], rfl⟩
    · dsimp [modLim] at hv
      have hc : e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases hc with rfl | rfl | rfl
      · exact ⟨.y .y1, by simp [validSylsZFast], rfl⟩
      · exact ⟨.y .y2, by simp [validSylsZFast], rfl⟩
      · exact ⟨.y .y3, by simp [validSylsZFast], rfl⟩
  · cases b
    · dsimp [modLim] at hv
      have hc : e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases hc with rfl | rfl | rfl
      · exact ⟨.x .x1, by simp [validSylsZFast], rfl⟩
      · exact ⟨.x .x2, by simp [validSylsZFast], rfl⟩
      · exact ⟨.x .x3, by simp [validSylsZFast], rfl⟩
    · dsimp [modLim] at hv
      have hc : e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨.y .y1, by simp [validSylsZFast], rfl⟩
      · exact ⟨.y .y2, by simp [validSylsZFast], rfl⟩
      · exact ⟨.y .y3, by simp [validSylsZFast], rfl⟩
      · exact ⟨.y .y4, by simp [validSylsZFast], rfl⟩

private theorem mem_foldr_append {α β : Type*} (f : α → List β) :
    ∀ (xs : List α) (a : α) (y : β),
      a ∈ xs → y ∈ f a → y ∈ xs.foldr (fun s acc => f s ++ acc) []
  | [], _, _, ha, _ => by cases ha
  | x :: xs, a, y, ha, hy => by
      cases ha with
      | head _ => exact List.mem_append_left _ hy
      | tail _ hmem => exact List.mem_append_right _ (mem_foldr_append f xs a y hmem hy)

private theorem coatsExactZFast_complete {n : ℕ} (hn : n = 3 ∨ n = 4) :
    ∀ (k : ℕ) {H : List SylZn},
      isRedZn n H = true → H.length = k →
      ∃ Hz : List SylZ,
        Hz ∈ coatsExactZFast n k ∧
        (∀ x ∈ Hz, x ∈ validSylsZFast n) ∧
        Hz.map fromSylZ = H
  | 0, H, _, hlen => by
      have hnil : H = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      exact ⟨[], by simp [coatsExactZFast], by simp, rfl⟩
  | k + 1, H, hred, hlen => by
      rcases H with _ | ⟨s, tl⟩
      · cases hlen
      · have hs : validSyl n s = true := isRedZn_head_valid n hred
        have htl_red : isRedZn n tl = true := isRedZn_tail n hred
        have htl_len : tl.length = k := by simp at hlen; exact hlen
        obtain ⟨sz, hsz_mem, hsz_eq⟩ := validSyl_exists_sylZ hn hs
        obtain ⟨Tz, hTz_mem, hTz_dom, hTz_eq⟩ := coatsExactZFast_complete hn k htl_red htl_len
        refine ⟨sz :: Tz, ?_, ?_, by simp [hsz_eq, hTz_eq]⟩
        · unfold coatsExactZFast extendCoatsZFast
          apply mem_foldr_append _ (validSylsZFast n) sz (sz :: Tz) hsz_mem
          apply List.mem_map_of_mem
          rw [List.mem_filter]
          refine ⟨hTz_mem, ?_⟩
          rcases Tz with _ | ⟨hz, tzs⟩
          · rfl
          · have hcons : (hz :: tzs).map fromSylZ = tl := hTz_eq
            subst hcons
            simp only [List.map_cons, isRedZn, Bool.and_eq_true, bne_iff_ne] at hred
            have hne : (fromSylZ sz).1 ≠ (fromSylZ hz).1 := by
              rw [hsz_eq]; exact hred.1.2
            dsimp only
            rw [isYSylZ_eq_fst, isYSylZ_eq_fst, (bEq_eq_false _ _).mpr hne]
            rfl
        · intro x hx
          cases hx with
          | head _ => exact hsz_mem
          | tail _ hm => exact hTz_dom x hm

private theorem coatsUpToZFast_complete {n : ℕ} (hn : n = 3 ∨ n = 4) :
    ∀ (d : ℕ) {H : List SylZn},
      isRedZn n H = true → H.length ≤ d →
      ∃ Hz : List SylZ,
        Hz ∈ coatsUpToZFast n d ∧
        (∀ x ∈ Hz, x ∈ validSylsZFast n) ∧
        Hz.map fromSylZ = H
  | 0, H, hred, hle => by
      obtain ⟨Hz, hm, hd, heq⟩ := coatsExactZFast_complete hn 0 hred (by omega)
      exact ⟨Hz, hm, hd, heq⟩
  | d + 1, H, hred, hle => by
      by_cases heq_d : H.length = d + 1
      · obtain ⟨Hz, hm, hd, heq⟩ := coatsExactZFast_complete hn (d + 1) hred heq_d
        exact ⟨Hz, List.mem_append_left _ hm, hd, heq⟩
      · obtain ⟨Hz, hm, hd, heq⟩ := coatsUpToZFast_complete hn d hred (by omega)
        exact ⟨Hz, List.mem_append_right _ hm, hd, heq⟩

private theorem countSylZ_eq_count (target : SylZ) :
    ∀ (L : List SylZ), countSylZ target L = (L.map fromSylZ).count (fromSylZ target)
  | [] => rfl
  | x :: xs => by
      simp only [countSylZ, List.map_cons, List.count_cons, countSylZ_eq_count target xs]
      by_cases h : x = target
      · subst h
        have heq : eqSylZ x x = true := by cases x with | x v => cases v <;> rfl | y v => cases v <;> rfl
        simp [heq]
      · have hne : eqSylZ x target = false :=
          Bool.eq_false_iff.mpr (fun hc => h (eqSylZ_sound x target hc))
        have hne_map : fromSylZ x ≠ fromSylZ target := fun hm => h (fromSylZ_inj hm)
        simp [hne, hne_map]

private theorem badSylZ3_imp {s : SylZ} (hb : badSylZ3 s = true) :
    badSylPred 3 (fromSylZ s) = true := by
  cases s with
  | x v => cases v <;> simp_all [badSylZ3, badSylPred, fromSylZ]
  | y v => cases v <;> simp_all [badSylZ3, badSylPred, fromSylZ]

private theorem badSylZ4_imp {s : SylZ} (hb : badSylZ4 s = true) :
    badSylPred 4 (fromSylZ s) = true := by
  cases s with
  | x v => cases v <;> simp_all [badSylZ4, badSylPred, fromSylZ]
  | y v => cases v <;> simp_all [badSylZ4, badSylPred, fromSylZ]

private theorem okFinalZn3_sound {Cz : List SylZ} (hok : okFinalZn3 Cz = true) :
    let C := Cz.map fromSylZ
    C = [(true, 3)] ∨
    hasBadSyl 3 C = true ∨
    (C.length = 8 ∧ C.count (false, 1) = 4 ∧ C.count (true, 2) = 1 ∧ C.count (true, 3) = 3) := by
  intro C
  rcases Cz with _ | ⟨s₁, _ | ⟨s₂, rest⟩⟩
  · cases hok
  · simp only [okFinalZn3] at hok
    cases s₁ with
    | x v =>
        cases v <;> simp_all [badSylZ3, C, hasBadSyl, badSylPred, fromSylZ]
    | y v =>
        cases v
        · right; left; simp [C, hasBadSyl, badSylPred, fromSylZ]
        · cases hok
        · left; rfl
        · right; left; simp [C, hasBadSyl, badSylPred, fromSylZ]
  · simp only [okFinalZn3, Bool.or_eq_true, Bool.and_eq_true] at hok
    rcases hok with hany | ⟨⟨⟨hlen, hx1⟩, hy2⟩, hy3⟩
    · right; left
      obtain ⟨s, hs_mem, hs_bad⟩ := List.any_eq_true.mp hany
      exact List.any_eq_true.mpr ⟨fromSylZ s, List.mem_map_of_mem hs_mem, badSylZ3_imp hs_bad⟩
    · right; right
      have hlen' : C.length = 8 := by
        dsimp [C]; rw [List.length_map]; exact Nat.beq_eq.mp hlen
      have hx1' : C.count (false, 1) = 4 := by
        have hc := Nat.beq_eq.mp hx1
        rw [countSylZ_eq_count (.x .x1)] at hc
        exact hc
      have hy2' : C.count (true, 2) = 1 := by
        have hc := Nat.beq_eq.mp hy2
        rw [countSylZ_eq_count (.y .y2)] at hc
        exact hc
      have hy3' : C.count (true, 3) = 3 := by
        have hc := Nat.beq_eq.mp hy3
        rw [countSylZ_eq_count (.y .y3)] at hc
        exact hc
      exact ⟨hlen', hx1', hy2', hy3'⟩

private theorem okFinalZn4_sound {Cz : List SylZ} (hok : okFinalZn4 Cz = true) :
    let C := Cz.map fromSylZ
    C ≠ [] ∧ hasBadSyl 4 C = true := by
  intro C
  rcases Cz with _ | ⟨s₁, rest⟩
  · cases hok
  · simp only [okFinalZn4] at hok
    obtain ⟨s, hs_mem, hs_bad⟩ := List.any_eq_true.mp hok
    exact ⟨by simp [C],
      List.any_eq_true.mpr ⟨fromSylZ s, List.mem_map_of_mem hs_mem, badSylZ4_imp hs_bad⟩⟩

private theorem iterRot_map {α β : Type} (f : α → β) :
    ∀ (r : ℕ) (w : List α), (iterRot r w).map f = iterRot r (w.map f)
  | 0, _ => rfl
  | r + 1, w => by
      have h1 : (rotOne w).map f = rotOne (w.map f) := by
        cases w with
        | nil => rfl
        | cons x xs => simp [rotOne]
      simpa [iterRot, h1] using iterRot_map f r (rotOne w)

-- 2b. `SylC` ↔ `C2C3Syl` (`n = 3` and `n = 4`)

def fromSylC : SylC → C2C3Syl
  | .a => .a
  | .c1 => .c1
  | .c2 => .c2

def toSylC : C2C3Syl → SylC
  | .a => .a
  | .c1 => .c1
  | .c2 => .c2

@[simp] theorem fromSylC_toSylC (x : C2C3Syl) : fromSylC (toSylC x) = x := by
  cases x <;> rfl

@[simp] theorem toSylC_fromSylC (x : SylC) : toSylC (fromSylC x) = x := by
  cases x <;> rfl

private theorem actACFast_map (L : List SylC) :
    (actACFast L).map fromSylC = actAList (L.map fromSylC) := by
  rcases L with _ | ⟨_ | _ | _, _⟩ <;> rfl

private theorem actCCFast_map (L : List SylC) :
    (actCCFast L).map fromSylC = actCList (L.map fromSylC) := by
  rcases L with _ | ⟨_ | _ | _, _⟩ <;> rfl

private theorem redCFast_map :
    ∀ (L : List SylC), (redCFast L).map fromSylC = evalList (L.map fromSylC)
  | [] => rfl
  | .a :: xs => by
      dsimp only [redCFast, actSylCFast, List.map_cons, fromSylC, evalList]
      rw [actACFast_map, redCFast_map xs]
  | .c1 :: xs => by
      dsimp only [redCFast, actSylCFast, List.map_cons, fromSylC, evalList]
      rw [actCCFast_map, redCFast_map xs]
  | .c2 :: xs => by
      dsimp only [redCFast, actSylCFast, List.map_cons, fromSylC, evalList]
      rw [actCCFast_map, actCCFast_map, redCFast_map xs]

private theorem revInvCFast_map (L : List SylC) :
    (revInvCFast L).map fromSylC = revInvList (L.map fromSylC) := by
  unfold revInvCFast revInvList
  rw [List.map_reverse, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _; cases x <;> rfl

private theorem wordBFast_map :
    ∀ (E : List Bool), (wordBFast E).map fromSylC = wordB E
  | [] => rfl
  | true :: bs => by simp [wordBFast, wordB, cSyl, fromSylC, wordBFast_map bs]
  | false :: bs => by simp [wordBFast, wordB, cSyl, fromSylC, wordBFast_map bs]

private theorem cResFast_map :
    ∀ (L : List SylC), cResFast L = cResidues (L.map fromSylC)
  | [] => rfl
  | .a :: xs => cResFast_map xs
  | .c1 :: xs => congrArg (false :: ·) (cResFast_map xs)
  | .c2 :: xs => congrArg (true :: ·) (cResFast_map xs)

private theorem cycStepCFast_map (L : List SylC) :
    (cycStepCFast L).map (List.map fromSylC) = cycStepC2C3 (L.map fromSylC) := by
  rcases L with _ | ⟨x, _ | ⟨y, tl⟩⟩
  · rfl
  · rfl
  · have hsnoc : (x :: y :: tl).map fromSylC =
        fromSylC x :: ((initList y tl).map fromSylC ++ [fromSylC (lastElem y tl)]) := by
      simp only [List.map_cons]
      congr 1
      rw [initList_map fromSylC y tl, lastElem_map fromSylC y tl, initList_append_lastElem]
    rw [hsnoc, cycStepC2C3_snoc]
    simp only [cycStepCFast]
    cases x <;> cases lastElem y tl <;> rfl

private theorem cycRedSylCAux_cRes_map :
    ∀ (fuel : ℕ) (L : List SylC),
      cResFast (cycRedSylCAux fuel L) = cycRedAux fuel (L.map fromSylC)
  | 0, L => cResFast_map L
  | fuel + 1, L => by
      have hstep := cycStepCFast_map L
      simp only [cycRedSylCAux, cycRedAux]
      cases hst : cycStepCFast L with
      | none =>
          rw [hst] at hstep
          dsimp only [Option.map] at hstep
          rw [← hstep]
          exact cResFast_map L
      | some L' =>
          rw [hst] at hstep
          dsimp only [Option.map] at hstep
          rw [← hstep]
          exact cycRedSylCAux_cRes_map fuel L'

private theorem cResFast_cycRedSylCFast_eq (L : List SylC) :
    cResFast (cycRedSylCFast L) = cycRedC2C3 (L.map fromSylC) := by
  unfold cycRedSylCFast cycRedC2C3
  rw [List.length_map]
  exact cycRedSylCAux_cRes_map L.length L

private theorem adjTTChainFast_eq : ∀ (N : List Bool), adjTTChainFast N = adjTTChain N
  | [] => rfl
  | [b] => by cases b <;> rfl
  | true :: true :: rest => by
      simp only [adjTTChainFast, adjTTChain, adjTTChainFast_eq (true :: rest)]
      omega
  | true :: false :: rest => adjTTChainFast_eq (false :: rest)
  | false :: b :: rest => adjTTChainFast_eq (b :: rest)

private theorem cycAdjTTFast_eq (N : List Bool) : cycAdjTTFast N = cycAdjTT N := by
  cases N with
  | nil => rfl
  | cons b bs => exact adjTTChainFast_eq (b :: (bs ++ [b]))

private theorem run3ChainFast_eq : ∀ (N : List Bool), run3ChainFast N = run3Chain N
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | x :: y :: z :: rest => by
      have ih := run3ChainFast_eq (y :: z :: rest)
      cases x <;> cases y <;> cases z <;>
        (simp [run3ChainFast, run3Chain, bEq, ih]; try omega)

private theorem cycRun3Fast_eq (N : List Bool) : cycRun3Fast N = cycRun3 N := by
  rcases N with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · exact run3ChainFast_eq (a :: b :: c :: (rest ++ [a, b]))

private theorem countBoolFast_eq (target : Bool) :
    ∀ (N : List Bool), countBoolFast target N = N.count target
  | [] => rfl
  | x :: xs => by
      have ih := countBoolFast_eq target xs
      cases x <;> cases target <;> simp [countBoolFast, bEq, ih]

private theorem okFinalC2C3_3_sound {Lc : List SylC}
    (hok : okFinalC2C3_3 (cycRedSylCFast Lc) = true) :
    let N := cycRedC2C3 (Lc.map fromSylC)
    N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N ∨
    (N.count true = 4 ∧ N.count false = 5) ∨
    (N.count true = 4 ∧ N.count false = 7) := by
  intro N
  unfold okFinalC2C3_3 at hok
  rw [withStrictBool_eq, cResFast_cycRedSylCFast_eq, cycAdjTTFast_eq, cycRun3Fast_eq,
      countBoolFast_eq true, countBoolFast_eq false] at hok
  change (Nat.ble N.length 1 || Nat.ble 1 (cycAdjTT N) || Nat.ble 1 (cycRun3 N) ||
    (Nat.beq (N.count true) 4 && Nat.beq (N.count false) 5) ||
    (Nat.beq (N.count true) 4 && Nat.beq (N.count false) 7)) = true at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
  rcases hok with (((h1 | h2) | h3) | ⟨h4t, h4f⟩) | ⟨h5t, h5f⟩
  · exact Or.inl (Nat.ble_eq.mp h1)
  · exact Or.inr (Or.inl (Nat.ble_eq.mp h2))
  · exact Or.inr (Or.inr (Or.inl (Nat.ble_eq.mp h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Nat.beq_eq.mp h4t, Nat.beq_eq.mp h4f⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Nat.beq_eq.mp h5t, Nat.beq_eq.mp h5f⟩)))

theorem okFinalC2C3_4_sound {Lc : List SylC}
    (hok : okFinalC2C3_4 (cycRedSylCFast Lc) = true) :
    let N := cycRedC2C3 (Lc.map fromSylC)
    N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N := by
  intro N
  unfold okFinalC2C3_4 at hok
  rw [withStrictBool_eq, cResFast_cycRedSylCFast_eq, cycAdjTTFast_eq, cycRun3Fast_eq] at hok
  change (Nat.ble N.length 1 || Nat.ble 1 (cycAdjTT N) || Nat.ble 1 (cycRun3 N)) = true at hok
  simp only [Bool.or_eq_true] at hok
  rcases hok with (h1 | h2) | h3
  · exact Or.inl (Nat.ble_eq.mp h1)
  · exact Or.inr (Or.inl (Nat.ble_eq.mp h2))
  · exact Or.inr (Or.inr (Nat.ble_eq.mp h3))

/-- Syllable-level cyclic reduction in `C₂ * C₃` (`cResidues ∘ cycRedSyl = cycRedC2C3`). -/
def cycRedSylAux : ℕ → List C2C3Syl → List C2C3Syl
  | 0, s => s
  | fuel + 1, s =>
      match cycStepC2C3 s with
      | none => s
      | some s' => cycRedSylAux fuel s'

def cycRedSyl (s : List C2C3Syl) : List C2C3Syl :=
  cycRedSylAux s.length s

private theorem cycRedSylAux_eq_cycRedSyl :
    ∀ (fuel : ℕ) (s : List C2C3Syl), s.length ≤ fuel → cycRedSylAux fuel s = cycRedSyl s
  | 0, s, hle => by
      have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hs; rfl
  | fuel + 1, s, hle => by
      unfold cycRedSyl
      rcases hlen : s.length with _ | m
      · have hs : s = [] := List.eq_nil_of_length_eq_zero hlen
        subst hs; rfl
      · simp only [cycRedSylAux]
        cases hst : cycStepC2C3 s with
        | none => rfl
        | some s' =>
            have hlt := cycStepC2C3_length_lt hst
            exact (cycRedSylAux_eq_cycRedSyl fuel s' (by omega)).trans
              (cycRedSylAux_eq_cycRedSyl m s' (by omega)).symm

theorem cycRedSyl_step_some {s s' : List C2C3Syl} (h : cycStepC2C3 s = some s') :
    cycRedSyl s = cycRedSyl s' := by
  have hlt := cycStepC2C3_length_lt h
  obtain ⟨m, hm⟩ : ∃ m, s.length = m + 1 := ⟨s.length - 1, by omega⟩
  unfold cycRedSyl
  rw [hm]
  simp only [cycRedSylAux, h]
  exact cycRedSylAux_eq_cycRedSyl m s' (by omega)

theorem cycRedSyl_step_none {s : List C2C3Syl} (h : cycStepC2C3 s = none) :
    cycRedSyl s = s := by
  unfold cycRedSyl
  cases s.length <;> simp [cycRedSylAux, h]

theorem cResidues_cycRedSylAux :
    ∀ (fuel : ℕ) (s : List C2C3Syl), cResidues (cycRedSylAux fuel s) = cycRedAux fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
      simp only [cycRedSylAux, cycRedAux]
      cases cycStepC2C3 s with
      | none => rfl
      | some s' => exact cResidues_cycRedSylAux fuel s'

theorem cResidues_cycRedSyl (s : List C2C3Syl) :
    cResidues (cycRedSyl s) = cycRedC2C3 s :=
  cResidues_cycRedSylAux s.length s

private theorem cycRedSylCAux_map :
    ∀ (fuel : ℕ) (L : List SylC),
      (cycRedSylCAux fuel L).map fromSylC = cycRedSylAux fuel (L.map fromSylC)
  | 0, _ => rfl
  | fuel + 1, L => by
      have hstep := cycStepCFast_map L
      simp only [cycRedSylCAux, cycRedSylAux]
      cases hst : cycStepCFast L with
      | none =>
          rw [hst] at hstep; dsimp only [Option.map] at hstep; rw [← hstep]
      | some L' =>
          rw [hst] at hstep; dsimp only [Option.map] at hstep; rw [← hstep]
          exact cycRedSylCAux_map fuel L'

private theorem cycRedSylCFast_map (L : List SylC) :
    (cycRedSylCFast L).map fromSylC = cycRedSyl (L.map fromSylC) := by
  unfold cycRedSylCFast cycRedSyl
  rw [List.length_map]
  exact cycRedSylCAux_map L.length L

private theorem coats1CFast_complete {H : List C2C3Syl} (hH : H.length ≤ 1) :
    ∃ Hc ∈ coats1CFast, Hc.map fromSylC = H := by
  rcases H with _ | ⟨x, _ | _⟩
  · exact ⟨[], by simp [coats1CFast], rfl⟩
  · cases x
    · exact ⟨[.a], by simp [coats1CFast], rfl⟩
    · exact ⟨[.c1], by simp [coats1CFast], rfl⟩
    · exact ⟨[.c2], by simp [coats1CFast], rfl⟩
  · simp at hH

private theorem repBool_eq_replicate :
    ∀ (k : ℕ) (b : Bool), repBool k b = List.replicate k b
  | 0, _ => rfl
  | k + 1, b => congrArg (b :: ·) (repBool_eq_replicate k b)

private theorem mem_allRotsBoolAux :
    ∀ (k r : ℕ) (cur : List Bool),
      r < k → iterRot r cur ∈ allRotsBoolAux k cur
  | 0, _, _, hr => by omega
  | k + 1, 0, cur, _ => List.Mem.head _
  | k + 1, r + 1, cur, hr =>
      List.Mem.tail cur (mem_allRotsBoolAux k r (rotOne cur) (by omega))


private theorem altWordCFast_map_evalSyl (p : Bool) (E : List Bool) :
    isRedC2C3 ((altWordCFast p E).map fromSylC) = true ∧
    evalSyl ((altWordCFast p E).map fromSylC) = evalAlt p E := by
  cases p
  · dsimp only [altWordCFast, evalAlt]
    rw [if_neg Bool.false_ne_true, wordBFast_map]
    exact ⟨isRedC2C3_wordB E, rfl⟩
  · dsimp only [altWordCFast, evalAlt]
    rw [if_pos rfl, redCFast_map, List.map_append, List.map_append, List.map_cons, List.map_nil,
      fromSylC, wordBFast_map]
    have hL : evalList ([.a] ++ wordB E ++ [.a]) =
        evalWord (evalSyl ([.a] ++ wordB E ++ [.a])) :=
      (evalWord_evalSyl_eq_evalList _).symm
    rw [hL]
    have hmem := evalSyl_mem_closure ([.a] ++ wordB E ++ [.a])
    refine ⟨?_, ?_⟩
    · exact (evalSyl ([.a] ++ wordB E ++ [.a]) emptyRed).2
    · rw [evalSyl_evalWord hmem, evalSyl_append, evalSyl_append]
      simp [evalSyl, sylPerm, actA_inv_eq, mul_assoc]

private theorem allAltWordsCFast_complete (n : ℕ) {p b_sign : Bool} {E : List Bool}
    (hpos : 0 < (baseNeck n b_sign).length)
    (hrot : IsRotEqv E (baseNeck n b_sign)) :
    ∃ V ∈ allAltWordsCFast n,
      isRedC2C3 (V.map fromSylC) = true ∧
      evalSyl (V.map fromSylC) = evalAlt p E ∧
      evalWord (evalAlt p E) = V.map fromSylC := by
  obtain ⟨r₀, _, hE_eq⟩ := isRotEqv_to_iterRot hrot
  let base := baseNeck n b_sign
  have hE_mod : E = iterRot (r₀ % base.length) base := by
    dsimp [base] at hpos ⊢
    rw [hE_eq, iterRot_mod_len hpos]
  have hmem_rot : E ∈ allRotsBoolAux base.length base := by
    rw [hE_mod]
    exact mem_allRotsBoolAux base.length (r₀ % base.length) base (Nat.mod_lt _ hpos)
  have hbase_mem : base ∈ baseNecklacesFast n := by
    dsimp [base, baseNeck, baseNecklacesFast]
    rw [repBool_eq_replicate, repBool_eq_replicate, repBool_eq_replicate, repBool_eq_replicate]
    cases b_sign <;> simp
  let V := altWordCFast p E
  have hV_mem : V ∈ allAltWordsCFast n := by
    unfold allAltWordsCFast
    have h_inner : ∀ (L : List (List Bool)) (acc : List (List SylC)),
        E ∈ L → V ∈ L.foldr (fun X acc2 => altWordCFast false X :: altWordCFast true X :: acc2) acc := by
      intro L acc hEL
      induction L with
      | nil => cases hEL
      | cons hd tl ih =>
          cases hEL with
          | head _ => cases p <;> simp [V]
          | tail _ hm =>
              simp only [List.foldr_cons]
              exact List.Mem.tail _ (List.Mem.tail _ (ih hm))
    have h_outer : ∀ (B : List (List Bool)) (acc : List (List SylC)),
        base ∈ B →
        V ∈ B.foldr (fun b acc0 =>
          (allRotsBoolAux b.length b).foldr
            (fun X acc2 => altWordCFast false X :: altWordCFast true X :: acc2) acc0) acc := by
      intro B acc hbB
      induction B with
      | nil => cases hbB
      | cons hd tl ih =>
          cases hbB with
          | head _ => exact h_inner _ _ hmem_rot
          | tail _ hm =>
              have h_in_acc : ∀ (R : List (List Bool)) (a0 : List (List SylC)),
                  V ∈ a0 → V ∈ R.foldr (fun X acc2 => altWordCFast false X :: altWordCFast true X :: acc2) a0 := by
                intro R a0 hva
                induction R with
                | nil => exact hva
                | cons _ rtl ihr => exact List.Mem.tail _ (List.Mem.tail _ ihr)
              exact h_in_acc _ _ (ih hm)
    exact h_outer _ [] hbase_mem
  obtain ⟨hred, heval⟩ := altWordCFast_map_evalSyl p E
  exact ⟨V, hV_mem, hred, heval, by rw [← heval, evalWord_evalSyl hred]⟩

private theorem isRedZn_all_valid_local (n : ℕ) :
    ∀ {L : List SylZn}, isRedZn n L = true → L.all (validSyl n) = true
  | [], _ => rfl
  | [s], hs => by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hs
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedZn, Bool.and_eq_true] at h
      simp [h.1.1, isRedZn_all_valid_local n h.2]

private theorem isRedZn_revInvZn_local (n : ℕ) :
    ∀ {L : List SylZn}, isRedZn n L = true → isRedZn n (revInvZn n L) = true
  | [], _ => rfl
  | [s], hs => by simpa [revInvZn] using validSyl_invSylZn n hs
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedZn, Bool.and_eq_true] at h
      have ih := isRedZn_revInvZn_local n h.2
      unfold revInvZn at ih ⊢
      rw [List.map_cons, List.reverse_cons, isRedZn_append_iff]
      have hlast : ((s₂ :: tl).map (invSylZn n)).reverse.getLast? = some (invSylZn n s₂) := by
        rw [List.map_cons, List.reverse_cons, List.getLast?_concat]
      rw [ih, isRedZn_singleton_iff, validSyl_invSylZn n h.1.1, hlast, List.head?_singleton]
      have hne : s₁.1 ≠ s₂.1 := bne_iff_ne.mp h.1.2
      simp [show ∀ x : SylZn, (invSylZn n x).1 = x.1 from fun _ => rfl, bne_iff_ne, hne.symm]

private theorem zn_short_core_eval_map {n : ℕ} (hn : n = 3 ∨ n = 4)
    {G₁ G₂ G₃ : List SylZn} {i₁ i₂ i₃ : Fin 12}
    (hr₁ : isRedZn n G₁ = true) (hl₁ : G₁.length ≤ 1)
    (hr₂ : isRedZn n G₂ = true) (hl₂ : G₂.length ≤ 1)
    (hr₃ : isRedZn n G₃ = true) (hl₃ : G₃.length ≤ 1) :
    let F₁' := evalSylZn n G₁ * evalSylZn n (rotRZn n i₁) * (evalSylZn n G₁)⁻¹
    let F₂' := evalSylZn n G₂ * evalSylZn n (rotRZn n i₂) * (evalSylZn n G₂)⁻¹
    let F₃' := evalSylZn n G₃ * evalSylZn n (rotRZn n i₃) * (evalSylZn n G₃)⁻¹
    ∃ (Gz₁ Gz₂ Gz₃ : List SylZ),
      Gz₁ ∈ coatsUpToZFast n 1 ∧ Gz₂ ∈ coatsUpToZFast n 1 ∧ Gz₃ ∈ coatsUpToZFast n 1 ∧
      let Az₁ := redZFast n (Gz₁ ++ rotRZFast n i₁.1 ++ revInvZ n Gz₁)
      let Az₂ := redZFast n (Gz₂ ++ rotRZFast n i₂.1 ++ revInvZ n Gz₂)
      let Az₃ := redZFast n (Gz₃ ++ rotRZFast n i₃.1 ++ revInvZ n Gz₃)
      (cycRedZFast n (redZFast n (redZFast n (Az₁ ++ Az₂) ++ Az₃))).map fromSylZ =
        cycRedZn n (evalWordZn (F₁' * F₂' * F₃')) := by
  intro F₁' F₂' F₃'
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> decide
  obtain ⟨Gz₁, hm₁, hd₁, heq₁⟩ := coatsUpToZFast_complete hn 1 hr₁ hl₁
  obtain ⟨Gz₂, hm₂, hd₂, heq₂⟩ := coatsUpToZFast_complete hn 1 hr₂ hl₂
  obtain ⟨Gz₃, hm₃, hd₃, heq₃⟩ := coatsUpToZFast_complete hn 1 hr₃ hl₃
  have h_one : ∀ (Gz : List SylZ) (G : List SylZn) (idx : Fin 12),
      (∀ x ∈ Gz, x ∈ validSylsZFast n) → Gz.map fromSylZ = G → isRedZn n G = true →
      let Az := redZFast n (Gz ++ rotRZFast n idx.1 ++ revInvZ n Gz)
      let F := evalSylZn n G * evalSylZn n (rotRZn n idx) * (evalSylZn n G)⁻¹
      (∀ y ∈ Az, y ∈ validSylsZFast n) ∧ Az.map fromSylZ = evalWordZn F := by
    intro Gz G idx hdom hmap hG_red Az F
    obtain ⟨hrot_dom, hrot_map⟩ := rotRZFast_map hn idx
    obtain ⟨hrev_dom, hrev_map⟩ := revInvZ_map hn hdom
    have hcat_dom : ∀ x ∈ (Gz ++ rotRZFast n idx.1 ++ revInvZ n Gz), x ∈ validSylsZFast n := by
      intro x hx
      rw [List.mem_append, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact hdom x hx
      · exact hrot_dom x hx
      · exact hrev_dom x hx
    obtain ⟨hAz_dom, hAz_map⟩ := redZFast_map hn hcat_dom
    refine ⟨hAz_dom, ?_⟩
    dsimp [Az] at hAz_map ⊢
    rw [hAz_map, List.map_append, List.map_append, hrot_map, hrev_map, hmap]
    have hval_cat : (G ++ rotRZn n idx ++ revInvZn n G).all (validSyl n) = true := by
      have hn3 : 3 ≤ n := by rcases hn with rfl | rfl <;> decide
      obtain ⟨_, _, _, _, _, _, _, _, hrv, _⟩ := rotRZn_props hn3 idx
      rw [List.all_append, List.all_append, isRedZn_all_valid_local n hG_red, hrv,
        isRedZn_all_valid_local n (isRedZn_revInvZn_local n hG_red)]
      rfl
    rw [← evalWordZn_evalSylZn_eq_redListZn n hval_cat, evalSylZn_append, evalSylZn_append,
      evalSylZn_revInvZn hn1 G]
  obtain ⟨hA₁_d, hA₁_m⟩ := h_one Gz₁ G₁ i₁ hd₁ heq₁ hr₁
  obtain ⟨hA₂_d, hA₂_m⟩ := h_one Gz₂ G₂ i₂ hd₂ heq₂ hr₂
  obtain ⟨hA₃_d, hA₃_m⟩ := h_one Gz₃ G₃ i₃ hd₃ heq₃ hr₃
  let Az₁ := redZFast n (Gz₁ ++ rotRZFast n i₁.1 ++ revInvZ n Gz₁)
  let Az₂ := redZFast n (Gz₂ ++ rotRZFast n i₂.1 ++ revInvZ n Gz₂)
  let Az₃ := redZFast n (Gz₃ ++ rotRZFast n i₃.1 ++ revInvZ n Gz₃)
  have h12_dom : ∀ x ∈ Az₁ ++ Az₂, x ∈ validSylsZFast n := by
    intro x hx; rw [List.mem_append] at hx; exact hx.elim (hA₁_d x) (hA₂_d x)
  obtain ⟨hP_d, hP_m⟩ := redZFast_map hn h12_dom
  have hF₁'_mem : F₁' ∈ HZn n := IsRConjZn.mem_HZn ⟨G₁, i₁, hr₁, rfl⟩
  have hF₂'_mem : F₂' ∈ HZn n := IsRConjZn.mem_HZn ⟨G₂, i₂, hr₂, rfl⟩
  have hF₃'_mem : F₃' ∈ HZn n := IsRConjZn.mem_HZn ⟨G₃, i₃, hr₃, rfl⟩
  have hP_word : (redZFast n (Az₁ ++ Az₂)).map fromSylZ = evalWordZn (F₁' * F₂') := by
    rw [hP_m, List.map_append, hA₁_m, hA₂_m]
    have hv : (evalWordZn F₁' ++ evalWordZn F₂').all (validSyl n) = true := by
      rw [List.all_append, isRedZn_all_valid_local n (evalWordZn_isRedZn F₁'),
        isRedZn_all_valid_local n (evalWordZn_isRedZn F₂')]; rfl
    rw [← evalWordZn_evalSylZn_eq_redListZn n hv, evalSylZn_append,
      evalSylZn_evalWordZn n hF₁'_mem, evalSylZn_evalWordZn n hF₂'_mem]
  have h123_dom : ∀ x ∈ redZFast n (Az₁ ++ Az₂) ++ Az₃, x ∈ validSylsZFast n := by
    intro x hx; rw [List.mem_append] at hx; exact hx.elim (hP_d x) (hA₃_d x)
  obtain ⟨hQ_d, hQ_m⟩ := redZFast_map hn h123_dom
  have hQ_word : (redZFast n (redZFast n (Az₁ ++ Az₂) ++ Az₃)).map fromSylZ =
      evalWordZn (F₁' * F₂' * F₃') := by
    rw [hQ_m, List.map_append, hP_word, hA₃_m]
    have hv : (evalWordZn (F₁' * F₂') ++ evalWordZn F₃').all (validSyl n) = true := by
      rw [List.all_append, isRedZn_all_valid_local n (evalWordZn_isRedZn (F₁' * F₂')),
        isRedZn_all_valid_local n (evalWordZn_isRedZn F₃')]; rfl
    rw [← evalWordZn_evalSylZn_eq_redListZn n hv, evalSylZn_append,
      evalSylZn_evalWordZn n ((HZn n).mul_mem hF₁'_mem hF₂'_mem),
      evalSylZn_evalWordZn n hF₃'_mem]
  refine ⟨Gz₁, Gz₂, Gz₃, hm₁, hm₂, hm₃, ?_⟩
  dsimp only
  rw [cycRedZFast_map hn hQ_d, hQ_word]

/-- **Unconditional Three-`R` Obstruction in `ℤ₃ * ℤ₄` (`AK(3)`, Arbitrary `tCount E`):**
For every colored expression `E` with `rCount E ≤ 3`, the cyclically reduced word
`C := cycRedZn 3 (evalWordZn (rhoZn 3 _ (evalColored 3 E)))` satisfies:
`C = [] ∨ C = [(true, 3)] ∨ hasBadSyl 3 C = true ∨ (C.length = 8 ∧ C.count (false, 1) = 4 ∧ C.count (true, 2) = 1 ∧ C.count (true, 3) = 3)`. -/
theorem three_R_zn3_obstruction (E : ColoredExpr) (hr : rCount E ≤ 3) :
    let C := cycRedZn 3 (evalWordZn (rhoZn 3 (by decide) (evalColored 3 E)))
    C = [] ∨
    C = [(true, 3)] ∨
    hasBadSyl 3 C = true ∨
    (C.length = 8 ∧ C.count (false, 1) = 4 ∧ C.count (true, 2) = 1 ∧ C.count (true, 3) = 3) := by
  intro C
  have hn2 : 2 ≤ 3 := by decide
  have hn3 : 3 ≤ 3 := by decide
  rcases hrc_cases : rCount E with _ | ⟨_ | ⟨_ | ⟨_ | _⟩⟩⟩
  · -- `rCount E = 0`
    left
    have h1 := rhoZn_evalColored_rCount_zero hn2 E hrc_cases
    dsimp [C]; rw [h1]; rfl
  · -- `rCount E = 1`
    obtain ⟨bR, c, E_rest, hrc_rest, hsp⟩ := rhoZn_evalColored_split_first_R hn2 E (by omega)
    have hr0 : rhoZn 3 hn2 (evalColored 3 E_rest) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E_rest (by omega)
    have hconj : rhoZn 3 hn2 (evalColored 3 E) =
        rhoZn 3 hn2 c * rhoZn 3 hn2 (zpowBool relAK bR) * (rhoZn 3 hn2 c)⁻¹ := by
      rw [hsp, hr0, mul_one]; simp [rConj, map_mul, map_inv]
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c)
      (rhoZn_mem_HZn hn2 (zpowBool relAK bR))
    right; right; left
    dsimp [C]; rw [hconj, hasBadSyl_of_isRotEqv 3 hrot]
    exact (one_R_zn_obstruction hn3 bR).2
  · -- `rCount E = 2`
    obtain ⟨b₁, c₁, E₁, hr₁, hsp₁⟩ := rhoZn_evalColored_split_first_R hn2 E (by omega)
    obtain ⟨b₂, c₂, E₂, hr₂, hsp₂⟩ := rhoZn_evalColored_split_first_R hn2 E₁ (by omega)
    have hr0 : rhoZn 3 hn2 (evalColored 3 E₂) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E₂ (by omega)
    let g_mid := rhoZn 3 hn2 (c₁⁻¹ * c₂)
    let W_core := rhoZn 3 hn2 (zpowBool relAK b₁) * g_mid *
      rhoZn 3 hn2 (zpowBool relAK b₂) * g_mid⁻¹
    have hconj : rhoZn 3 hn2 (evalColored 3 E) =
        rhoZn 3 hn2 c₁ * W_core * (rhoZn 3 hn2 c₁)⁻¹ := by
      rw [hsp₁, hsp₂, hr0, mul_one]
      dsimp [W_core, g_mid]; simp only [rConj, map_mul, map_inv]; group
    have hW_mem : W_core ∈ HZn 3 :=
      (HZn 3).mul_mem ((HZn 3).mul_mem ((HZn 3).mul_mem (rhoZn_mem_HZn hn2 _)
        (rhoZn_mem_HZn hn2 _)) (rhoZn_mem_HZn hn2 _))
        ((HZn 3).inv_mem (rhoZn_mem_HZn hn2 _))
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c₁) hW_mem
    rcases two_R_zn_obstruction hn3 b₁ b₂ (rhoZn_mem_HZn hn2 (c₁⁻¹ * c₂)) with hnil | hbad
    · left
      have hl := isRotEqv_length hrot
      dsimp [C]; rw [hconj]
      change (cycRedZn 3 (evalWordZn _)).length = (cycRedZn 3 (evalWordZn W_core)).length at hl
      rw [hnil] at hl; exact List.eq_nil_of_length_eq_zero hl
    · right; right; left
      dsimp [C]; rw [hconj, hasBadSyl_of_isRotEqv 3 hrot]; exact hbad
  · -- `rCount E = 3`!
    obtain ⟨b₁, c₁, E₁, hr₁, hsp₁⟩ := rhoZn_evalColored_split_first_R hn2 E (by omega)
    obtain ⟨b₂, c₂, E₂, hr₂, hsp₂⟩ := rhoZn_evalColored_split_first_R hn2 E₁ (by omega)
    obtain ⟨b₃, c₃, E₃, hr₃, hsp₃⟩ := rhoZn_evalColored_split_first_R hn2 E₂ (by omega)
    have hr0 : rhoZn 3 hn2 (evalColored 3 E₃) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E₃ (by omega)
    let F₁ := rhoZn 3 hn2 (rConj b₁ c₁)
    let F₂ := rhoZn 3 hn2 (rConj b₂ c₂)
    let F₃ := rhoZn 3 hn2 (rConj b₃ c₃)
    have hprod : rhoZn 3 hn2 (evalColored 3 E) = F₁ * F₂ * F₃ := by
      rw [hsp₁, hsp₂, hsp₃, hr0, mul_one]; dsimp [F₁, F₂, F₃]; group
    dsimp [C]; rw [hprod]
    rcases three_R_zn_coat_reduction hn3
      (rConj_isRConjZn hn3 b₁ c₁) (rConj_isRConjZn hn3 b₂ c₂) (rConj_isRConjZn hn3 b₃ c₃)
      with ⟨_, hbad⟩ | ⟨G₁, G₂, G₃, i₁, i₂, i₃, hG₁r, hG₁l, hG₂r, hG₂l, hG₃r, hG₃l, hrot⟩
    · exact Or.inr (Or.inr (Or.inl hbad))
    · obtain ⟨Gz₁, Gz₂, Gz₃, hm₁, hm₂, hm₃, hmap_eq⟩ :=
        zn_short_core_eval_map (Or.inl rfl) hG₁r hG₁l hG₂r hG₂l hG₃r hG₃l
      have hm₃_2 : Gz₃ ∈ coatsUpToZFast 3 2 := List.mem_append_right _ hm₃
      have hok := zn3_master_spec i₁.2 i₂.2 i₃.2 hm₁ hm₂ hm₃_2
      dsimp only at hok
      have hsnd := okFinalZn3_sound hok
      dsimp only at hsnd hrot hmap_eq
      rw [hmap_eq] at hsnd
      rcases hsnd with hy3 | hbad' | ⟨hlen8, hx1, hy2, hy3⟩
      · rw [hy3] at hrot
        exact Or.inr (Or.inl (isRotEqv_singleton hrot))
      · exact Or.inr (Or.inr (Or.inl ((hasBadSyl_of_isRotEqv 3 hrot).trans hbad')))
      · right; right; right
        exact ⟨(isRotEqv_length hrot).trans hlen8,
          (count_of_isRotEqv hrot (false, 1)).trans hx1,
          (count_of_isRotEqv hrot (true, 2)).trans hy2,
          (count_of_isRotEqv hrot (true, 3)).trans hy3⟩
  · omega

/-- **Unconditional Three-`R` Obstruction in `ℤ₄ * ℤ₅` (`AK(4)`, Arbitrary `tCount E`):**
For every colored expression `E` with `rCount E ≤ 3`, the cyclically reduced word
`C := cycRedZn 4 (evalWordZn (rhoZn 4 _ (evalColored 4 E)))` satisfies
`C = [] ∨ hasBadSyl 4 C = true`. -/
theorem three_R_zn4_obstruction (E : ColoredExpr) (hr : rCount E ≤ 3) :
    let C := cycRedZn 4 (evalWordZn (rhoZn 4 (by decide) (evalColored 4 E)))
    C = [] ∨ hasBadSyl 4 C = true := by
  intro C
  have hn2 : 2 ≤ 4 := by decide
  have hn3 : 3 ≤ 4 := by decide
  rcases hrc_cases : rCount E with _ | ⟨_ | ⟨_ | ⟨_ | _⟩⟩⟩
  · left
    have h1 := rhoZn_evalColored_rCount_zero hn2 E hrc_cases
    dsimp [C]; rw [h1]; rfl
  · obtain ⟨bR, c, E_rest, _, hsp⟩ := rhoZn_evalColored_split_first_R hn2 E (by omega)
    have hr0 : rhoZn 4 hn2 (evalColored 4 E_rest) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E_rest (by omega)
    have hconj : rhoZn 4 hn2 (evalColored 4 E) =
        rhoZn 4 hn2 c * rhoZn 4 hn2 (zpowBool relAK bR) * (rhoZn 4 hn2 c)⁻¹ := by
      rw [hsp, hr0, mul_one]; simp [rConj, map_mul, map_inv]
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c)
      (rhoZn_mem_HZn hn2 (zpowBool relAK bR))
    right
    dsimp [C]; rw [hconj, hasBadSyl_of_isRotEqv 4 hrot]
    exact (one_R_zn_obstruction hn3 bR).2
  · obtain ⟨b₁, c₁, E₁, _, hsp₁⟩ := rhoZn_evalColored_split_first_R hn2 E (by omega)
    obtain ⟨b₂, c₂, E₂, _, hsp₂⟩ := rhoZn_evalColored_split_first_R hn2 E₁ (by omega)
    have hr0 : rhoZn 4 hn2 (evalColored 4 E₂) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E₂ (by omega)
    let g_mid := rhoZn 4 hn2 (c₁⁻¹ * c₂)
    let W_core := rhoZn 4 hn2 (zpowBool relAK b₁) * g_mid *
      rhoZn 4 hn2 (zpowBool relAK b₂) * g_mid⁻¹
    have hconj : rhoZn 4 hn2 (evalColored 4 E) =
        rhoZn 4 hn2 c₁ * W_core * (rhoZn 4 hn2 c₁)⁻¹ := by
      rw [hsp₁, hsp₂, hr0, mul_one]
      dsimp [W_core, g_mid]; simp only [rConj, map_mul, map_inv]; group
    have hW_mem : W_core ∈ HZn 4 :=
      (HZn 4).mul_mem ((HZn 4).mul_mem ((HZn 4).mul_mem (rhoZn_mem_HZn hn2 _)
        (rhoZn_mem_HZn hn2 _)) (rhoZn_mem_HZn hn2 _))
        ((HZn 4).inv_mem (rhoZn_mem_HZn hn2 _))
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c₁) hW_mem
    rcases two_R_zn_obstruction hn3 b₁ b₂ (rhoZn_mem_HZn hn2 (c₁⁻¹ * c₂)) with hnil | hbad
    · left
      have hl := isRotEqv_length hrot
      dsimp [C]; rw [hconj]
      change (cycRedZn 4 (evalWordZn _)).length = (cycRedZn 4 (evalWordZn W_core)).length at hl
      rw [hnil] at hl; exact List.eq_nil_of_length_eq_zero hl
    · right
      dsimp [C]; rw [hconj, hasBadSyl_of_isRotEqv 4 hrot]; exact hbad
  · obtain ⟨b₁, c₁, E₁, _, hsp₁⟩ := rhoZn_evalColored_split_first_R hn2 E (by omega)
    obtain ⟨b₂, c₂, E₂, _, hsp₂⟩ := rhoZn_evalColored_split_first_R hn2 E₁ (by omega)
    obtain ⟨b₃, c₃, E₃, _, hsp₃⟩ := rhoZn_evalColored_split_first_R hn2 E₂ (by omega)
    have hr0 : rhoZn 4 hn2 (evalColored 4 E₃) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E₃ (by omega)
    let F₁ := rhoZn 4 hn2 (rConj b₁ c₁)
    let F₂ := rhoZn 4 hn2 (rConj b₂ c₂)
    let F₃ := rhoZn 4 hn2 (rConj b₃ c₃)
    have hprod : rhoZn 4 hn2 (evalColored 4 E) = F₁ * F₂ * F₃ := by
      rw [hsp₁, hsp₂, hsp₃, hr0, mul_one]; dsimp [F₁, F₂, F₃]; group
    dsimp [C]; rw [hprod]
    rcases three_R_zn_coat_reduction hn3
      (rConj_isRConjZn hn3 b₁ c₁) (rConj_isRConjZn hn3 b₂ c₂) (rConj_isRConjZn hn3 b₃ c₃)
      with ⟨_, hbad⟩ | ⟨G₁, G₂, G₃, i₁, i₂, i₃, hG₁r, hG₁l, hG₂r, hG₂l, hG₃r, hG₃l, hrot⟩
    · exact Or.inr hbad
    · obtain ⟨Gz₁, Gz₂, Gz₃, hm₁, hm₂, hm₃, hmap_eq⟩ :=
        zn_short_core_eval_map (Or.inr rfl) hG₁r hG₁l hG₂r hG₂l hG₃r hG₃l
      have hok := zn4_master_spec i₁.2 i₂.2 i₃.2 hm₁ hm₂ hm₃
      dsimp only at hok
      obtain ⟨_, hbad'⟩ := okFinalZn4_sound hok
      dsimp only at hbad' hrot hmap_eq
      rw [hmap_eq] at hbad'
      exact Or.inr ((hasBadSyl_of_isRotEqv 4 hrot).trans hbad')
  · omega


-- ============================================================================
-- Section 4b: Three-`T_n` `C₂ * C₃` Finite-Core Bridge & `AK(3)` `3-T_3` Obstruction
-- ============================================================================

theorem c2c3_short_core_eval_map {n : ℕ} (hn : 3 ≤ n)
    {G₁ G₂ : List C2C3Syl} {p₁ p₂ p₃ bs₁ bs₂ bs₃ : Bool} {E₁ E₂ E₃ : List Bool}
    (hCoats : (G₁ = [] ∧ G₂ = []) ∨ (G₁ = [.c1] ∧ G₂ = []) ∨ (G₁ = [.c2] ∧ G₂ = []) ∨
              (G₁ = [.c1] ∧ G₂ = [.c2]) ∨ (G₁ = [.c2] ∧ G₂ = [.c1]))
    (hr₁ : IsRotEqv E₁ (baseNeck n bs₁))
    (hr₂ : IsRotEqv E₂ (baseNeck n bs₂))
    (hr₃ : IsRotEqv E₃ (baseNeck n bs₃)) :
    let F₁' := evalSyl G₁ * evalAlt p₁ E₁ * (evalSyl G₁)⁻¹
    let F₂' := evalSyl G₂ * evalAlt p₂ E₂ * (evalSyl G₂)⁻¹
    let F₃' := evalAlt p₃ E₃
    ∃ (V W U C₁ C₂ : List SylC),
      V ∈ allAltWordsCFast n ∧ W ∈ allAltWordsCFast n ∧ U ∈ allAltWordsCFast n ∧
      ((C₁ = [] ∧ C₂ = []) ∨ (C₁ = [.c1] ∧ C₂ = []) ∨ (C₁ = [.c2] ∧ C₂ = []) ∨
       (C₁ = [.c1] ∧ C₂ = [.c2]) ∨ (C₁ = [.c2] ∧ C₂ = [.c1])) ∧
      let Az₁ := redCFast (C₁ ++ V ++ revInvCFast C₁)
      let Az₂ := redCFast (C₂ ++ W ++ revInvCFast C₂)
      let Az₃ := redCFast ([] ++ U ++ revInvCFast [])
      (redCFast (redCFast (Az₁ ++ Az₂) ++ Az₃)).map fromSylC =
        evalWord (F₁' * F₂' * F₃') := by
  intro F₁' F₂' F₃'
  have hpos : ∀ bs : Bool, 0 < (baseNeck n bs).length := fun bs => by
    rw [baseNeck_length]; omega
  obtain ⟨V, hVm, _, hVe, _⟩ := allAltWordsCFast_complete n (p := p₁) (hpos bs₁) hr₁
  obtain ⟨W, hWm, _, hWe, _⟩ := allAltWordsCFast_complete n (p := p₂) (hpos bs₂) hr₂
  obtain ⟨U, hUm, _, hUe, _⟩ := allAltWordsCFast_complete n (p := p₃) (hpos bs₃) hr₃
  let C₁ := G₁.map toSylC
  let C₂ := G₂.map toSylC
  have hC₁_map : C₁.map fromSylC = G₁ := by
    dsimp [C₁]; rw [List.map_map]
    have hid : (fromSylC ∘ toSylC) = id := funext fromSylC_toSylC
    rw [hid, List.map_id]
  have hC₂_map : C₂.map fromSylC = G₂ := by
    dsimp [C₂]; rw [List.map_map]
    have hid : (fromSylC ∘ toSylC) = id := funext fromSylC_toSylC
    rw [hid, List.map_id]
  have hCoatsC :
      (C₁ = [] ∧ C₂ = []) ∨ (C₁ = [.c1] ∧ C₂ = []) ∨ (C₁ = [.c2] ∧ C₂ = []) ∨
      (C₁ = [.c1] ∧ C₂ = [.c2]) ∨ (C₁ = [.c2] ∧ C₂ = [.c1]) := by
    rcases hCoats with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  let Az₁ := redCFast (C₁ ++ V ++ revInvCFast C₁)
  let Az₂ := redCFast (C₂ ++ W ++ revInvCFast C₂)
  let Az₃ := redCFast ([] ++ U ++ revInvCFast [])
  have hAz₁ : Az₁.map fromSylC = evalWord F₁' := by
    dsimp [Az₁, F₁']
    rw [redCFast_map, List.map_append, List.map_append, revInvCFast_map, hC₁_map,
      ← evalWord_evalSyl_eq_evalList, evalSyl_append, evalSyl_append, evalSyl_revInvList, hVe]
  have hAz₂ : Az₂.map fromSylC = evalWord F₂' := by
    dsimp [Az₂, F₂']
    rw [redCFast_map, List.map_append, List.map_append, revInvCFast_map, hC₂_map,
      ← evalWord_evalSyl_eq_evalList, evalSyl_append, evalSyl_append, evalSyl_revInvList, hWe]
  have hAz₃ : Az₃.map fromSylC = evalWord F₃' := by
    dsimp [Az₃, F₃', revInvCFast]
    rw [List.append_nil, redCFast_map, ← evalWord_evalSyl_eq_evalList, hUe]
  have hF₁'_m : F₁' ∈ HC2C3 :=
    HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
      (HC2C3.inv_mem (evalSyl_mem_closure _))
  have hF₂'_m : F₂' ∈ HC2C3 :=
    HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
      (HC2C3.inv_mem (evalSyl_mem_closure _))
  have hF₃'_m : F₃' ∈ HC2C3 := evalAlt_mem_closure _ _
  have hP_m : (redCFast (Az₁ ++ Az₂)).map fromSylC = evalWord (F₁' * F₂') := by
    rw [redCFast_map, List.map_append, hAz₁, hAz₂, ← evalWord_evalSyl_eq_evalList,
      evalSyl_append, evalSyl_evalWord hF₁'_m, evalSyl_evalWord hF₂'_m]
  have hQ_m : (redCFast (redCFast (Az₁ ++ Az₂) ++ Az₃)).map fromSylC =
      evalWord (F₁' * F₂' * F₃') := by
    rw [redCFast_map, List.map_append, hP_m, hAz₃, ← evalWord_evalSyl_eq_evalList,
      evalSyl_append, evalSyl_evalWord (HC2C3.mul_mem hF₁'_m hF₂'_m), evalSyl_evalWord hF₃'_m]
  exact ⟨V, W, U, C₁, C₂, hVm, hWm, hUm, hCoatsC, hQ_m⟩

/-- **Unconditional Three-`T_3` Obstruction in `C₂ * C₃` (`AK(3)`, Zero Bridge Caps):**
For any three conjugates `F₁, F₂, F₃` of `(rhoC2C3 (TnWord 3))^±1` in `C₂ * C₃`,
`N := cycRedC2C3 (evalWord (F₁ * F₂ * F₃))` satisfies:
`N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N ∨ (N.count true = 4 ∧ N.count false = 5) ∨ (N.count true = 4 ∧ N.count false = 7)`. -/
theorem three_T_c2c3_3_obstruction {F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    (h1 : IsTConjC2C3 3 F₁) (h2 : IsTConjC2C3 3 F₂) (h3 : IsTConjC2C3 3 F₃) :
    let N := cycRedC2C3 (evalWord (F₁ * F₂ * F₃))
    N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N ∨
    (N.count true = 4 ∧ N.count false = 5) ∨
    (N.count true = 4 ∧ N.count false = 7) := by
  intro N
  rcases three_T_c2c3_coat_reduction (by decide) h1 h2 h3 with
    ⟨_, hbad⟩ | ⟨G₁, G₂, p₁, p₂, p₃, bs₁, bs₂, bs₃, E₁, E₂, E₃, hCoats, hr₁, hr₂, hr₃, hrot⟩
  · rcases hbad with hadj | hrun
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr (Or.inl hrun))
  · obtain ⟨V, W, U, C₁, C₂, hV, hW, hU, hCoatsC, hQ_map⟩ :=
      c2c3_short_core_eval_map (by decide) hCoats hr₁ hr₂ hr₃
    have hok := c2c3_3_master_spec hV hW hU hCoatsC
    dsimp only at hok hQ_map hrot
    have hsnd := okFinalC2C3_3_sound hok
    dsimp only at hsnd
    rw [hQ_map] at hsnd
    rw [isRotEqv_length hrot, cycAdjTT_of_isRotEqv hrot, cycRun3_of_isRotEqv hrot,
      count_of_isRotEqv hrot true, count_of_isRotEqv hrot false]
    exact hsnd

theorem three_T_c2c3_3_type_obstruction
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 3 E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    {w : Word 2} (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    let N := cycRedC2C3 (evalWord (rhoC2C3 w))
    N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N ∨
    (N.count true = 4 ∧ N.count false = 5) ∨
    (N.count true = 4 ∧ N.count false = 7) := by
  have hr1 : ∀ (bR : Bool) (a : Word 2), rhoC2C3 (rConj bR a) = 1 := by
    intro bR a; unfold rConj; cases bR <;> simp [zpowBool, map_mul, map_inv, rhoC2C3_relAK]
  rcases hform with ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ |
                    ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩
  · have hrho : rhoC2C3 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        rhoC2C3 (sConj S₀ b₁ d₁) * rhoC2C3 (sConj S₀ b₂ d₂) * rhoC2C3 (sConj S₀ b₃ d₃) := by
      simp [map_mul, hr1, mul_assoc]
    dsimp only; rw [hrho]
    exact three_T_c2c3_3_obstruction
      (sConj_tCount_one_isTConjC2C3 3 hS0 ht1 b₁ d₁)
      (sConj_tCount_one_isTConjC2C3 3 hS0 ht1 b₂ d₂)
      (sConj_tCount_one_isTConjC2C3 3 hS0 ht1 b₃ d₃)
  · have hrho : rhoC2C3 (rConj bR₁ a₁ * rConj bR₂ a₂ *
          sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        rhoC2C3 (sConj S₀ b₁ d₁) * rhoC2C3 (sConj S₀ b₂ d₂) * rhoC2C3 (sConj S₀ b₃ d₃) := by
      simp [map_mul, hr1, mul_assoc]
    dsimp only; rw [hrho]
    exact three_T_c2c3_3_obstruction
      (sConj_tCount_one_isTConjC2C3 3 hS0 ht1 b₁ d₁)
      (sConj_tCount_one_isTConjC2C3 3 hS0 ht1 b₂ d₂)
      (sConj_tCount_one_isTConjC2C3 3 hS0 ht1 b₃ d₃)

-- Exact `wordB` Boolean necklace combinators for Christoffel candidates in `{gx * gy⁻¹, gy⁻¹}`

def bSlope1 (k : ℕ) : List Bool := repL k [true, false] ++ [false]

theorem evalSyl_wordB_pow (B : List Bool) :
    ∀ k : ℕ, (evalSyl (wordB B)) ^ k = evalSyl (wordB (repL k B))
  | 0 => rfl
  | k + 1 => by
      rw [pow_succ', repL, wordB_append, evalSyl_append, evalSyl_wordB_pow B k]

theorem rhoC2C3_gx_gy_inv_wordB :
    rhoC2C3 (gx * gy⁻¹) = evalSyl (wordB [true, false]) := by
  have hx := evalSyl_wordB_rep_true 1
  have hy := evalSyl_wordB_rep_false 1
  simp only [List.replicate, pow_one] at hx hy
  rw [map_mul, map_inv, rhoC2C3_gx, rhoC2C3_gy, ← hx, ← hy, ← evalSyl_append, ← wordB_append]
  rfl

theorem rhoC2C3_gy_inv_wordB :
    rhoC2C3 gy⁻¹ = evalSyl (wordB [false]) := by
  have hy := evalSyl_wordB_rep_false 1
  simp only [List.replicate, pow_one] at hy
  rw [map_inv, rhoC2C3_gy, ← hy]

theorem rhoC2C3_wSlope1_wordB (k : ℕ) :
    rhoC2C3 (wSlope1 k) = evalSyl (wordB (bSlope1 k)) := by
  unfold wSlope1 bSlope1
  rw [map_mul, map_pow, rhoC2C3_gx_gy_inv_wordB, rhoC2C3_gy_inv_wordB,
    evalSyl_wordB_pow, ← evalSyl_append, ← wordB_append]

theorem cycRedC2C3_conj_wordB {w u : Word 2} {B : List Bool}
    (hB : B ≠ []) (hu : rhoC2C3 u = evalSyl (wordB B)) (hc : IsConj w u) :
    IsRotEqv (cycRedC2C3 (evalWord (rhoC2C3 w))) B := by
  obtain ⟨c, hcw⟩ := isConj_iff.mp hc
  have hmap : rhoC2C3 c * rhoC2C3 w * (rhoC2C3 c)⁻¹ = evalSyl (wordB B) := by
    rw [← hu, ← hcw, map_mul, map_mul, map_inv]
  have hrot := isRotEqv_cycRed_conj_closure (rhoC2C3_mem_closure c) (rhoC2C3_mem_closure w)
  rw [hmap, evalWord_evalSyl (isRedC2C3_wordB B), cycRedC2C3_wordB hB] at hrot
  exact Relation.EqvGen.symm _ _ hrot

def okNeck3 (B : List Bool) : Bool :=
  Nat.ble B.length 1 || Nat.ble 1 (cycAdjTT B) || Nat.ble 1 (cycRun3 B) ||
  (Nat.beq (B.count true) 4 && Nat.beq (B.count false) 5) ||
  (Nat.beq (B.count true) 4 && Nat.beq (B.count false) 7)

def okNeck4 (B : List Bool) : Bool :=
  Nat.ble B.length 1 || Nat.ble 1 (cycAdjTT B) || Nat.ble 1 (cycRun3 B)

theorem not_type_ak3_of_okNeck3_false
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 3 E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    {w u : Word 2} {B : List Bool}
    (hB : B ≠ []) (hu : rhoC2C3 u = evalSyl (wordB B))
    (hok_f : okNeck3 B = false)
    (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    ¬ IsConj w u := by
  intro hc
  have hrot := cycRedC2C3_conj_wordB hB hu hc
  have hobs := three_T_c2c3_3_type_obstruction hS0 ht1 hform
  dsimp only at hobs
  rw [isRotEqv_length hrot, cycAdjTT_of_isRotEqv hrot, cycRun3_of_isRotEqv hrot,
    count_of_isRotEqv hrot true, count_of_isRotEqv hrot false] at hobs
  have hok_t : okNeck3 B = true := by
    unfold okNeck3
    simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq]
    rcases hobs with h1 | h2 | h3 | h4 | h5
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    · exact Or.inl (Or.inl (Or.inr h3))
    · exact Or.inl (Or.inr h4)
    · exact Or.inr h5
  rw [hok_f] at hok_t; cases hok_t

-- Explicit `wordB` lists for all `k₀ = 1` Christoffel candidates

def bR2NegSucc (n j : ℕ) : List Bool :=
  repL (j + 1) (bSlope1 n) ++ bSlope1 (n - 1) ++ repL j (bSlope1 n) ++ bSlope1 (n - 1)

theorem rhoC2C3_wR2NegSucc_wordB (n j : ℕ) :
    rhoC2C3 (wR2NegSucc n j) = evalSyl (wordB (bR2NegSucc n j)) := by
  unfold wR2NegSucc bR2NegSucc
  simp only [map_mul, map_pow, rhoC2C3_wSlope1_wordB, evalSyl_wordB_pow,
    wordB_append, evalSyl_append, mul_assoc]

def bR2Pos (n q : ℕ) : List Bool :=
  ([true, false] ++ repL q (bSlope1 n)) ++ ([true, false] ++ repL (q + 1) (bSlope1 n))

theorem rhoC2C3_wR2Pos_wordB (n q : ℕ) :
    rhoC2C3 (wR2Pos n q) = evalSyl (wordB (bR2Pos n q)) := by
  unfold wR2Pos bR2Pos
  rw [map_mul, map_mul rhoC2C3 (gx * gy⁻¹), map_mul rhoC2C3 (gx * gy⁻¹),
    map_pow, map_pow, rhoC2C3_gx_gy_inv_wordB, rhoC2C3_wSlope1_wordB,
    evalSyl_wordB_pow, evalSyl_wordB_pow]
  simp only [wordB_append, evalSyl_append, mul_assoc]

def bR1Neg (n m : ℕ) : List Bool := repL m (bSlope1 n) ++ bSlope1 (n - 1)

theorem rhoC2C3_wR1Neg_wordB (n m : ℕ) :
    rhoC2C3 (wR1Neg n m) = evalSyl (wordB (bR1Neg n m)) := by
  unfold wR1Neg bR1Neg
  simp only [map_mul, map_pow, rhoC2C3_wSlope1_wordB, evalSyl_wordB_pow,
    wordB_append, evalSyl_append]

def bR1Pos (n m : ℕ) : List Bool := [true, false] ++ repL (m + 1) (bSlope1 n)

theorem rhoC2C3_wR1Pos_wordB (n m : ℕ) :
    rhoC2C3 (wR1Pos n m) = evalSyl (wordB (bR1Pos n m)) := by
  unfold wR1Pos bR1Pos
  rw [map_mul, map_pow, rhoC2C3_gx_gy_inv_wordB, rhoC2C3_wSlope1_wordB, evalSyl_wordB_pow,
    wordB_append, evalSyl_append]

def bAb5_8 : List Bool := bR1Neg 2 2

theorem rhoC2C3_wAb5_8_wordB : rhoC2C3 wAb5_8 = evalSyl (wordB bAb5_8) :=
  rhoC2C3_wR1Neg_wordB 2 2

def bAb8_11 : List Bool := bR1Neg 3 2

theorem rhoC2C3_wAb8_11_wordB : rhoC2C3 wAb8_11 = evalSyl (wordB bAb8_11) :=
  rhoC2C3_wR1Neg_wordB 3 2

def bAb17_20 : List Bool :=
  (repL 2 [true, false] ++ bSlope1 4) ++ (repL 2 [true, false] ++ bSlope1 4) ++
    ([true, false] ++ bSlope1 4)

theorem rhoC2C3_wAb17_20_wordB : rhoC2C3 wAb17_20 = evalSyl (wordB bAb17_20) := by
  unfold wAb17_20 bAb17_20
  rw [map_mul, map_mul rhoC2C3 (_ * wSlope1 4),
    map_mul rhoC2C3 ((gx * gy⁻¹) ^ 2), map_mul rhoC2C3 (gx * gy⁻¹),
    map_pow, rhoC2C3_gx_gy_inv_wordB, rhoC2C3_wSlope1_wordB, evalSyl_wordB_pow]
  simp only [wordB_append, evalSyl_append, mul_assoc]

-- ============================================================================
-- Section 5: Unconditional `AK(3)` `rCount ≤ 3` Classification & `m = 4` Collapse
-- ============================================================================

private theorem isConj_inv_iff {u v : Word 2} (h : IsConj u⁻¹ v) : IsConj u v⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨c, ?_⟩
  rw [← hc]; group

/-- **Complete Unconditional Normal-Closure Classification for `rCount E ≤ 3` on `AK(3)` (`ac-00399`):**
For **every** colored expression `E : ColoredExpr` with `rCount E ≤ 3` (at **any** unbounded `tCount E`,
with zero route assumptions), if `evalColored 3 E` is primitive in `Word 2`, then `evalColored 3 E`
is conjugate in `Word 2` to `gy`, `gy⁻¹`, `wSlope1 4` (`(x Y)⁴ Y`), or `(wSlope1 4)⁻¹`. -/
theorem rCount_le_three_classification_ak3 (E : ColoredExpr) (hr : rCount E ≤ 3)
    (hprim : IsPrimitive (evalColored 3 E)) :
    IsConj (evalColored 3 E) gy ∨
    IsConj (evalColored 3 E) gy⁻¹ ∨
    IsConj (evalColored 3 E) (wSlope1 4) ∨
    IsConj (evalColored 3 E) (wSlope1 4)⁻¹ := by
  have hexp := expSum_evalColored 3 E
  have hr_abs : |rSignedSum E| ≤ 3 := by
    have h1 := abs_rSignedSum_le_rCount E; omega
  have hzn_pos := three_R_zn3_obstruction E hr
  have hzn_inv := three_R_zn3_obstruction (invColored E) (by rw [rCount_inv]; exact hr)
  rw [evalColored_inv] at hzn_inv
  dsimp only at hzn_pos hzn_inv
  rcases abs_r_le_three_primitive_trichotomy (n := 3) (by decide) hprim hexp.1 hexp.2 hr_abs with
    ⟨_, hgy⟩ | hxy | ⟨v, hgv, hpv, hcv⟩
  · rcases hgy with hc | hc
    · exact Or.inl hc
    · exact Or.inr (Or.inl hc)
  · exfalso
    rcases hxy with hc | hc
    · obtain ⟨hlen2, hnobad⟩ := conj_gx_mul_gy_inv_zn_len2 (n := 3) (by decide) hc
      rcases hzn_pos with h0 | h1 | hbad | ⟨h8, _⟩
      · rw [h0] at hlen2; cases hlen2
      · rw [h1] at hlen2; cases hlen2
      · rw [hnobad] at hbad; cases hbad
      · omega
    · obtain ⟨hlen2, hnobad⟩ := conj_gx_mul_gy_inv_zn_len2 (n := 3) (by decide) hc
      rcases hzn_inv with h0 | h1 | hbad | ⟨h8, _⟩
      · rw [h0] at hlen2; cases hlen2
      · rw [h1] at hlen2; cases hlen2
      · rw [hnobad] at hbad; cases hbad
      · omega
  · rcases hcv with hc | hc
    · obtain ⟨hlen_ge2, hnobad, hcx, hcy⟩ := conj_goodPosWord_zn_counts (n := 3) (by decide) hgv hc
      rcases hzn_pos with h0 | h1 | hbad | ⟨_, hx4, hy2_1, _⟩
      · rw [h0] at hlen_ge2; simp at hlen_ge2
      · rw [h1] at hlen_ge2; simp at hlen_ge2
      · rw [hnobad] at hbad; cases hbad
      · have hv0 : expSum 0 v = 4 := by rw [← hcx, hx4]; rfl
        have hv1 : expSum 1 v = -5 := by
          have hsub : (3 - 1 : ℕ) = 2 := rfl
          rw [hsub, hy2_1] at hcy
          omega
        have hc4 : IsConj v (wSlope1 4) := by
          apply primitive_conj_of_expSum v (wSlope1 4) hpv (isPrimitive_wSlope1 4)
          · rw [hv0, (expSum_wSlope1 4).1]; rfl
          · rw [hv1, (expSum_wSlope1 4).2]; rfl
        exact Or.inr (Or.inr (Or.inl (hc.trans hc4)))
    · obtain ⟨hlen_ge2, hnobad, hcx, hcy⟩ := conj_goodPosWord_zn_counts (n := 3) (by decide) hgv hc
      rcases hzn_inv with h0 | h1 | hbad | ⟨_, hx4, hy2_1, _⟩
      · rw [h0] at hlen_ge2; simp at hlen_ge2
      · rw [h1] at hlen_ge2; simp at hlen_ge2
      · rw [hnobad] at hbad; cases hbad
      · have hv0 : expSum 0 v = 4 := by rw [← hcx, hx4]; rfl
        have hv1 : expSum 1 v = -5 := by
          have hsub : (3 - 1 : ℕ) = 2 := rfl
          rw [hsub, hy2_1] at hcy
          omega
        have hc4 : IsConj v (wSlope1 4) := by
          apply primitive_conj_of_expSum v (wSlope1 4) hpv (isPrimitive_wSlope1 4)
          · rw [hv0, (expSum_wSlope1 4).1]; rfl
          · rw [hv1, (expSum_wSlope1 4).2]; rfl
        exact Or.inr (Or.inr (Or.inr (isConj_inv_iff (hc.trans hc4))))

/-- **Unconditional Normal-Closure Impossibility for `rCount E ≤ 3` on `AK(4)` (`∀ tCount E`):**
No colored expression `E` with `rCount E ≤ 3` evaluates to a primitive word on `AK(4)` (`n = 4`).
Sharp at `rCount = 4` (`certY 4`). -/
theorem rCount_le_three_never_primitive_ak4 (E : ColoredExpr) (hr : rCount E ≤ 3) :
    ¬ IsPrimitive (evalColored 4 E) := by
  intro hprim
  have hexp := expSum_evalColored 4 E
  have hr_abs : |rSignedSum E| ≤ 3 := by
    have h1 := abs_rSignedSum_le_rCount E; omega
  have hzn_pos := three_R_zn4_obstruction E hr
  have hzn_inv := three_R_zn4_obstruction (invColored E) (by rw [rCount_inv]; exact hr)
  rw [evalColored_inv] at hzn_inv
  dsimp only at hzn_pos hzn_inv
  rcases abs_r_le_three_primitive_trichotomy (n := 4) (by decide) hprim hexp.1 hexp.2 hr_abs with
    ⟨hn3, _⟩ | hxy | ⟨v, hgv, _, hcv⟩
  · cases hn3
  · rcases hxy with hc | hc
    · obtain ⟨hlen2, hnobad⟩ := conj_gx_mul_gy_inv_zn_len2 (n := 4) (by decide) hc
      rcases hzn_pos with h0 | hbad
      · rw [h0] at hlen2; cases hlen2
      · rw [hnobad] at hbad; cases hbad
    · obtain ⟨hlen2, hnobad⟩ := conj_gx_mul_gy_inv_zn_len2 (n := 4) (by decide) hc
      rcases hzn_inv with h0 | hbad
      · rw [h0] at hlen2; cases hlen2
      · rw [hnobad] at hbad; cases hbad
  · rcases hcv with hc | hc
    · obtain ⟨hlen_ge2, hnobad, _, _⟩ := conj_goodPosWord_zn_counts (n := 4) (by decide) hgv hc
      rcases hzn_pos with h0 | hbad
      · rw [h0] at hlen_ge2; simp at hlen_ge2
      · rw [hnobad] at hbad; cases hbad
    · obtain ⟨hlen_ge2, hnobad, _, _⟩ := conj_goodPosWord_zn_counts (n := 4) (by decide) hgv hc
      rcases hzn_inv with h0 | hbad
      · rw [h0] at hlen_ge2; simp at hlen_ge2
      · rw [hnobad] at hbad; cases hbad

theorem ak4_rCount_four_sharp_certY :
    evalColored 4 (certY 4) = gy ∧
    IsPrimitive (evalColored 4 (certY 4)) ∧
    rCount (certY 4) = 4 ∧
    tCount (certY 4) = 3 := by
  obtain ⟨hev, ht, hr⟩ := three_T_certY_exact_all_n (n := 4) (by decide)
  exact ⟨hev, by rw [hev]; exact ⟨autSwapXY, by simp [autSwapXY_gx]⟩, hr, ht⟩

private theorem expSum_of_isConj_s5 (i : Fin 2) {u v : Word 2} (h : IsConj u v) :
    expSum i u = expSum i v := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp [expSum_mul, expSum_inv]

/-- **Unconditional Elimination of `W_{34}` (`Type34 (TnWord 3)`) on `AK(3)` (`ac-00399`):**
No `3 R + 4 T_3` product (`Type34 (TnWord 3) w`) is primitive in `Word 2`. -/
theorem ak3_type34_impossible {w : Word 2} (hw : Type34 (TnWord 3) w) :
    ¬ IsPrimitive w := by
  intro hprim
  let E_T : ColoredExpr := [⟨true, true, 1⟩]
  have hET_eval : evalColored 3 E_T = TnWord 3 := by
    simp [E_T, evalColored, evalFactor, baseRelator]
  obtain ⟨Ec, hEc_ev, hEc_t, hEc_r⟩ := hw.exists_colored 3 hET_eval rfl
  have hET_r : rCount E_T = 0 := rfl
  have hrc3 : rCount Ec ≤ 3 := by rw [hET_r] at hEc_r; omega
  have hexp := expSum_evalColored 3 Ec
  rw [hEc_ev] at hexp
  have hpar := tCount_mod_two_eq_tSignedSum_mod_two Ec
  rw [hEc_t] at hpar
  have hsum_even : (expSum 0 w + expSum 1 w) % 2 = 0 := by
    have hs : expSum 0 w + expSum 1 w = -tSignedSum Ec := by linarith [hexp.1, hexp.2]
    rw [hs]; omega
  have hcls := rCount_le_three_classification_ak3 Ec hrc3 (by rwa [hEc_ev])
  rw [hEc_ev] at hcls
  rcases hcls with hc | hc | hc | hc
  · rw [expSum_of_isConj_s5 0 hc, expSum_of_isConj_s5 1 hc] at hsum_even
    simp [gy, expSum_of] at hsum_even
  · rw [expSum_of_isConj_s5 0 hc, expSum_of_isConj_s5 1 hc] at hsum_even
    simp [gy, expSum_inv, expSum_of] at hsum_even
  · rw [expSum_of_isConj_s5 0 hc, expSum_of_isConj_s5 1 hc,
      (expSum_wSlope1 4).1, (expSum_wSlope1 4).2] at hsum_even
    norm_num at hsum_even
  · rw [expSum_of_isConj_s5 0 hc, expSum_of_isConj_s5 1 hc, expSum_inv, expSum_inv,
      (expSum_wSlope1 4).1, (expSum_wSlope1 4).2] at hsum_even
    norm_num at hsum_even

/-- **Unconditional Restriction of `W_{35}` (`Type35 (TnWord 3)`) on `AK(3)` (`ac-00399`):**
Every primitive `3 R + 5 T_3` word (`Type35 (TnWord 3) w`) is conjugate in `Word 2` to
`gy^±1` (`(0, ±1)`) or `(wSlope1 4)^±1` (`(±4, ∓5)`). -/
theorem ak3_type35_restricted {w : Word 2} (hw : Type35 (TnWord 3) w)
    (hprim : IsPrimitive w) :
    IsConj w gy ∨ IsConj w gy⁻¹ ∨ IsConj w (wSlope1 4) ∨ IsConj w (wSlope1 4)⁻¹ := by
  let E_T : ColoredExpr := [⟨true, true, 1⟩]
  have hET_eval : evalColored 3 E_T = TnWord 3 := by
    simp [E_T, evalColored, evalFactor, baseRelator]
  obtain ⟨Ec, hEc_ev, _, hEc_r⟩ := hw.exists_colored 3 hET_eval rfl
  have hET_r : rCount E_T = 0 := rfl
  have hrc3 : rCount Ec ≤ 3 := by rw [hET_r] at hEc_r; omega
  have hcls := rCount_le_three_classification_ak3 Ec hrc3 (by rwa [hEc_ev])
  rwa [hEc_ev] at hcls

private theorem ak3_okNeck3_checks :
    okNeck3 (bSlope1 1) = false ∧
    okNeck3 (bSlope1 2) = false ∧
    okNeck3 (bSlope1 3) = false ∧
    okNeck3 (bSlope1 5) = false ∧
    okNeck3 (bSlope1 6) = false ∧
    okNeck3 bAb5_8 = false ∧
    okNeck3 (bR2NegSucc 3 0) = false ∧
    okNeck3 bAb8_11 = false ∧
    okNeck3 (bR2NegSucc 4 0) = false ∧
    okNeck3 (bR2Pos 3 1) = false ∧
    okNeck3 (bR1Pos 4 2) = false ∧
    okNeck3 (bR2Pos 4 1) = false := by
  decide

private theorem type_t_values (n : ℕ) {S₀ w : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    expSum 0 w + expSum 1 w = -1 ∨ expSum 0 w + expSum 1 w = 1 ∨
    expSum 0 w + expSum 1 w = -3 ∨ expSum 0 w + expSum 1 w = 3 := by
  have hexp_S0 := expSum_evalColored n E_S0
  rw [hS0] at hexp_S0
  have hσ : tSignedSum E_S0 = 1 ∨ tSignedSum E_S0 = -1 := by
    have hlen : (tSigns E_S0).length = 1 := by rw [tSigns_length, ht1]
    rcases hts : tSigns E_S0 with _ | ⟨b₀, _ | _⟩
    · rw [hts] at hlen; cases hlen
    · rw [tSignedSum_eq_signsSum, hts]; cases b₀ <;> simp [signsSum, signInt]
    · rw [hts] at hlen; simp at hlen
  have hr_sum : ∀ bR a, expSum 0 (rConj bR a) + expSum 1 (rConj bR a) = 0 := by
    intro bR a; unfold rConj; cases bR <;> simp [zpowBool, expSum_mul, expSum_inv, expSum_relAK]
  have hs_sum : ∀ bS d, expSum 0 (sConj S₀ bS d) + expSum 1 (sConj S₀ bS d) =
      -(signInt bS * tSignedSum E_S0) := by
    intro bS d; unfold sConj
    cases bS <;> (simp [zpowBool, signInt, expSum_mul, expSum_inv, hexp_S0.1, hexp_S0.2]; ring)
  rcases hform with ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ |
                    ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩
  · have htot : expSum 0 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) +
        expSum 1 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        -((signInt b₁ + signInt b₂ + signInt b₃) * tSignedSum E_S0) := by
      simp only [expSum_mul]
      linarith [hr_sum bR a, hs_sum b₁ d₁, hs_sum b₂ d₂, hs_sum b₃ d₃]
    rw [htot]
    rcases hσ with h1 | h1 <;> rw [h1] <;>
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]
  · have htot : expSum 0 (rConj bR₁ a₁ * rConj bR₂ a₂ *
          sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) +
        expSum 1 (rConj bR₁ a₁ * rConj bR₂ a₂ *
          sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        -((signInt b₁ + signInt b₂ + signInt b₃) * tSignedSum E_S0) := by
      simp only [expSum_mul]
      linarith [hr_sum bR₁ a₁, hr_sum bR₂ a₂, hs_sum b₁ d₁, hs_sum b₂ d₂, hs_sum b₃ d₃]
    rw [htot]
    rcases hσ with h1 | h1 <;> rw [h1] <;>
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]

/-- **Unconditional Elimination of `W_{43}` (`k₀ = 1` `Type13 S₀`) on `AK(3)` (`ac-00399`):**
For **every** `S₀` with `evalColored 3 E_S0 = S₀`, `tCount E_S0 = 1`, and `rCount E_S0 = 1`,
**no** `Type13 S₀ w` word (`1 R + 3 S₀`, `4 R + 3 T_3`) is primitive in `Word 2`. -/
theorem ak3_w43_k0_one_type13_impossible
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 3 E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hr1 : rCount E_S0 = 1)
    {w : Word 2} (hw : Type13 S₀ w) :
    ¬ IsPrimitive w := by
  have neg_sum_case : ∀ u : Word 2, Type13 S₀ u → IsPrimitive u →
      (expSum 0 u + expSum 1 u = -1 ∨ expSum 0 u + expSum 1 u = -3) → False := by
    intro u hu hpu hsum
    obtain ⟨hpar, hr4, ht1_r⟩ := k0_one_type13_r_even 3 hS0 ht1 hr1 hu
    have hchk := ak3_okNeck3_checks
    rcases hsum with hm1 | hm3
    · -- `expSum 0 u + expSum 1 u = -1` (`t = 1`): `r ∈ {0, 2, -2}`!
      rcases ht1_r (by rw [hm1]; norm_num) with hr_eq | hr_eq | hr_eq
      · -- `r = 0`: `(3, -4) = wSlope1 3`
        have hc : IsConj u (wSlope1 3) := by
          apply primitive_conj_of_expSum u (wSlope1 3) hpu (isPrimitive_wSlope1 3)
          · rw [(expSum_wSlope1 3).1]; omega
          · rw [(expSum_wSlope1 3).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 3)
          hchk.2.2.1 (Or.inl hu) hc
      · -- `r = 2`: `(5, -6) = wSlope1 5`
        have hc : IsConj u (wSlope1 5) := by
          apply primitive_conj_of_expSum u (wSlope1 5) hpu (isPrimitive_wSlope1 5)
          · rw [(expSum_wSlope1 5).1]; omega
          · rw [(expSum_wSlope1 5).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 5)
          hchk.2.2.2.1 (Or.inl hu) hc
      · -- `r = -2`: `(1, -2) = wSlope1 1`
        have hc : IsConj u (wSlope1 1) := by
          apply primitive_conj_of_expSum u (wSlope1 1) hpu (isPrimitive_wSlope1 1)
          · rw [(expSum_wSlope1 1).1]; omega
          · rw [(expSum_wSlope1 1).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 1)
          hchk.1 (Or.inl hu) hc
    · -- `expSum 0 u + expSum 1 u = -3` (`t = 3`): `r` even and `|r| ≤ 4`, so `r ∈ {-4, -2, 0, 2, 4}`!
      have hbds := abs_le.mp hr4
      have hr_cases :
          expSum 0 u = 5 ∨ expSum 0 u = 7 ∨ expSum 0 u = 9 ∨
          expSum 0 u = 11 ∨ expSum 0 u = 13 := by omega
      rcases hr_cases with hx5 | hx7 | hx9 | hx11 | hx13
      · have hc : IsConj u wAb5_8 := by
          apply primitive_conj_of_expSum u wAb5_8 hpu isPrimitive_wAb5_8
          · rw [hx5, expSum_wAb5_8.1]
          · rw [expSum_wAb5_8.2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) rhoC2C3_wAb5_8_wordB
          hchk.2.2.2.2.2.1 (Or.inl hu) hc
      · have hc : IsConj u (wR2NegSucc 3 0) := by
          apply primitive_conj_of_expSum u (wR2NegSucc 3 0) hpu (isPrimitive_wR2NegSucc (by decide) 0)
          · rw [hx7, (expSum_wR2NegSucc (n := 3) (by decide) 0).1]; norm_num
          · rw [(expSum_wR2NegSucc (n := 3) (by decide) 0).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR2NegSucc_wordB 3 0)
          hchk.2.2.2.2.2.2.1 (Or.inl hu) hc
      · -- `(9, -12)`: `3 ∣ 9` and `3 ∣ -12`, impossible by Bézout!
        obtain ⟨ca, cb, hbez⟩ := bezout_expSum_of_isPrimitive hpu
        have hy12 : expSum 1 u = -12 := by omega
        rw [hx9, hy12] at hbez
        omega
      · have hc : IsConj u (wR2Pos 3 1) := by
          apply primitive_conj_of_expSum u (wR2Pos 3 1) hpu (isPrimitive_wR2Pos 3 1)
          · rw [hx11, (expSum_wR2Pos 3 1).1]; norm_num
          · rw [(expSum_wR2Pos 3 1).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR2Pos_wordB 3 1)
          hchk.2.2.2.2.2.2.2.2.2.1 (Or.inl hu) hc
      · have hc : IsConj u wAb13_16 := by
          apply primitive_conj_of_expSum u wAb13_16 hpu isPrimitive_wAb13_16
          · rw [hx13, expSum_wAb13_16.1]
          · rw [expSum_wAb13_16.2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR1Pos_wordB 4 2)
          hchk.2.2.2.2.2.2.2.2.2.2.1 (Or.inl hu) hc
  intro hpw
  rcases type_t_values 3 hS0 ht1 (Or.inl hw) with hm1 | hp1 | hm3 | hp3
  · exact neg_sum_case w hw hpw (Or.inl hm1)
  · exact neg_sum_case w⁻¹ hw.inv (isPrimitive_inv hpw)
      (Or.inl (by rw [expSum_inv, expSum_inv]; omega))
  · exact neg_sum_case w hw hpw (Or.inr hm3)
  · exact neg_sum_case w⁻¹ hw.inv (isPrimitive_inv hpw)
      (Or.inr (by rw [expSum_inv, expSum_inv]; omega))

/-- **Unconditional Restriction of `W_{53}` (`k₀ = 1` `Type23 S₀`) on `AK(3)` (`ac-00399`):**
Every primitive `Type23 S₀ w` word (`2 R + 3 S₀`, `5 R + 3 T_3`) over `tCount E_S0 = 1, rCount E_S0 = 1`
is conjugate in `Word 2` to `gy^±1` (`(0, ±1)`), `(wSlope1 4)^±1` (`(±4, ∓5)`), or
`wAb4_7^±1` (`(±4, ∓7)`). -/
theorem ak3_w53_k0_one_type23_restricted
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 3 E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hr1 : rCount E_S0 = 1)
    {w : Word 2} (hw : Type23 S₀ w) (hpw : IsPrimitive w) :
    IsConj w gy ∨ IsConj w gy⁻¹ ∨
    IsConj w (wSlope1 4) ∨ IsConj w (wSlope1 4)⁻¹ ∨
    IsConj w wAb4_7 ∨ IsConj w wAb4_7⁻¹ := by
  have neg_sum_case : ∀ u : Word 2, Type23 S₀ u → IsPrimitive u →
      (expSum 0 u + expSum 1 u = -1 ∨ expSum 0 u + expSum 1 u = -3) →
      IsConj u gy⁻¹ ∨ IsConj u (wSlope1 4) ∨ IsConj u wAb4_7 := by
    intro u hu hpu hsum
    obtain ⟨Ec, hEc_ev, _, hEc_r⟩ := ((splitRS_23_iff_type23 S₀ u).mpr hu).exists_colored 3 hS0 ht1
    have hrc5 : rCount Ec = 5 := by rw [hEc_r, hr1]
    have hexp_Ec := expSum_evalColored 3 Ec
    rw [hEc_ev] at hexp_Ec
    have hr_abs5 : |expSum 0 u + 3 * (expSum 0 u + expSum 1 u)| ≤ 5 := by
      have heq : expSum 0 u + 3 * (expSum 0 u + expSum 1 u) = rSignedSum Ec := by
        rw [hexp_Ec.1, hexp_Ec.2]; ring
      have ha := abs_rSignedSum_le_rCount Ec
      rw [heq]; omega
    have hchk := ak3_okNeck3_checks
    rcases hsum with hm1 | hm3
    · -- `t = 1`: `|r| ≤ 3` by `type23_abelian_bound`!
      have hr3 := abs_le.mp ((type23_abelian_bound 3 hS0 ht1 hu).1 (by rw [hm1]; norm_num))
      rw [hr1, hm1] at hr3
      have hx_cases :
          expSum 0 u = 0 ∨ expSum 0 u = 1 ∨ expSum 0 u = 2 ∨ expSum 0 u = 3 ∨
          expSum 0 u = 4 ∨ expSum 0 u = 5 ∨ expSum 0 u = 6 := by omega
      rcases hx_cases with hx0 | hx1 | hx2 | hx3 | hx4 | hx5 | hx6
      · left
        have hgyInv : IsPrimitive gy⁻¹ := isPrimitive_inv ⟨autSwapXY, by simp [autSwapXY_gx]⟩
        apply primitive_conj_of_expSum u gy⁻¹ hpu hgyInv
        · rw [hx0]; simp [gy, expSum_inv, expSum_of]
        · simp [gy, expSum_inv, expSum_of]; omega
      · exfalso
        have hc : IsConj u (wSlope1 1) := by
          apply primitive_conj_of_expSum u (wSlope1 1) hpu (isPrimitive_wSlope1 1)
          · rw [hx1, (expSum_wSlope1 1).1]; rfl
          · rw [(expSum_wSlope1 1).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 1)
          hchk.1 (Or.inr hu) hc
      · exfalso
        have hc : IsConj u (wSlope1 2) := by
          apply primitive_conj_of_expSum u (wSlope1 2) hpu (isPrimitive_wSlope1 2)
          · rw [hx2, (expSum_wSlope1 2).1]; rfl
          · rw [(expSum_wSlope1 2).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 2)
          hchk.2.1 (Or.inr hu) hc
      · exfalso
        have hc : IsConj u (wSlope1 3) := by
          apply primitive_conj_of_expSum u (wSlope1 3) hpu (isPrimitive_wSlope1 3)
          · rw [hx3, (expSum_wSlope1 3).1]; rfl
          · rw [(expSum_wSlope1 3).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 3)
          hchk.2.2.1 (Or.inr hu) hc
      · right; left
        apply primitive_conj_of_expSum u (wSlope1 4) hpu (isPrimitive_wSlope1 4)
        · rw [hx4, (expSum_wSlope1 4).1]; rfl
        · rw [(expSum_wSlope1 4).2]; omega
      · exfalso
        have hc : IsConj u (wSlope1 5) := by
          apply primitive_conj_of_expSum u (wSlope1 5) hpu (isPrimitive_wSlope1 5)
          · rw [hx5, (expSum_wSlope1 5).1]; rfl
          · rw [(expSum_wSlope1 5).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 5)
          hchk.2.2.2.1 (Or.inr hu) hc
      · exfalso
        have hc : IsConj u (wSlope1 6) := by
          apply primitive_conj_of_expSum u (wSlope1 6) hpu (isPrimitive_wSlope1 6)
          · rw [hx6, (expSum_wSlope1 6).1]; rfl
          · rw [(expSum_wSlope1 6).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 6)
          hchk.2.2.2.2.1 (Or.inr hu) hc
    · -- `t = 3`: `|r| ≤ 5`, so `expSum 0 u ∈ {4..14}`!
      have hb5 := abs_le.mp hr_abs5
      rw [hm3] at hb5
      obtain ⟨ca, cb, hbez⟩ := bezout_expSum_of_isPrimitive hpu
      have hx_cases :
          expSum 0 u = 4 ∨ expSum 0 u = 5 ∨ expSum 0 u = 6 ∨ expSum 0 u = 7 ∨
          expSum 0 u = 8 ∨ expSum 0 u = 9 ∨ expSum 0 u = 10 ∨ expSum 0 u = 11 ∨
          expSum 0 u = 12 ∨ expSum 0 u = 13 ∨ expSum 0 u = 14 := by omega
      rcases hx_cases with hx4 | hx5 | hx6 | hx7 | hx8 | hx9 | hx10 | hx11 | hx12 | hx13 | hx14
      · right; right
        apply primitive_conj_of_expSum u wAb4_7 hpu isPrimitive_wAb4_7
        · rw [hx4, expSum_wAb4_7.1]
        · rw [expSum_wAb4_7.2]; omega
      · exfalso
        have hc : IsConj u wAb5_8 := by
          apply primitive_conj_of_expSum u wAb5_8 hpu isPrimitive_wAb5_8
          · rw [hx5, expSum_wAb5_8.1]
          · rw [expSum_wAb5_8.2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) rhoC2C3_wAb5_8_wordB
          hchk.2.2.2.2.2.1 (Or.inr hu) hc
      · exfalso
        have hy : expSum 1 u = -9 := by omega
        rw [hx6, hy] at hbez; omega
      · exfalso
        have hc : IsConj u (wR2NegSucc 3 0) := by
          apply primitive_conj_of_expSum u (wR2NegSucc 3 0) hpu (isPrimitive_wR2NegSucc (by decide) 0)
          · rw [hx7, (expSum_wR2NegSucc (n := 3) (by decide) 0).1]; norm_num
          · rw [(expSum_wR2NegSucc (n := 3) (by decide) 0).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR2NegSucc_wordB 3 0)
          hchk.2.2.2.2.2.2.1 (Or.inr hu) hc
      · exfalso
        have hc : IsConj u wAb8_11 := by
          apply primitive_conj_of_expSum u wAb8_11 hpu isPrimitive_wAb8_11
          · rw [hx8, expSum_wAb8_11.1]
          · rw [expSum_wAb8_11.2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) rhoC2C3_wAb8_11_wordB
          hchk.2.2.2.2.2.2.2.1 (Or.inr hu) hc
      · exfalso
        have hy : expSum 1 u = -12 := by omega
        rw [hx9, hy] at hbez; omega
      · exfalso
        have hc : IsConj u (wR2NegSucc 4 0) := by
          apply primitive_conj_of_expSum u (wR2NegSucc 4 0) hpu (isPrimitive_wR2NegSucc (by decide) 0)
          · rw [hx10, (expSum_wR2NegSucc (n := 4) (by decide) 0).1]; norm_num
          · rw [(expSum_wR2NegSucc (n := 4) (by decide) 0).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR2NegSucc_wordB 4 0)
          hchk.2.2.2.2.2.2.2.2.1 (Or.inr hu) hc
      · exfalso
        have hc : IsConj u (wR2Pos 3 1) := by
          apply primitive_conj_of_expSum u (wR2Pos 3 1) hpu (isPrimitive_wR2Pos 3 1)
          · rw [hx11, (expSum_wR2Pos 3 1).1]; norm_num
          · rw [(expSum_wR2Pos 3 1).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR2Pos_wordB 3 1)
          hchk.2.2.2.2.2.2.2.2.2.1 (Or.inr hu) hc
      · exfalso
        have hy : expSum 1 u = -15 := by omega
        rw [hx12, hy] at hbez; omega
      · exfalso
        have hc : IsConj u wAb13_16 := by
          apply primitive_conj_of_expSum u wAb13_16 hpu isPrimitive_wAb13_16
          · rw [hx13, expSum_wAb13_16.1]
          · rw [expSum_wAb13_16.2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR1Pos_wordB 4 2)
          hchk.2.2.2.2.2.2.2.2.2.2.1 (Or.inr hu) hc
      · exfalso
        have hc : IsConj u (wR2Pos 4 1) := by
          apply primitive_conj_of_expSum u (wR2Pos 4 1) hpu (isPrimitive_wR2Pos 4 1)
          · rw [hx14, (expSum_wR2Pos 4 1).1]; norm_num
          · rw [(expSum_wR2Pos 4 1).2]; omega
        exact not_type_ak3_of_okNeck3_false hS0 ht1 (by decide) (rhoC2C3_wR2Pos_wordB 4 1)
          hchk.2.2.2.2.2.2.2.2.2.2.2 (Or.inr hu) hc
  rcases type_t_values 3 hS0 ht1 (Or.inr hw) with hm1 | hp1 | hm3 | hp3
  · rcases neg_sum_case w hw hpw (Or.inl hm1) with hc | hc | hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
  · rcases neg_sum_case w⁻¹ hw.inv (isPrimitive_inv hpw)
        (Or.inl (by rw [expSum_inv, expSum_inv]; omega)) with hc | hc | hc
    · have h1 := isConj_inv_iff hc; rw [inv_inv] at h1; exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl (isConj_inv_iff hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (isConj_inv_iff hc)))))
  · rcases neg_sum_case w hw hpw (Or.inr hm3) with hc | hc | hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (Or.inl hc))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
  · rcases neg_sum_case w⁻¹ hw.inv (isPrimitive_inv hpw)
        (Or.inr (by rw [expSum_inv, expSum_inv]; omega)) with hc | hc | hc
    · have h1 := isConj_inv_iff hc; rw [inv_inv] at h1; exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inr (Or.inl (isConj_inv_iff hc))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (isConj_inv_iff hc)))))

/-- **Collapsed `m = 4` First-Primitive Frontier & Exact `8`-Factor Law on `AK(3)` (`ac-00399`):**
Along **every** official `ACPath` from `ac00399Start` reaching a primitive row:
1. Both `7`-factor templates `W_{34}` and `W_{43}` are **unconditionally eliminated**.
2. Whenever the prefix to the first primitive row uses `4` multiplications (`countMuls pref = 4`),
   the first primitive relator `w := runWordSteps pref ac00399Start j` has **canonical factor count `8`**
   (`(3 R, 5 T)` in `W_{35}` or `(5 R, 3 T)` in `W_{53}`), and:
   - In **`W_{35}`** (`Type35 (TnWord 3) w`): `w` is conjugate to `gy^±1` or `(wSlope1 4)^±1`.
   - In **`W_{53}`** (`Type23 S₀ w`, `S₀ ∈ SplitRS (TnWord 3) 1 1`): `w` is conjugate to `gy^±1`,
     `(wSlope1 4)^±1`, or `wAb4_7^±1`. -/
theorem ac00399_four_mult_collapsed_frontier
    {r_end : Relators 2} (p : ACPath ac00399Start r_end) (hend : HasPrimitiveRow r_end) :
    ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
      p.toColoredSteps = pref ++ suff ∧
      evalColored 3 (runExprSteps pref E₀ j) = runWordSteps pref ac00399Start j ∧
      IsPrimitive (runWordSteps pref ac00399Start j) ∧
      4 ≤ countMuls pref ∧
      (countMuls pref = 4 →
        ∃ E_canon : ColoredExpr,
          evalColored 3 E_canon = runWordSteps pref ac00399Start j ∧
          rCount E_canon + tCount E_canon = 8 ∧
          ((rCount E_canon = 3 ∧ tCount E_canon = 5 ∧
              Type35 (TnWord 3) (runWordSteps pref ac00399Start j) ∧
              (IsConj (runWordSteps pref ac00399Start j) gy ∨
               IsConj (runWordSteps pref ac00399Start j) gy⁻¹ ∨
               IsConj (runWordSteps pref ac00399Start j) (wSlope1 4) ∨
               IsConj (runWordSteps pref ac00399Start j) (wSlope1 4)⁻¹)) ∨
           (rCount E_canon = 5 ∧ tCount E_canon = 3 ∧
              (∃ S₀ : Word 2, SplitRS (TnWord 3) 1 1 S₀ ∧
                Type23 S₀ (runWordSteps pref ac00399Start j)) ∧
              (IsConj (runWordSteps pref ac00399Start j) gy ∨
               IsConj (runWordSteps pref ac00399Start j) gy⁻¹ ∨
               IsConj (runWordSteps pref ac00399Start j) (wSlope1 4) ∨
               IsConj (runWordSteps pref ac00399Start j) (wSlope1 4)⁻¹ ∨
               IsConj (runWordSteps pref ac00399Start j) wAb4_7 ∨
               IsConj (runWordSteps pref ac00399Start j) wAb4_7⁻¹)))) := by
  obtain ⟨E₀, pref, suff, j, hsp, hev, hj, _, _, _, hm4, hcls⟩ :=
    ac00399_first_primitive_factors_ge_seven p hend
  refine ⟨E₀, pref, suff, j, hsp, hev, hj, hm4, ?_⟩
  intro h4
  rcases hcls h4 with h34 | h35 | ⟨S₀, E_S0, hS0_ev, ht1, hr1, hS0_sp, h13 | h23⟩
  · exact absurd hj (ak3_type34_impossible h34)
  · let E_T : ColoredExpr := [⟨true, true, 1⟩]
    have hET_ev : evalColored 3 E_T = TnWord 3 := by
      simp [E_T, evalColored, evalFactor, baseRelator]
    obtain ⟨Ec, hEc_ev, hEc_t, hEc_r⟩ := h35.exists_colored 3 hET_ev rfl
    have hET_r : rCount E_T = 0 := rfl
    have hrc3 : rCount Ec = 3 := by rw [hET_r] at hEc_r; omega
    refine ⟨Ec, hEc_ev, by omega, Or.inl ⟨hrc3, hEc_t, h35, ak3_type35_restricted h35 hj⟩⟩
  · exact absurd hj (ak3_w43_k0_one_type13_impossible hS0_ev ht1 hr1 h13)
  · obtain ⟨Ec, hEc_ev, hEc_t, hEc_r⟩ :=
      ((splitRS_23_iff_type23 S₀ _).mpr h23).exists_colored 3 hS0_ev ht1
    have hrc5 : rCount Ec = 5 := by rw [hEc_r, hr1]
    refine ⟨Ec, hEc_ev, by omega,
      Or.inr ⟨hrc5, hEc_t, ⟨S₀, hS0_sp, h23⟩, ak3_w53_k0_one_type23_restricted hS0_ev ht1 hr1 h23 hj⟩⟩

end AKnThreeRAndW43Obstruction
