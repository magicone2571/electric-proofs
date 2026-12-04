import AKnTwoRObstructionAndFourMul

/-! AKnCoatReductionAllN · Akbulut–Kirby presentations. -/

set_option maxHeartbeats 1600000

namespace AKnCoatReductionAllN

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

-- ============================================================================
-- Section 1: Cyclic Shifts (`cycRotOne`, `cycIterRot`) & `IsRotEqv` Invariants
-- ============================================================================

def cycRotOne {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

theorem cycRotOne_length {α : Type} (w : List α) : (cycRotOne w).length = w.length := by
  cases w with
  | nil => rfl
  | cons x xs => simp [cycRotOne]

def cycIterRot {α : Type} : ℕ → List α → List α
  | 0, w => w
  | k + 1, w => cycIterRot k (cycRotOne w)

theorem cycIterRot_length {α : Type} :
    ∀ (k : ℕ) (w : List α), (cycIterRot k w).length = w.length
  | 0, _ => rfl
  | k + 1, w => (cycIterRot_length k (cycRotOne w)).trans (cycRotOne_length w)

theorem cycIterRot_prefix_len {α : Type} :
    ∀ (p s : List α), cycIterRot p.length (p ++ s) = s ++ p
  | [], s => (List.append_nil s).symm
  | x :: xs, s => by
      have hlen : (x :: xs).length = xs.length + 1 := rfl
      rw [hlen, List.cons_append]
      change cycIterRot xs.length ((xs ++ s) ++ [x]) = s ++ (x :: xs)
      rw [List.append_assoc xs s [x], cycIterRot_prefix_len xs (s ++ [x]), List.append_assoc]
      rfl

theorem count_of_isRotEqv {α : Type} [BEq α] [LawfulBEq α]
    {u v : List α} (h : IsRotEqv u v) (a : α) :
    u.count a = v.count a := by
  induction h with
  | rel _ _ hr =>
      obtain ⟨p, s, rfl, rfl⟩ := hr
      rw [List.count_append, List.count_append, Nat.add_comm]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

-- ============================================================================
-- Section 3: Unconditional Three-`R` `Ψ`-Minimal Coat-Reduction in `ℤ_n * ℤ_{n+1}` (`∀ n ≥ 3`)
-- ============================================================================

private theorem bool_ne_pair {x y u v : Bool} (hxy : x ≠ y) (huv : u ≠ v) (hxu : x = u) :
    y = v := by
  cases x <;> cases y <;> cases u <;> cases v <;> cases hxu <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl huv

private theorem bool_three_pigeonhole {x y z : Bool} (hxy : x ≠ y) (hyz : y ≠ z) :
    z = x := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl hyz

private theorem invSylZn_fst (n : ℕ) (s : SylZn) : (invSylZn n s).1 = s.1 := rfl

private theorem invSylZn_involutive {n : ℕ} {s : SylZn} (hs : validSyl n s = true) :
    invSylZn n (invSylZn n s) = s := by
  rcases s with ⟨b, e⟩
  have hv : 1 ≤ e ∧ e < modLim n b := of_decide_eq_true hs
  unfold invSylZn; dsimp only; ext <;> [rfl; omega]

private theorem revInvZn_append (n : ℕ) (A B : List SylZn) :
    revInvZn n (A ++ B) = revInvZn n B ++ revInvZn n A := by
  unfold revInvZn
  rw [List.map_append, List.reverse_append]

private theorem revInvZn_length (n : ℕ) (L : List SylZn) :
    (revInvZn n L).length = L.length := by
  simp [revInvZn]

private theorem isRedZn_all_valid (n : ℕ) :
    ∀ {L : List SylZn}, isRedZn n L = true → L.all (validSyl n) = true
  | [], _ => rfl
  | [s], hs => by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hs
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedZn, Bool.and_eq_true] at h
      simp [h.1.1, isRedZn_all_valid n h.2]

private theorem isRedZn_revInvZn (n : ℕ) :
    ∀ {L : List SylZn}, isRedZn n L = true → isRedZn n (revInvZn n L) = true
  | [], _ => rfl
  | [s], hs => by simpa [revInvZn] using validSyl_invSylZn n hs
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedZn, Bool.and_eq_true] at h
      have ih := isRedZn_revInvZn n h.2
      unfold revInvZn at ih ⊢
      rw [List.map_cons, List.reverse_cons, isRedZn_append_iff]
      have hlast : ((s₂ :: tl).map (invSylZn n)).reverse.getLast? = some (invSylZn n s₂) := by
        rw [List.map_cons, List.reverse_cons, List.getLast?_concat]
      rw [ih, isRedZn_singleton_iff, validSyl_invSylZn n h.1.1, hlast, List.head?_singleton]
      have hne : s₁.1 ≠ s₂.1 := bne_iff_ne.mp h.1.2
      simp [invSylZn_fst, bne_iff_ne, hne.symm]

private theorem revInvZn_involutive {n : ℕ} :
    ∀ {L : List SylZn}, isRedZn n L = true → revInvZn n (revInvZn n L) = L
  | [], _ => rfl
  | s :: tl, h => by
      have hs : validSyl n s = true := isRedZn_head_valid n h
      have htl : isRedZn n tl = true := isRedZn_tail n h
      have hcons : revInvZn n (s :: tl) = revInvZn n tl ++ [invSylZn n s] := by
        simp [revInvZn]
      rw [hcons, revInvZn_append, revInvZn_involutive htl]
      simp [revInvZn, invSylZn_involutive hs]

private theorem actSylList_len_le (n : ℕ) (s : SylZn) (L : List SylZn) :
    (actSylList n s L).length ≤ L.length + 1 := by
  rcases L with _ | ⟨h, t⟩
  · simp [actSylList]
  · simp only [actSylList]
    split_ifs <;> (simp only [List.length_cons]; omega)

private theorem redListZn_len_le (n : ℕ) :
    ∀ (L : List SylZn), (redListZn n L).length ≤ L.length
  | [] => Nat.le_refl 0
  | s :: tl => by
      have ih := redListZn_len_le n tl
      have ha := actSylList_len_le n s (redListZn n tl)
      simp only [redListZn, List.length_cons]
      omega

private theorem evalWordZn_evalSylZn_len_le {n : ℕ} {L : List SylZn}
    (hval : L.all (validSyl n) = true) :
    (evalWordZn (evalSylZn n L)).length ≤ L.length := by
  rw [evalWordZn_evalSylZn_eq_redListZn n hval]
  exact redListZn_len_le n L

private theorem evalWordZn_mul_len_le {n : ℕ} {a b : Equiv.Perm (RedZn n)}
    (ha : a ∈ HZn n) (hb : b ∈ HZn n) :
    (evalWordZn (a * b)).length ≤ (evalWordZn a).length + (evalWordZn b).length := by
  have heq : a * b = evalSylZn n (evalWordZn a ++ evalWordZn b) := by
    rw [evalSylZn_append, evalSylZn_evalWordZn n ha, evalSylZn_evalWordZn n hb]
  have hval : (evalWordZn a ++ evalWordZn b).all (validSyl n) = true := by
    rw [List.all_append, isRedZn_all_valid n (evalWordZn_isRedZn a),
      isRedZn_all_valid n (evalWordZn_isRedZn b)]
    rfl
  rw [heq]
  exact (evalWordZn_evalSylZn_len_le hval).trans (by simp)

private theorem evalWordZn_conj_syl_len_le {n : ℕ} (hn : 1 ≤ n)
    {u : Equiv.Perm (RedZn n)} (hu : u ∈ HZn n) {p : SylZn} (hp : validSyl n p = true) :
    (evalWordZn (sylPermTotal n p * u * (sylPermTotal n p)⁻¹)).length ≤
      (evalWordZn u).length + 2 := by
  have heq : sylPermTotal n p * u * (sylPermTotal n p)⁻¹ =
      evalSylZn n ([p] ++ evalWordZn u ++ [invSylZn n p]) := by
    rw [evalSylZn_append, evalSylZn_append, evalSylZn_evalWordZn n hu, sylPermTotal_inv hn]
    simp [evalSylZn, mul_assoc]
  have hval : ([p] ++ evalWordZn u ++ [invSylZn n p]).all (validSyl n) = true := by
    simp [hp, isRedZn_all_valid n (evalWordZn_isRedZn u), validSyl_invSylZn n hp]
  rw [heq]
  exact (evalWordZn_evalSylZn_len_le hval).trans (by simp)

private theorem cycRedZn_conj_exists {n : ℕ} :
    ∀ (k : ℕ) {L : List SylZn},
      L.length ≤ k → isRedZn n L = true →
      isRedZn n (cycRedZn n L) = true ∧
      cycStepZn n (cycRedZn n L) = none ∧
      ∃ c ∈ HZn n, c * evalSylZn n L * c⁻¹ = evalSylZn n (cycRedZn n L)
  | 0, L, hle, hred => by
      have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨rfl, rfl, 1, (HZn n).one_mem, by simp [cycRedZn, cycRedZnAux, evalSylZn]⟩
  | k + 1, L, hle, hred => by
      cases hst : cycStepZn n L with
      | none =>
          rw [cycRedZn_step_none n hst]
          exact ⟨hred, hst, 1, (HZn n).one_mem, by simp⟩
      | some L' =>
          have hlt := cycStepZn_length_lt n hst
          obtain ⟨last, _, _, hL'_red, hL_conj⟩ := cycStepZn_sound hred hst
          rw [cycRedZn_step_some n hst]
          obtain ⟨hcr_red, hcr_none, c, hc_mem, hc_eq⟩ :=
            cycRedZn_conj_exists k (by omega) hL'_red
          refine ⟨hcr_red, hcr_none, c * sylPermTotal n last,
            (HZn n).mul_mem hc_mem (sylPermTotal_mem_HZn n last), ?_⟩
          rw [hL_conj, ← hc_eq]
          group

private theorem cycRotOne_preserves_cycRedZn {n : ℕ} (_hn : 1 ≤ n) {K : List SylZn}
    (hred : isRedZn n K = true) (hnone : cycStepZn n K = none) :
    isRedZn n (cycRotOne K) = true ∧
    cycStepZn n (cycRotOne K) = none ∧
    ∃ c ∈ HZn n, c * evalSylZn n K * c⁻¹ = evalSylZn n (cycRotOne K) := by
  rcases K with _ | ⟨s₁, rest⟩
  · exact ⟨rfl, rfl, 1, (HZn n).one_mem, by simp [cycRotOne, evalSylZn]⟩
  · rcases rest with _ | ⟨s₂, tl⟩
    · exact ⟨hred, rfl, 1, (HZn n).one_mem, by simp [cycRotOne]⟩
    · have hsp : s₂ :: tl = (s₂ :: tl).dropLast ++ [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] :=
        (List.dropLast_append_getLast (List.cons_ne_nil s₂ tl)).symm
      let mid := (s₂ :: tl).dropLast
      let last := (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)
      have hK_eq : s₁ :: s₂ :: tl = s₁ :: (mid ++ [last]) := by rw [← hsp]
      have hst' : cycStepZn n (s₁ :: (mid ++ [last])) = none := by rwa [← hK_eq]
      rw [cycStepZn_snoc] at hst'
      have hs1_ne_last : s₁.1 ≠ last.1 := by
        intro heq; rw [if_pos heq] at hst'; dsimp only at hst'; split_ifs at hst'
      have hs1_val : validSyl n s₁ = true := isRedZn_head_valid n hred
      have hrest_red : isRedZn n (s₂ :: tl) = true := isRedZn_tail n hred
      have hs1_ne_s2 : s₁.1 ≠ s₂.1 := by
        simp only [isRedZn, Bool.and_eq_true, bne_iff_ne] at hred; exact hred.1.2
      have hrot_eq : cycRotOne (s₁ :: s₂ :: tl) = (s₂ :: tl) ++ [s₁] := rfl
      refine ⟨?_, ?_, (sylPermTotal n s₁)⁻¹, (HZn n).inv_mem (sylPermTotal_mem_HZn n s₁), ?_⟩
      · rw [hrot_eq, isRedZn_append_iff]
        have hget : (s₂ :: tl).getLast? = some last :=
          List.getLast?_eq_some_getLast (List.cons_ne_nil s₂ tl)
        simp [hrest_red, isRedZn_singleton_iff, hs1_val, hget, bne_iff_ne, hs1_ne_last.symm]
      · rw [hrot_eq, List.cons_append, cycStepZn_snoc, if_neg hs1_ne_s2.symm]
      · rw [hrot_eq, evalSylZn_append]
        simp only [evalSylZn, mul_one]
        group

private theorem cycIterRot_preserves_cycRedZn {n : ℕ} (hn : 1 ≤ n) :
    ∀ (r : ℕ) {K : List SylZn},
      isRedZn n K = true → cycStepZn n K = none →
      isRedZn n (cycIterRot r K) = true ∧
      cycStepZn n (cycIterRot r K) = none ∧
      ∃ c ∈ HZn n, c * evalSylZn n K * c⁻¹ = evalSylZn n (cycIterRot r K)
  | 0, K, hred, hnone => ⟨hred, hnone, 1, (HZn n).one_mem, by simp [cycIterRot]⟩
  | r + 1, K, hred, hnone => by
      obtain ⟨hr1, hn1_st, c₁, hc₁_mem, hc₁_eq⟩ := cycRotOne_preserves_cycRedZn hn hred hnone
      obtain ⟨hr2, hn2_st, c₂, hc₂_mem, hc₂_eq⟩ := cycIterRot_preserves_cycRedZn hn r hr1 hn1_st
      refine ⟨hr2, hn2_st, c₂ * c₁, (HZn n).mul_mem hc₂_mem hc₁_mem, ?_⟩
      change (c₂ * c₁) * evalSylZn n K * (c₂ * c₁)⁻¹ = evalSylZn n (cycIterRot r (cycRotOne K))
      rw [← hc₂_eq, ← hc₁_eq]
      group

private theorem rotRZn_bad_windows {n : ℕ} (hn : 3 ≤ n) (idx : Fin 12) :
    ∃ a₀ a₁ a₂ a₃ a₄ a₅ : SylZn,
      rotRZn n idx = [a₀, a₁, a₂, a₃, a₄, a₅] ∧
      hasBadSyl n [a₀, a₁, a₂, a₃] = true ∧
      hasBadSyl n [a₁, a₂, a₃, a₄] = true ∧
      hasBadSyl n [a₂, a₃, a₄, a₅] = true := by
  fin_cases idx <;>
  · dsimp only [rotRZn]
    refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, ?_⟩ <;>
    · simp only [hasBadSyl, badSylPred, List.any_cons, List.any_nil, Bool.or_false,
        Bool.false_eq_true, if_false, if_true, Bool.or_eq_true, decide_eq_true_eq,
        ne_self_iff_false, false_and, and_false, or_false, false_or]
      omega

/-- Element of `HZn n` conjugate to `relAK^±1`. -/
def IsRConjZn (n : ℕ) (F : Equiv.Perm (RedZn n)) : Prop :=
  ∃ (C : List SylZn) (idx : Fin 12),
    isRedZn n C = true ∧
    F = evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹

theorem IsRConjZn.mem_HZn {n : ℕ} {F : Equiv.Perm (RedZn n)} (h : IsRConjZn n F) :
    F ∈ HZn n := by
  obtain ⟨C, idx, _, rfl⟩ := h
  exact (HZn n).mul_mem ((HZn n).mul_mem (evalSylZn_mem_HZn n C) (evalSylZn_mem_HZn n _))
    ((HZn n).inv_mem (evalSylZn_mem_HZn n C))

theorem IsRConjZn.conj {n : ℕ} {g F : Equiv.Perm (RedZn n)}
    (hg : g ∈ HZn n) (hF : IsRConjZn n F) :
    IsRConjZn n (g * F * g⁻¹) := by
  obtain ⟨C, idx, hC_red, rfl⟩ := hF
  let G := evalWordZn g
  have hG_red : isRedZn n G = true := evalWordZn_isRedZn g
  have hG_eval : evalSylZn n G = g := evalSylZn_evalWordZn n hg
  let C' := redListZn n (G ++ C)
  have hval : (G ++ C).all (validSyl n) = true := by
    rw [List.all_append, isRedZn_all_valid n hG_red, isRedZn_all_valid n hC_red]; rfl
  have hC'_red : isRedZn n C' = true := isRedZn_redListZn n hval
  have hC'_eval : evalSylZn n C' = g * evalSylZn n C := by
    have h1 := evalWordZn_evalSylZn_eq_redListZn n hval
    have hmem : evalSylZn n (G ++ C) ∈ HZn n := evalSylZn_mem_HZn n (G ++ C)
    calc evalSylZn n C'
        = evalSylZn n (evalWordZn (evalSylZn n (G ++ C))) := by dsimp [C']; rw [h1]
      _ = evalSylZn n (G ++ C) := evalSylZn_evalWordZn n hmem
      _ = g * evalSylZn n C := by rw [evalSylZn_append, hG_eval]
  refine ⟨C', idx, hC'_red, ?_⟩
  rw [hC'_eval]; group

theorem rConj_isRConjZn {n : ℕ} (hn : 3 ≤ n) (pos : Bool) (c : Word 2) :
    IsRConjZn n (rhoZn n (by omega) (rConj pos c)) := by
  have hn2 : 2 ≤ n := by omega
  have hrel := rhoZn_relAK_rot0 hn
  let idx : Fin 12 := if pos then 0 else 6
  have hbase : IsRConjZn n (rhoZn n hn2 (zpowBool relAK pos)) := by
    refine ⟨[], idx, rfl, ?_⟩
    simp only [evalSylZn, one_mul, inv_one, mul_one]
    cases pos
    · simpa [zpowBool, idx] using hrel.2
    · simpa [zpowBool, idx] using hrel.1
  have hr : rhoZn n hn2 (rConj pos c) =
      rhoZn n hn2 c * rhoZn n hn2 (zpowBool relAK pos) * (rhoZn n hn2 c)⁻¹ := by
    simp [rConj, map_mul, map_inv]
  rw [hr]
  exact hbase.conj (rhoZn_mem_HZn hn2 c)

/-- Inner-minimality predicate: the innermost coat syllable `s` does not cancel `a₀` or `a₅`. -/
def InnerMinZn (n : ℕ) (C : List SylZn) (idx : Fin 12) : Prop :=
  ∀ (C_out : List SylZn) (s : SylZn), C = C_out ++ [s] →
    (s.1 = ((rotRZn n idx).headD (false, 0)).1 →
      (s.2 + ((rotRZn n idx).headD (false, 0)).2) % modLim n s.1 ≠ 0) ∧
    (s.1 = ((rotRZn n idx).getLastD (false, 0)).1 →
      (((rotRZn n idx).getLastD (false, 0)).2 + (invSylZn n s).2) % modLim n s.1 ≠ 0)

private theorem exists_innerMinZn_aux {n : ℕ} (hn : 3 ≤ n) :
    ∀ (k : ℕ) (C : List SylZn) (idx : Fin 12),
      C.length ≤ k → isRedZn n C = true →
      ∃ (C' : List SylZn) (idx' : Fin 12),
        C'.length ≤ C.length ∧
        isRedZn n C' = true ∧ InnerMinZn n C' idx' ∧
        evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹ =
          evalSylZn n C' * evalSylZn n (rotRZn n idx') * (evalSylZn n C')⁻¹
  | 0, C, idx, hle, hC => by
      have hnil : C = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨[], idx, Nat.le_refl 0, rfl, fun _ _ h => by simp at h, rfl⟩
  | k + 1, C, idx, hle, hC => by
      rcases List.eq_nil_or_concat C with rfl | ⟨C_out, s, hcat⟩
      · exact ⟨[], idx, Nat.le_refl 0, rfl, fun _ _ h => by simp at h, rfl⟩
      · rw [List.concat_eq_append] at hcat
        subst hcat
        have hCout_red : isRedZn n C_out = true := by
          rw [isRedZn_append_iff] at hC; simp only [Bool.and_eq_true] at hC; exact hC.1.1
        have hs_val : validSyl n s = true := by
          rw [isRedZn_append_iff] at hC; simp only [Bool.and_eq_true] at hC; exact hC.1.2
        have hCout_le : C_out.length ≤ k := by simp at hle; omega
        obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, hshape, _, hall_v, ha05, _, _, _, _, _, hnext, hprev⟩ :=
          rotRZn_props hn idx
        have ha0_v : validSyl n a₀ = true := by
          rw [hshape] at hall_v; simp only [List.all_cons, Bool.and_eq_true] at hall_v
          exact hall_v.1
        have ha5_v : validSyl n a₅ = true := by
          rw [hshape] at hall_v; simp only [List.all_cons, List.all_nil, Bool.and_true,
            Bool.and_eq_true] at hall_v
          exact hall_v.2.2.2.2.2
        by_cases h1 : s.1 = a₀.1 ∧ (s.2 + a₀.2) % modLim n s.1 = 0
        · -- `s` cancels `a₀` (`s = a₀⁻¹`), rotating `idx ↦ nextRotIdx idx`!
          have hs_eq_inv : sylPermTotal n s = (sylPermTotal n a₀)⁻¹ := by
            rcases s with ⟨bs, es⟩
            rcases a₀ with ⟨b0, e0⟩
            dsimp only at h1; rcases h1 with ⟨rfl, hsum0⟩
            have hmul := sylPermTotal_mul_same_bool n bs hs_val ha0_v
            rw [if_pos hsum0] at hmul
            exact eq_inv_of_mul_eq_one_left hmul
          have hstep_eq :
              evalSylZn n (C_out ++ [s]) * evalSylZn n (rotRZn n idx) *
                (evalSylZn n (C_out ++ [s]))⁻¹ =
              evalSylZn n C_out * evalSylZn n (rotRZn n (nextRotIdx idx)) *
                (evalSylZn n C_out)⁻¹ := by
            rw [evalSylZn_append]
            simp only [evalSylZn, mul_one, hs_eq_inv]
            calc evalSylZn n C_out * (sylPermTotal n a₀)⁻¹ * evalSylZn n (rotRZn n idx) *
                  (evalSylZn n C_out * (sylPermTotal n a₀)⁻¹)⁻¹
                = evalSylZn n C_out *
                    ((sylPermTotal n a₀)⁻¹ * evalSylZn n (rotRZn n idx) * sylPermTotal n a₀) *
                    (evalSylZn n C_out)⁻¹ := by group
              _ = _ := by rw [hnext]
          rw [hstep_eq]
          obtain ⟨C', idx', hlen', hred', hmin', heq'⟩ :=
            exists_innerMinZn_aux hn k C_out (nextRotIdx idx) hCout_le hCout_red
          exact ⟨C', idx', hlen'.trans (by simp), hred', hmin', heq'⟩
        · by_cases h2 : s.1 = a₅.1 ∧ (a₅.2 + (invSylZn n s).2) % modLim n s.1 = 0
          · -- `s⁻¹` cancels `a₅` (`s = a₅`), rotating `idx ↦ prevRotIdx idx`!
            have hs_eq : sylPermTotal n s = sylPermTotal n a₅ := by
              rcases s with ⟨bs, es⟩
              rcases a₅ with ⟨b5, e5⟩
              dsimp only at h2; rcases h2 with ⟨rfl, hsum0⟩
              have hsinv_v : validSyl n (invSylZn n (bs, es)) = true := validSyl_invSylZn n hs_val
              have hmul := sylPermTotal_mul_same_bool n bs ha5_v hsinv_v
              dsimp only [invSylZn] at hsum0 hmul
              rw [if_pos hsum0] at hmul
              have hinv_eq : sylPermTotal n (invSylZn n (bs, es)) = (sylPermTotal n (bs, es))⁻¹ :=
                (sylPermTotal_inv (by omega) (bs, es)).symm
              dsimp only [invSylZn] at hinv_eq
              rw [hinv_eq] at hmul
              exact (eq_of_mul_inv_eq_one hmul).symm
            have hstep_eq :
                evalSylZn n (C_out ++ [s]) * evalSylZn n (rotRZn n idx) *
                  (evalSylZn n (C_out ++ [s]))⁻¹ =
                evalSylZn n C_out * evalSylZn n (rotRZn n (prevRotIdx idx)) *
                  (evalSylZn n C_out)⁻¹ := by
              rw [evalSylZn_append]
              simp only [evalSylZn, mul_one, hs_eq]
              calc evalSylZn n C_out * sylPermTotal n a₅ * evalSylZn n (rotRZn n idx) *
                    (evalSylZn n C_out * sylPermTotal n a₅)⁻¹
                  = evalSylZn n C_out *
                      (sylPermTotal n a₅ * evalSylZn n (rotRZn n idx) * (sylPermTotal n a₅)⁻¹) *
                      (evalSylZn n C_out)⁻¹ := by group
                _ = _ := by rw [hprev]
            rw [hstep_eq]
            obtain ⟨C', idx', hlen', hred', hmin', heq'⟩ :=
              exists_innerMinZn_aux hn k C_out (prevRotIdx idx) hCout_le hCout_red
            exact ⟨C', idx', hlen'.trans (by simp), hred', hmin', heq'⟩
          · refine ⟨C_out ++ [s], idx, Nat.le_refl _, hC, ?_, rfl⟩
            intro D t hDt
            have hinj := List.append_inj_right' hDt rfl
            have ht : s = t := by simpa using hinj
            subst ht
            rw [hshape]
            simp only [List.headD_cons, List.getLastD_cons]
            exact ⟨fun hb h0 => h1 ⟨hb, h0⟩, fun hb h0 => h2 ⟨hb, h0⟩⟩

private theorem exists_innerMinZn {n : ℕ} (hn : 3 ≤ n) {F : Equiv.Perm (RedZn n)}
    (hF : IsRConjZn n F) :
    ∃ (C : List SylZn) (idx : Fin 12),
      isRedZn n C = true ∧ InnerMinZn n C idx ∧
      F = evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹ := by
  obtain ⟨C, idx, hC, rfl⟩ := hF
  obtain ⟨C', idx', _, hred', hmin', heq'⟩ :=
    exists_innerMinZn_aux hn C.length C idx (Nat.le_refl _) hC
  exact ⟨C', idx', hred', hmin', heq'⟩

private theorem getLastD_concat {α : Type} (d z : α) :
    ∀ (A : List α), (A ++ [z]).getLastD d = z
  | [] => rfl
  | a :: as => by
      have ih := getLastD_concat d z as
      rcases h : as ++ [z] with _ | ⟨b, bs⟩
      · simp at h
      · rw [List.cons_append, h]
        rw [h] at ih
        exact ih

private theorem innerMinZn_normal_form {n : ℕ} (hn : 3 ≤ n) {C : List SylZn} {idx : Fin 12}
    (hC : isRedZn n C = true) (hmin : InnerMinZn n C idx) :
    let F := evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹
    (C = [] → evalWordZn F = rotRZn n idx ∧ (evalWordZn F).length = 6) ∧
    (C ≠ [] →
      (evalWordZn F).length = 2 * C.length + 5 ∧
      ((evalWordZn F).headD (false, 0)).1 = (C.headD (false, 0)).1 ∧
      ((evalWordZn F).getLastD (false, 0)).1 = (C.headD (false, 0)).1 ∧
      (∃ (Cout Inner7 : List SylZn) (s : SylZn),
        C = Cout ++ [s] ∧ isRedZn n Cout = true ∧ isRedZn n Inner7 = true ∧
        Inner7.length = 7 ∧
        (Inner7.headD (false, 0)).1 = s.1 ∧ (Inner7.getLastD (false, 0)).1 = s.1 ∧
        evalWordZn F = Cout ++ Inner7 ++ revInvZn n Cout) ∧
      ∃ (P S : List SylZn) (w₁ w₂ w₃ w₄ w₅ : SylZn),
        evalWordZn F = P ++ [w₁, w₂, w₃, w₄, w₅] ++ S ∧
        P.length = C.length ∧ S.length = C.length ∧
        hasBadSyl n [w₁, w₂, w₃, w₄] = true ∧
        hasBadSyl n [w₂, w₃, w₄, w₅] = true ∧
        (∀ p₀ T, C = p₀ :: T → T ≠ [] →
          InnerMinZn n T idx ∧
          ∃ P_mid S_mid, P = p₀ :: P_mid ∧ S = S_mid ++ [invSylZn n p₀])) := by
  intro F
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, hshape, hrot_red, hall_v, ha05, ha01, ha45, _, _, _, _, _⟩ :=
    rotRZn_props hn idx
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, hshape_b, hbw0, hbw1, hbw2⟩ := rotRZn_bad_windows hn idx
  have hbeq : [a₀, a₁, a₂, a₃, a₄, a₅] = [b₀, b₁, b₂, b₃, b₄, b₅] := hshape.symm.trans hshape_b
  simp only [List.cons.injEq, and_true] at hbeq
  rcases hbeq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · intro hnil
    subst hnil
    have hF_eq : F = evalSylZn n (rotRZn n idx) := by simp [F, evalSylZn]
    rw [hF_eq, evalWordZn_evalSylZn n hrot_red]
    exact ⟨rfl, by rw [hshape]; rfl⟩
  · intro hne
    obtain ⟨s, C_out, hcat⟩ := List.exists_cons_of_ne_nil (List.reverse_ne_nil_iff.mpr hne)
    have hC_eq : C = C_out.reverse ++ [s] := by
      have h1 := congrArg List.reverse hcat
      simpa using h1
    clear hcat
    let Cout := C_out.reverse
    change C = Cout ++ [s] at hC_eq
    have hCout_len : Cout.length + 1 = C.length := by rw [hC_eq, List.length_append]; rfl
    have hC' := hC
    rw [hC_eq, isRedZn_append_iff] at hC'
    simp only [Bool.and_eq_true, isRedZn_singleton_iff, List.head?_singleton] at hC'
    have hCout_red : isRedZn n Cout = true := hC'.1.1
    have hs_val : validSyl n s = true := hC'.1.2
    have hCout_sep : ∀ x, Cout.getLast? = some x → x.1 ≠ s.1 := by
      intro x hx; rw [hx] at hC'; exact bne_iff_ne.mp hC'.2
    have hrev_sep : ∀ y, (revInvZn n Cout).head? = some y → s.1 ≠ y.1 := by
      rcases hCo : Cout with _ | ⟨z₀, ztl⟩
      · intro y hy; simp [revInvZn] at hy
      · have hne_co : z₀ :: ztl ≠ [] := List.cons_ne_nil _ _
        obtain ⟨zi, zl, _, hzeq⟩ := splitSnoc_spec (z₀ :: ztl) hne_co
        have hgl : Cout.getLast? = some zl := by rw [hCo, hzeq, List.getLast?_concat]
        have hzl_ne := hCout_sep zl hgl
        have hrev_hd : (revInvZn n (z₀ :: ztl)).head? = some (invSylZn n zl) := by
          rw [hzeq, revInvZn_append]; rfl
        intro y hy; rw [hrev_hd, Option.some.injEq] at hy; subst hy
        exact hzl_ne.symm
    have hmin_s := hmin Cout s hC_eq
    rw [hshape] at hmin_s
    simp only [List.headD_cons, List.getLastD_cons, List.getLastD_nil] at hmin_s
    have hall' := hall_v
    rw [hshape] at hall'
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hall'
    rcases hall' with ⟨ha0_v, ha1_v, ha2_v, ha3_v, ha4_v, ha5_v⟩
    have hT_min : ∀ p₀ T, C = p₀ :: T → T ≠ [] →
        InnerMinZn n T idx ∧ ∃ Cm, Cout = p₀ :: Cm := by
      intro p₀ T hpT hT_ne
      have hcat2 : p₀ :: T = Cout ++ [s] := hpT.symm.trans hC_eq
      rcases hCo2 : Cout with _ | ⟨q₀, Cm⟩
      · simp [hCo2] at hcat2
        rcases hcat2 with ⟨_, rfl⟩; exact absurd rfl hT_ne
      · rw [hCo2, List.cons_append, List.cons.injEq] at hcat2
        rcases hcat2 with ⟨rfl, hT_eq⟩
        refine ⟨?_, Cm, rfl⟩
        intro D t hDt
        exact hmin (p₀ :: D) t (by rw [hpT, hDt]; rfl)
    by_cases hs0 : s.1 = a₀.1
    · -- Left-merge (`s.1 = a₀.1`, `s.1 ≠ a₅.1`)
      have hs5_ne : a₅.1 ≠ s.1 := fun h => ha05 (hs0.symm.trans h.symm)
      have hm_ne0 : (s.2 + a₀.2) % modLim n s.1 ≠ 0 := hmin_s.1 hs0
      let m := (s.2 + a₀.2) % modLim n s.1
      have hm_val : validSyl n (s.1, m) = true := by
        have hvs : 1 ≤ s.2 ∧ s.2 < modLim n s.1 := of_decide_eq_true hs_val
        have hlt : m < modLim n s.1 := Nat.mod_lt _ (by omega)
        simp only [validSyl, decide_eq_true_eq]; omega
      have hsinv_val : validSyl n (invSylZn n s) = true := validSyl_invSylZn n hs_val
      have hcore_red : isRedZn n [(s.1, m), a₁, a₂, a₃, a₄, a₅, invSylZn n s] = true := by
        have hrot_sub : isRedZn n [a₁, a₂, a₃, a₄, a₅] = true := by
          rw [hshape] at hrot_red; exact isRedZn_tail n hrot_red
        have h1 : isRedZn n ([a₁, a₂, a₃, a₄, a₅] ++ [invSylZn n s]) = true := by
          rw [isRedZn_append_iff]
          simp [hrot_sub, isRedZn_singleton_iff, hsinv_val, invSylZn_fst, bne_iff_ne, hs5_ne]
        change isRedZn n ([(s.1, m)] ++ ([a₁, a₂, a₃, a₄, a₅] ++ [invSylZn n s])) = true
        have hs_ne_a1 : s.1 ≠ a₁.1 := by rw [hs0]; exact ha01
        rw [isRedZn_append_iff, isRedZn_singleton_iff, hm_val, h1]
        exact bne_iff_ne.mpr hs_ne_a1
      let L_full := Cout ++ [(s.1, m), a₁, a₂, a₃, a₄, a₅, invSylZn n s] ++ revInvZn n Cout
      have hL_red : isRedZn n L_full = true := by
        dsimp [L_full]
        rw [isRedZn_append_iff, isRedZn_append_iff]
        have hgl2 : (Cout ++ [(s.1, m), a₁, a₂, a₃, a₄, a₅, invSylZn n s]).getLast? =
            some (invSylZn n s) := by
          rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        rw [hCout_red, hcore_red, isRedZn_revInvZn n hCout_red, hgl2]
        rcases hgl : Cout.getLast? with _ | ⟨x⟩ <;>
          rcases hhd : (revInvZn n Cout).head? with _ | ⟨y⟩
        · rfl
        · dsimp only [invSylZn_fst]; rw [bne_iff_ne.mpr (hrev_sep y hhd)]; rfl
        · dsimp only [List.head?_cons]; rw [bne_iff_ne.mpr (hCout_sep x hgl)]; rfl
        · dsimp only [List.head?_cons, invSylZn_fst]
          rw [bne_iff_ne.mpr (hCout_sep x hgl), bne_iff_ne.mpr (hrev_sep y hhd)]; rfl
      have hF_eval : F = evalSylZn n L_full := by
        dsimp [F, L_full]
        rw [hC_eq, evalSylZn_append, evalSylZn_append, evalSylZn_append, hshape]
        rcases s with ⟨bs, es⟩
        rcases a₀ with ⟨b0, e0⟩
        dsimp only at hs0; subst hs0
        have hmul := sylPermTotal_mul_same_bool n bs hs_val ha0_v
        dsimp only at hm_ne0 hmul
        rw [if_neg hm_ne0] at hmul
        simp only [evalSylZn, mul_one]
        calc evalSylZn n Cout * sylPermTotal n (bs, es) *
              (sylPermTotal n (bs, e0) * (sylPermTotal n a₁ * (sylPermTotal n a₂ *
                (sylPermTotal n a₃ * (sylPermTotal n a₄ * sylPermTotal n a₅))))) *
              (evalSylZn n Cout * sylPermTotal n (bs, es))⁻¹
            = evalSylZn n Cout *
                ((sylPermTotal n (bs, es) * sylPermTotal n (bs, e0)) *
                  (sylPermTotal n a₁ * (sylPermTotal n a₂ *
                    (sylPermTotal n a₃ * (sylPermTotal n a₄ * sylPermTotal n a₅)))) *
                  (sylPermTotal n (bs, es))⁻¹) *
                (evalSylZn n Cout)⁻¹ := by group
          _ = _ := by
                rw [hmul, sylPermTotal_inv (by omega) (bs, es),
                  evalSylZn_revInvZn (by omega) Cout]
                dsimp [m]; group
      have hhd_eq : (L_full.headD (false, 0)).1 = (C.headD (false, 0)).1 := by
        rw [hC_eq]; dsimp [L_full]; rcases Cout with _ | ⟨c₀, _⟩ <;> rfl
      have hlt_eq : (L_full.getLastD (false, 0)).1 = (C.headD (false, 0)).1 := by
        rw [hC_eq]; dsimp [L_full]
        rcases Cout with _ | ⟨c₀, ctl⟩
        · simp [revInvZn, invSylZn_fst]
        · have hrev : revInvZn n (c₀ :: ctl) = revInvZn n ctl ++ [invSylZn n c₀] := by
            simp [revInvZn]
          rw [hrev, ← List.append_assoc, getLastD_concat]
          rfl
      rw [hF_eval, evalWordZn_evalSylZn n hL_red]
      refine ⟨by simp [L_full, revInvZn_length]; omega, hhd_eq, hlt_eq,
        ⟨Cout, [(s.1, m), a₁, a₂, a₃, a₄, a₅, invSylZn n s], s, hC_eq, hCout_red, hcore_red,
          rfl, rfl, rfl, rfl⟩,
        Cout ++ [(s.1, m)], [invSylZn n s] ++ revInvZn n Cout,
        a₁, a₂, a₃, a₄, a₅, ?_, ?_, ?_, hbw1, hbw2, ?_⟩
      · simp [L_full, List.append_assoc]
      · simp; omega
      · simp [revInvZn_length]; omega
      · intro p₀ T hpT hT_ne
        obtain ⟨hTm, Cm, hCm⟩ := hT_min p₀ T hpT hT_ne
        refine ⟨hTm, Cm ++ [(s.1, m)], [invSylZn n s] ++ revInvZn n Cm, ?_, ?_⟩
        · simp [hCm]
        · rw [hCm]; simp [revInvZn]
    · -- Right-merge (`s.1 ≠ a₀.1`, hence `s.1 = a₅.1`)
      have hs5 : s.1 = a₅.1 := (bool_three_pigeonhole hs0 ha05).symm
      have hm_ne0 : (a₅.2 + (invSylZn n s).2) % modLim n s.1 ≠ 0 := hmin_s.2 hs5
      let m := (a₅.2 + (invSylZn n s).2) % modLim n s.1
      have hsinv_val : validSyl n (invSylZn n s) = true := validSyl_invSylZn n hs_val
      have hm_val : validSyl n (s.1, m) = true := by
        have hv5 : 1 ≤ a₅.2 ∧ a₅.2 < modLim n a₅.1 := of_decide_eq_true ha5_v
        rw [← hs5] at hv5
        have hlt : m < modLim n s.1 := Nat.mod_lt _ (by omega)
        simp only [validSyl, decide_eq_true_eq]; omega
      have hcore_red : isRedZn n [s, a₀, a₁, a₂, a₃, a₄, (s.1, m)] = true := by
        have hrot_init : isRedZn n [a₀, a₁, a₂, a₃, a₄] = true := by
          have hcat_r : rotRZn n idx = [a₀, a₁, a₂, a₃, a₄] ++ [a₅] := hshape
          rw [hcat_r, isRedZn_append_iff] at hrot_red
          simp only [Bool.and_eq_true] at hrot_red; exact hrot_red.1.1
        have h1 : isRedZn n ([a₀, a₁, a₂, a₃, a₄] ++ [(s.1, m)]) = true := by
          rw [isRedZn_append_iff]
          have ha4_ne_s : a₄.1 ≠ s.1 := by rw [hs5]; exact ha45
          simp [hrot_init, isRedZn_singleton_iff, hm_val, bne_iff_ne, ha4_ne_s]
        change isRedZn n ([s] ++ ([a₀, a₁, a₂, a₃, a₄] ++ [(s.1, m)])) = true
        rw [isRedZn_append_iff, isRedZn_singleton_iff, hs_val, h1]
        exact bne_iff_ne.mpr hs0
      let L_full := Cout ++ [s, a₀, a₁, a₂, a₃, a₄, (s.1, m)] ++ revInvZn n Cout
      have hL_red : isRedZn n L_full = true := by
        dsimp [L_full]
        rw [isRedZn_append_iff, isRedZn_append_iff]
        have hgl2 : (Cout ++ [s, a₀, a₁, a₂, a₃, a₄, (s.1, m)]).getLast? = some (s.1, m) := by
          rw [List.getLast?_append_of_ne_nil _ (by simp)]; rfl
        rw [hCout_red, hcore_red, isRedZn_revInvZn n hCout_red, hgl2]
        rcases hgl : Cout.getLast? with _ | ⟨x⟩ <;>
          rcases hhd : (revInvZn n Cout).head? with _ | ⟨y⟩
        · rfl
        · dsimp only [invSylZn_fst]; rw [bne_iff_ne.mpr (hrev_sep y hhd)]; rfl
        · dsimp only [List.head?_cons]; rw [bne_iff_ne.mpr (hCout_sep x hgl)]; rfl
        · dsimp only [List.head?_cons, invSylZn_fst]
          rw [bne_iff_ne.mpr (hCout_sep x hgl), bne_iff_ne.mpr (hrev_sep y hhd)]; rfl
      have hF_eval : F = evalSylZn n L_full := by
        dsimp [F, L_full]
        rw [hC_eq, evalSylZn_append, evalSylZn_append, evalSylZn_append, hshape]
        rcases s with ⟨bs, es⟩
        rcases a₅ with ⟨b5, e5⟩
        dsimp only at hs5; subst hs5
        have hmul := sylPermTotal_mul_same_bool n bs ha5_v hsinv_val
        dsimp only [invSylZn] at hm_ne0 hmul
        rw [if_neg hm_ne0] at hmul
        simp only [evalSylZn, mul_one]
        calc evalSylZn n Cout * sylPermTotal n (bs, es) *
              (sylPermTotal n a₀ * (sylPermTotal n a₁ * (sylPermTotal n a₂ *
                (sylPermTotal n a₃ * (sylPermTotal n a₄ * sylPermTotal n (bs, e5)))))) *
              (evalSylZn n Cout * sylPermTotal n (bs, es))⁻¹
            = evalSylZn n Cout *
                (sylPermTotal n (bs, es) * (sylPermTotal n a₀ * (sylPermTotal n a₁ *
                  (sylPermTotal n a₂ * (sylPermTotal n a₃ *
                    (sylPermTotal n a₄ *
                      (sylPermTotal n (bs, e5) * sylPermTotal n (invSylZn n (bs, es))))))))) *
                (evalSylZn n Cout)⁻¹ := by
                  rw [← sylPermTotal_inv (by omega) (bs, es)]; group
          _ = _ := by
                dsimp only [invSylZn]
                rw [hmul, evalSylZn_revInvZn (by omega) Cout]
                dsimp [m, invSylZn]; try group
      have hhd_eq : (L_full.headD (false, 0)).1 = (C.headD (false, 0)).1 := by
        rw [hC_eq]; dsimp [L_full]; rcases Cout with _ | ⟨c₀, _⟩ <;> rfl
      have hlt_eq : (L_full.getLastD (false, 0)).1 = (C.headD (false, 0)).1 := by
        rw [hC_eq]; dsimp [L_full]
        rcases Cout with _ | ⟨c₀, ctl⟩
        · simp [revInvZn]
        · have hrev : revInvZn n (c₀ :: ctl) = revInvZn n ctl ++ [invSylZn n c₀] := by
            simp [revInvZn]
          rw [hrev, ← List.append_assoc, getLastD_concat]
          rfl
      rw [hF_eval, evalWordZn_evalSylZn n hL_red]
      refine ⟨by simp [L_full, revInvZn_length]; omega, hhd_eq, hlt_eq,
        ⟨Cout, [s, a₀, a₁, a₂, a₃, a₄, (s.1, m)], s, hC_eq, hCout_red, hcore_red,
          rfl, rfl, rfl, rfl⟩,
        Cout ++ [s], [(s.1, m)] ++ revInvZn n Cout,
        a₀, a₁, a₂, a₃, a₄, ?_, ?_, ?_, hbw0, hbw1, ?_⟩
      · simp [L_full, List.append_assoc]
      · simp; omega
      · simp [revInvZn_length]; omega
      · intro p₀ T hpT hT_ne
        obtain ⟨hTm, Cm, hCm⟩ := hT_min p₀ T hpT hT_ne
        refine ⟨hTm, Cm ++ [s], [(s.1, m)] ++ revInvZn n Cm, ?_, ?_⟩
        · simp [hCm]
        · rw [hCm]; simp [revInvZn]

-- ============================================================================
-- Section 3b: `(Ψ, Φ₂)`-Minimal Split-Slide Reduction in `ℤ_n * ℤ_{n+1}` (`∀ n ≥ 3`)
-- ============================================================================

private theorem getLastD_append_of_ne_nil {α : Type} (d : α) :
    ∀ (A B : List α), B ≠ [] → (A ++ B).getLastD d = B.getLastD d
  | [], _, _ => rfl
  | _ :: as, B, hB => by
      have ih := getLastD_append_of_ne_nil d as B hB
      rcases h : as ++ B with _ | ⟨b, bs⟩
      · exact absurd (List.append_eq_nil_iff.mp h).2 hB
      · rw [List.cons_append, h]; rw [h] at ih; exact ih

private theorem headD_append_of_ne_nil {α : Type} (d : α) {A : List α} (B : List α)
    (hA : A ≠ []) : (A ++ B).headD d = A.headD d := by
  rcases A with _ | ⟨a, as⟩
  · exact absurd rfl hA
  · rfl

private theorem evalWordZn_inv_eq_revInvZn {n : ℕ} (hn : 1 ≤ n)
    {u : Equiv.Perm (RedZn n)} (hu : u ∈ HZn n) :
    evalWordZn u⁻¹ = revInvZn n (evalWordZn u) := by
  let L := evalWordZn u
  have hred : isRedZn n L = true := evalWordZn_isRedZn u
  have hrev_red : isRedZn n (revInvZn n L) = true := isRedZn_revInvZn n hred
  have hev : evalSylZn n (revInvZn n L) = u⁻¹ := by
    rw [evalSylZn_revInvZn hn L, evalSylZn_evalWordZn n hu]
  rw [← hev, evalWordZn_evalSylZn n hrev_red]

private theorem IsRConjZn.inv {n : ℕ} (hn : 3 ≤ n) {F : Equiv.Perm (RedZn n)}
    (hF : IsRConjZn n F) : IsRConjZn n F⁻¹ := by
  obtain ⟨C, idx, hC, rfl⟩ := hF
  have hrel := rhoZn_relAK_rot0 hn
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, _, _, _, _, _, _, _, _, _, _, _⟩ := rotRZn_props hn idx
  -- Notice `(evalSylZn n (rotRZn n idx))⁻¹ = evalSylZn n (revInvZn n (rotRZn n idx))`
  -- Easier: every `rotRZn n idx` is conjugate in `HZn n` to `relAK^±1`, so its inverse is too!
  have hrot_conj : IsRConjZn n (evalSylZn n (rotRZn n idx))⁻¹ := by
    have hstep : ∀ k : ℕ, ∀ i₀ : Fin 12,
        IsRConjZn n (evalSylZn n (rotRZn n i₀))⁻¹ →
        IsRConjZn n (evalSylZn n (rotRZn n (Nat.iterate nextRotIdx k i₀)))⁻¹ := by
      intro k
      induction k with
      | zero => intro _ h; exact h
      | succ m ih =>
          intro i₀ h
          let ik := Nat.iterate nextRotIdx m i₀
          have hik : IsRConjZn n (evalSylZn n (rotRZn n ik))⁻¹ := ih i₀ h
          obtain ⟨b₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hnx, _⟩ := rotRZn_props hn ik
          have heq : (evalSylZn n (rotRZn n (nextRotIdx ik)))⁻¹ =
              (sylPermTotal n b₀)⁻¹ * (evalSylZn n (rotRZn n ik))⁻¹ *
                ((sylPermTotal n b₀)⁻¹)⁻¹ := by
            rw [← hnx]; group
          have hiter : Nat.iterate nextRotIdx (m + 1) i₀ = nextRotIdx ik :=
            Function.iterate_succ_apply' nextRotIdx m i₀
          rw [hiter, heq]
          exact hik.conj ((HZn n).inv_mem (sylPermTotal_mem_HZn n b₀))
    have h0 : IsRConjZn n (evalSylZn n (rotRZn n 0))⁻¹ := by
      refine ⟨[], 6, rfl, ?_⟩
      simp only [evalSylZn, one_mul, inv_one, mul_one]
      rw [← hrel.1, ← hrel.2, ← map_inv]
    have h6 : IsRConjZn n (evalSylZn n (rotRZn n 6))⁻¹ := by
      refine ⟨[], 0, rfl, ?_⟩
      simp only [evalSylZn, one_mul, inv_one, mul_one]
      rw [← hrel.2, ← hrel.1, ← map_inv, inv_inv]
    fin_cases idx
    · exact h0
    · exact hstep 1 0 h0
    · exact hstep 2 0 h0
    · exact hstep 3 0 h0
    · exact hstep 4 0 h0
    · exact hstep 5 0 h0
    · exact h6
    · exact hstep 1 6 h6
    · exact hstep 2 6 h6
    · exact hstep 3 6 h6
    · exact hstep 4 6 h6
    · exact hstep 5 6 h6
  have hinv_eq : (evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹)⁻¹ =
      evalSylZn n C * (evalSylZn n (rotRZn n idx))⁻¹ * (evalSylZn n C)⁻¹ := by group
  rw [hinv_eq]
  exact hrot_conj.conj (evalSylZn_mem_HZn n C)

private theorem any_coat_len_le_zn {n : ℕ} (hn : 3 ≤ n) {D : List SylZn} (idx : Fin 12)
    (hD : isRedZn n D = true) :
    let F := evalSylZn n D * evalSylZn n (rotRZn n idx) * (evalSylZn n D)⁻¹
    (D = [] → (evalWordZn F).length = 6) ∧
    (D ≠ [] → (evalWordZn F).length ≤ 2 * D.length + 5) := by
  intro F
  obtain ⟨C', idx', hlen, hred', hmin', heq⟩ :=
    exists_innerMinZn_aux hn D.length D idx (Nat.le_refl _) hD
  have hnf := innerMinZn_normal_form hn hred' hmin'
  dsimp only at hnf
  refine ⟨?_, ?_⟩
  · intro hnil
    subst hnil
    have hC'0 : C' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    dsimp [F]; rw [heq]
    exact (hnf.1 hC'0).2
  · intro hne
    have hD_pos : 1 ≤ D.length := List.length_pos_iff.mpr hne
    dsimp [F]; rw [heq]
    by_cases hC'0 : C' = []
    · rw [(hnf.1 hC'0).2]; omega
    · rw [(hnf.2 hC'0).1]; omega

private theorem redListZn_append_merge_len_le (n : ℕ) {A B : List SylZn}
    (hA_ne : A ≠ []) (hB_ne : B ≠ [])
    (hA_val : A.all (validSyl n) = true) (hB_val : B.all (validSyl n) = true)
    (hmatch : (A.getLastD (false, 0)).1 = (B.headD (true, 0)).1) :
    (redListZn n (A ++ B)).length ≤ A.length + B.length - 1 := by
  obtain ⟨A_init, a, _, rfl⟩ := splitSnoc_spec A hA_ne
  rcases B with _ | ⟨b, bs⟩
  · exact absurd rfl hB_ne
  · rw [getLastD_concat] at hmatch
    simp only [List.headD_cons] at hmatch
    have ha_v : validSyl n a = true := by
      rw [List.all_append] at hA_val; simp only [Bool.and_eq_true, List.all_cons, List.all_nil,
        Bool.and_true] at hA_val; exact hA_val.2
    have hb_v : validSyl n b = true := by
      simp only [List.all_cons, Bool.and_eq_true] at hB_val; exact hB_val.1
    have hAi_v : A_init.all (validSyl n) = true := by
      rw [List.all_append] at hA_val; simp only [Bool.and_eq_true] at hA_val; exact hA_val.1
    have hbs_v : bs.all (validSyl n) = true := by
      simp only [List.all_cons, Bool.and_eq_true] at hB_val; exact hB_val.2
    rcases a with ⟨ba, ea⟩
    rcases b with ⟨bb, eb⟩
    dsimp only at hmatch; subst hmatch
    have hmul := sylPermTotal_mul_same_bool n ba ha_v hb_v
    have hall_orig : ((A_init ++ [(ba, ea)]) ++ ((ba, eb) :: bs)).all (validSyl n) = true := by
      simp [hAi_v, ha_v, hb_v, hbs_v]
    rw [← evalWordZn_evalSylZn_eq_redListZn n hall_orig]
    by_cases hsum0 : (ea + eb) % modLim n ba = 0
    · rw [if_pos hsum0] at hmul
      have hev : evalSylZn n ((A_init ++ [(ba, ea)]) ++ ((ba, eb) :: bs)) =
          evalSylZn n (A_init ++ bs) := by
        rw [evalSylZn_append, evalSylZn_append, evalSylZn_append]
        simp only [evalSylZn, mul_one]
        calc (evalSylZn n A_init * sylPermTotal n (ba, ea)) *
              (sylPermTotal n (ba, eb) * evalSylZn n bs)
            = evalSylZn n A_init * (sylPermTotal n (ba, ea) * sylPermTotal n (ba, eb)) *
                evalSylZn n bs := by group
          _ = _ := by rw [hmul, mul_one]
      have hall2 : (A_init ++ bs).all (validSyl n) = true := by simp [hAi_v, hbs_v]
      rw [hev]
      exact (evalWordZn_evalSylZn_len_le hall2).trans (by simp)
    · rw [if_neg hsum0] at hmul
      let sm : SylZn := (ba, (ea + eb) % modLim n ba)
      have hsm_v : validSyl n sm = true := by
        have hva : 1 ≤ ea ∧ ea < modLim n ba := of_decide_eq_true ha_v
        have hlt : (ea + eb) % modLim n ba < modLim n ba := Nat.mod_lt _ (by omega)
        simp only [sm, validSyl, decide_eq_true_eq]; omega
      have hev : evalSylZn n ((A_init ++ [(ba, ea)]) ++ ((ba, eb) :: bs)) =
          evalSylZn n (A_init ++ [sm] ++ bs) := by
        rw [evalSylZn_append, evalSylZn_append, evalSylZn_append, evalSylZn_append]
        simp only [evalSylZn, mul_one, sm]
        calc (evalSylZn n A_init * sylPermTotal n (ba, ea)) *
              (sylPermTotal n (ba, eb) * evalSylZn n bs)
            = evalSylZn n A_init * (sylPermTotal n (ba, ea) * sylPermTotal n (ba, eb)) *
                evalSylZn n bs := by group
          _ = _ := by rw [hmul]
      have hall2 : (A_init ++ [sm] ++ bs).all (validSyl n) = true := by
        simp [hAi_v, hsm_v, hbs_v]
      rw [hev]
      exact (evalWordZn_evalSylZn_len_le hall2).trans (by simp; omega)

private theorem conj_inv_syl_len_zn {n : ℕ} (hn : 3 ≤ n)
    {C : List SylZn} {idx : Fin 12} (hC : isRedZn n C = true) (hmin : InnerMinZn n C idx)
    {p : SylZn} (hp : validSyl n p = true) :
    let F := evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹
    let F' := (sylPermTotal n p)⁻¹ * F * sylPermTotal n p
    (C = [] → (evalWordZn F').length ≤ 7) ∧
    (∀ tail, C = p :: tail → tail = [] → (evalWordZn F').length = 6) ∧
    (∀ tail, C = p :: tail → tail ≠ [] → (evalWordZn F').length = (evalWordZn F).length - 2) ∧
    (∀ p₀ tail, C = p₀ :: tail → p₀.1 = p.1 → (evalWordZn F').length ≤ (evalWordZn F).length) ∧
    (evalWordZn F').length ≤ (evalWordZn F).length + 2 := by
  intro F F'
  have hn1 : 1 ≤ n := by omega
  let q := invSylZn n p
  have hq_val : validSyl n q = true := validSyl_invSylZn n hp
  have hp_inv_eq : (sylPermTotal n p)⁻¹ = sylPermTotal n q := sylPermTotal_inv hn1 p
  have hF_mem : F ∈ HZn n := IsRConjZn.mem_HZn ⟨C, idx, hC, rfl⟩
  have hgen_le : (evalWordZn F').length ≤ (evalWordZn F).length + 2 := by
    have hrew : F' = sylPermTotal n q * F * (sylPermTotal n q)⁻¹ := by
      dsimp [F']; rw [← hp_inv_eq, inv_inv]
    rw [hrew]
    exact evalWordZn_conj_syl_len_le hn1 hF_mem hq_val
  have hnf := innerMinZn_normal_form hn hC hmin
  dsimp only at hnf
  refine ⟨?_, ?_, ?_, ?_, hgen_le⟩
  · intro hnil
    subst hnil
    have hrew : F' = evalSylZn n [q] * evalSylZn n (rotRZn n idx) * (evalSylZn n [q])⁻¹ := by
      dsimp [F', F]; simp only [evalSylZn, one_mul, mul_one, inv_one, ← hp_inv_eq]; group
    rw [hrew]
    exact (any_coat_len_le_zn hn idx ((isRedZn_singleton_iff n q).trans hq_val)).2 (by simp)
  · intro tail hCt htnil
    subst htnil; subst hCt
    have hrew : F' = evalSylZn n (rotRZn n idx) := by
      dsimp [F', F]; simp [evalSylZn]; group
    obtain ⟨_, hrot_red, _⟩ := (rotRZn_props hn idx).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    rw [hrew, evalWordZn_evalSylZn n hrot_red]
    obtain ⟨_, _, _, _, _, _, hsh, _⟩ := rotRZn_props hn idx
    rw [hsh]; rfl
  · intro tail hCt htne
    have hCne : C ≠ [] := by rw [hCt]; simp
    obtain ⟨hlenF, _, _, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, hsub⟩⟩ := hnf.2 hCne
    obtain ⟨hT_min, _, _, _, _⟩ := hsub p tail hCt htne
    have htail_red : isRedZn n tail = true := by rw [hCt] at hC; exact isRedZn_tail n hC
    have hrew : F' = evalSylZn n tail * evalSylZn n (rotRZn n idx) * (evalSylZn n tail)⁻¹ := by
      dsimp [F', F]; rw [hCt]; simp only [evalSylZn]; group
    have hnf_t := (innerMinZn_normal_form hn htail_red hT_min).2 htne
    rw [hrew, hnf_t.1, hlenF, hCt]
    simp; omega
  · intro p₀ tail hCt hp0_b
    have hCne : C ≠ [] := by rw [hCt]; simp
    have hlenF : (evalWordZn F).length = 2 * C.length + 5 := (hnf.2 hCne).1
    have hp0_val : validSyl n p₀ = true := by rw [hCt] at hC; exact isRedZn_head_valid n hC
    have htail_red : isRedZn n tail = true := by rw [hCt] at hC; exact isRedZn_tail n hC
    rcases p with ⟨bp, ep⟩
    rcases p₀ with ⟨b0, e0⟩
    dsimp only at hp0_b; subst b0
    have hmul := sylPermTotal_mul_same_bool n bp hq_val hp0_val
    dsimp only [q, invSylZn] at hmul
    by_cases hsum0 : (modLim n bp - ep + e0) % modLim n bp = 0
    · rw [if_pos hsum0] at hmul
      have hrew : F' = evalSylZn n tail * evalSylZn n (rotRZn n idx) * (evalSylZn n tail)⁻¹ := by
        dsimp [F', F]
        rw [hCt, hp_inv_eq]
        simp only [evalSylZn]
        calc sylPermTotal n q * (sylPermTotal n (bp, e0) * evalSylZn n tail *
              evalSylZn n (rotRZn n idx) * (sylPermTotal n (bp, e0) * evalSylZn n tail)⁻¹) *
              sylPermTotal n (bp, ep)
            = (sylPermTotal n q * sylPermTotal n (bp, e0)) *
                (evalSylZn n tail * evalSylZn n (rotRZn n idx) * (evalSylZn n tail)⁻¹) *
                (sylPermTotal n q * sylPermTotal n (bp, e0))⁻¹ := by
                  rw [← hp_inv_eq]; group
          _ = _ := by
                have hq_pair : (bp, modLim n bp - ep) = q := rfl
                rw [← hq_pair, hmul, one_mul, inv_one, mul_one]
      rw [hrew]
      by_cases htnil : tail = []
      · rw [(any_coat_len_le_zn hn idx htail_red).1 htnil, hlenF, hCt, htnil]; simp
      · have hb := (any_coat_len_le_zn hn idx htail_red).2 htnil
        rw [hlenF, hCt]; simp at hb ⊢; omega
    · rw [if_neg hsum0] at hmul
      let sm : SylZn := (bp, (modLim n bp - ep + e0) % modLim n bp)
      have hsm_val : validSyl n sm = true := by
        have hvq : 1 ≤ q.2 ∧ q.2 < modLim n bp := of_decide_eq_true hq_val
        dsimp only [q, invSylZn] at hvq
        have hlt : (modLim n bp - ep + e0) % modLim n bp < modLim n bp := Nat.mod_lt _ (by omega)
        simp only [sm, validSyl, decide_eq_true_eq]; omega
      have hD_red : isRedZn n (sm :: tail) = true := by
        rcases tail with _ | ⟨t₀, ts⟩
        · exact hsm_val
        · rw [hCt] at hC
          simp only [isRedZn, Bool.and_eq_true] at hC ⊢
          exact ⟨⟨hsm_val, hC.1.2⟩, hC.2⟩
      have hrew : F' = evalSylZn n (sm :: tail) * evalSylZn n (rotRZn n idx) *
          (evalSylZn n (sm :: tail))⁻¹ := by
        dsimp [F', F]
        rw [hCt, hp_inv_eq]
        simp only [evalSylZn]
        have hq_pair : (bp, modLim n bp - ep) = q := rfl
        calc sylPermTotal n q * (sylPermTotal n (bp, e0) * evalSylZn n tail *
              evalSylZn n (rotRZn n idx) * (sylPermTotal n (bp, e0) * evalSylZn n tail)⁻¹) *
              sylPermTotal n (bp, ep)
            = ((sylPermTotal n (bp, modLim n bp - ep) * sylPermTotal n (bp, e0)) * evalSylZn n tail) *
                evalSylZn n (rotRZn n idx) *
                ((sylPermTotal n (bp, modLim n bp - ep) * sylPermTotal n (bp, e0)) * evalSylZn n tail)⁻¹ := by
                  rw [hq_pair, ← hp_inv_eq]; group
          _ = _ := by rw [hmul]
      rw [hrew]
      have hb := (any_coat_len_le_zn hn idx hD_red).2 (by simp)
      rw [hlenF, hCt]
      simpa using hb

private theorem append_prefix_le {α : Type} :
    ∀ {A B X Y : List α}, A ++ B = X ++ Y → A.length ≤ X.length →
      ∃ M : List α, X = A ++ M ∧ M ++ Y = B
  | [], B, X, _, h, _ => ⟨X, rfl, h.symm⟩
  | _ :: _, _, [], _, _, hle => by simp at hle
  | _ :: _, _, _ :: _, _, h, hle => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htl⟩
      obtain ⟨M, rfl, hm⟩ := append_prefix_le htl (by simp at hle; exact hle)
      exact ⟨M, rfl, hm⟩

private theorem strip_prefix_len_zn {n : ℕ} (hn : 3 ≤ n)
    {C : List SylZn} {idx : Fin 12} (hC : isRedZn n C = true) (hmin : InnerMinZn n C idx)
    (hC_ne : C ≠ []) {D L_rem : List SylZn}
    (hsplit : evalWordZn (evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹) =
      D ++ L_rem)
    (hD_pos : 1 ≤ D.length) (hD_le : D.length ≤ 6) :
    let F := evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹
    let F' := (evalSylZn n D)⁻¹ * F * evalSylZn n D
    (D.length < C.length → (evalWordZn F').length = (evalWordZn F).length - 2 * D.length) ∧
    (C.length ≤ D.length → (evalWordZn F').length ≤ 6) := by
  intro F F'
  have hnf := (innerMinZn_normal_form hn hC hmin).2 hC_ne
  obtain ⟨hlenF, _, _, ⟨Cout, Inner7, s, hC_eq, hCout_red, hIn_red, hIn_len, hIn_hd, hIn_lt, hF_word⟩, _⟩ := hnf
  have hCout_len : Cout.length + 1 = C.length := by rw [hC_eq, List.length_append]; rfl
  refine ⟨?_, ?_⟩
  · intro hlt
    have heq_words : D ++ L_rem = Cout ++ (Inner7 ++ revInvZn n Cout) := by
      change D ++ L_rem = _
      rw [← hsplit, hF_word, List.append_assoc]
    obtain ⟨C_mid, hCout_sp, _⟩ := append_prefix_le heq_words (by omega)
    let C_rem := C_mid ++ [s]
    have hC_sp : C = D ++ C_rem := by rw [hC_eq, hCout_sp, List.append_assoc]
    have hCrem_ne : C_rem ≠ [] := by simp [C_rem]
    have hCrem_red : isRedZn n C_rem = true := by
      rw [hC_sp, isRedZn_append_iff] at hC
      simp only [Bool.and_eq_true] at hC; exact hC.1.2
    have hCrem_min : InnerMinZn n C_rem idx := by
      intro E t hEt
      exact hmin (D ++ E) t (by rw [hC_sp, hEt, List.append_assoc])
    have hF'_eq : F' = evalSylZn n C_rem * evalSylZn n (rotRZn n idx) * (evalSylZn n C_rem)⁻¹ := by
      dsimp [F', F]
      rw [hC_sp, evalSylZn_append]
      group
    have hlen_rem := ((innerMinZn_normal_form hn hCrem_red hCrem_min).2 hCrem_ne).1
    have hC_len : C.length = D.length + C_rem.length := by rw [hC_sp, List.length_append]
    rw [hF'_eq, hlen_rem, hlenF, hC_len]
    omega
  · intro hge
    have heq_words : Cout ++ (Inner7 ++ revInvZn n Cout) = D ++ L_rem := by
      rw [← List.append_assoc, ← hF_word]; exact hsplit
    obtain ⟨I_pre, hD_sp, hI_rest⟩ := append_prefix_le heq_words (by omega)
    have hD_len : D.length = Cout.length + I_pre.length := by rw [hD_sp, List.length_append]
    have hIpre_pos : 1 ≤ I_pre.length := by omega
    have hIpre_le6 : I_pre.length ≤ 6 := by omega
    obtain ⟨I_suf, hIn_sp, hLrem_sp⟩ := append_prefix_le hI_rest (by omega)
    have hIn_sum : I_pre.length + I_suf.length = 7 := by
      rw [← hIn_len, hIn_sp, List.length_append]
    have hIpre_ne : I_pre ≠ [] := List.ne_nil_of_length_pos hIpre_pos
    have hIsuf_ne : I_suf ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hF_mem : F ∈ HZn n := IsRConjZn.mem_HZn ⟨C, idx, hC, rfl⟩
    have hF_ev : F = evalSylZn n (D ++ L_rem) := by
      dsimp [F] at hsplit ⊢
      rw [← hsplit, evalSylZn_evalWordZn n hF_mem]
    have hF'_ev : F' = evalSylZn n (I_suf ++ I_pre) := by
      dsimp [F']
      rw [hF_ev, evalSylZn_append]
      have hlr : evalSylZn n L_rem = evalSylZn n I_suf * (evalSylZn n Cout)⁻¹ := by
        rw [← hLrem_sp, evalSylZn_append, evalSylZn_revInvZn (by omega) Cout]
      have hd : evalSylZn n D = evalSylZn n Cout * evalSylZn n I_pre := by
        rw [hD_sp, evalSylZn_append]
      calc (evalSylZn n D)⁻¹ * (evalSylZn n D * evalSylZn n L_rem) * evalSylZn n D
          = evalSylZn n L_rem * evalSylZn n D := by group
        _ = (evalSylZn n I_suf * (evalSylZn n Cout)⁻¹) *
              (evalSylZn n Cout * evalSylZn n I_pre) := by rw [hlr, hd]
        _ = evalSylZn n I_suf * evalSylZn n I_pre := by group
        _ = evalSylZn n (I_suf ++ I_pre) := (evalSylZn_append n I_suf I_pre).symm
    have hIn_val : (I_pre ++ I_suf).all (validSyl n) = true := by
      rw [← hIn_sp]; exact isRedZn_all_valid n hIn_red
    rw [List.all_append, Bool.and_eq_true] at hIn_val
    have hmatch : (I_suf.getLastD (false, 0)).1 = (I_pre.headD (true, 0)).1 := by
      have h1 : (Inner7.getLastD (false, 0)).1 = (I_suf.getLastD (false, 0)).1 := by
        rw [hIn_sp, getLastD_append_of_ne_nil _ I_pre I_suf hIsuf_ne]
      have h2 : (Inner7.headD (false, 0)).1 = (I_pre.headD (true, 0)).1 := by
        rcases I_pre with _ | ⟨x, _⟩
        · exact absurd rfl hIpre_ne
        · rw [hIn_sp]; rfl
      rw [← h1, ← h2, hIn_lt, hIn_hd]
    have hall_sp : (I_suf ++ I_pre).all (validSyl n) = true := by
      rw [List.all_append]; simp [hIn_val.1, hIn_val.2]
    rw [hF'_ev, evalWordZn_evalSylZn_eq_redListZn n hall_sp]
    have hb := redListZn_append_merge_len_le n hIsuf_ne hIpre_ne hIn_val.2 hIn_val.1 hmatch
    omega

private theorem strip_suffix_len_zn {n : ℕ} (hn : 3 ≤ n)
    {C : List SylZn} {idx : Fin 12} (hC : isRedZn n C = true) (hmin : InnerMinZn n C idx)
    (hC_ne : C ≠ []) {L_keep D : List SylZn}
    (hsplit : evalWordZn (evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹) =
      L_keep ++ D)
    (hD_pos : 1 ≤ D.length) (hD_le : D.length ≤ 6) :
    let F := evalSylZn n C * evalSylZn n (rotRZn n idx) * (evalSylZn n C)⁻¹
    let F' := evalSylZn n D * F * (evalSylZn n D)⁻¹
    (D.length < C.length → (evalWordZn F').length = (evalWordZn F).length - 2 * D.length) ∧
    (C.length ≤ D.length → (evalWordZn F').length ≤ 6) := by
  intro F F'
  have hn1 : 1 ≤ n := by omega
  have hF_rc : IsRConjZn n F := ⟨C, idx, hC, rfl⟩
  obtain ⟨C_i, idx_i, hCi_red, hCi_min, hFi_eq⟩ := exists_innerMinZn hn (hF_rc.inv hn)
  have hlenF : (evalWordZn F).length = 2 * C.length + 5 :=
    ((innerMinZn_normal_form hn hC hmin).2 hC_ne).1
  have hFi_word : evalWordZn F⁻¹ = revInvZn n D ++ revInvZn n L_keep := by
    rw [evalWordZn_inv_eq_revInvZn hn1 hF_rc.mem_HZn, hsplit, revInvZn_append]
  have hlenFi : (evalWordZn F⁻¹).length = 2 * C.length + 5 := by
    rw [evalWordZn_inv_eq_revInvZn hn1 hF_rc.mem_HZn, revInvZn_length, hlenF]
  have hCi_ne : C_i ≠ [] := by
    intro hnil
    have h6 := ((innerMinZn_normal_form hn hCi_red hCi_min).1 hnil).2
    rw [← hFi_eq, hlenFi] at h6
    have : 1 ≤ C.length := List.length_pos_iff.mpr hC_ne
    omega
  have hCi_len : C_i.length = C.length := by
    have hlen_i := ((innerMinZn_normal_form hn hCi_red hCi_min).2 hCi_ne).1
    rw [← hFi_eq, hlenFi] at hlen_i
    omega
  let E := revInvZn n D
  have hE_len : E.length = D.length := revInvZn_length n D
  have hFi_sp : evalWordZn (evalSylZn n C_i * evalSylZn n (rotRZn n idx_i) *
      (evalSylZn n C_i)⁻¹) = E ++ revInvZn n L_keep := by
    rw [← hFi_eq, hFi_word]
  have hpre := strip_prefix_len_zn hn hCi_red hCi_min hCi_ne hFi_sp
    (by omega) (by omega)
  dsimp only at hpre
  rw [← hFi_eq, hlenFi, ← hlenF, hE_len, hCi_len] at hpre
  have hF'_inv_eq : (evalSylZn n E)⁻¹ * F⁻¹ * evalSylZn n E = F'⁻¹ := by
    dsimp [E, F']
    rw [evalSylZn_revInvZn hn1 D]
    group
  have hF'_mem : F' ∈ HZn n :=
    (HZn n).mul_mem ((HZn n).mul_mem (evalSylZn_mem_HZn n D) hF_rc.mem_HZn)
      ((HZn n).inv_mem (evalSylZn_mem_HZn n D))
  have hF'_len_eq :
      (evalWordZn ((evalSylZn n E)⁻¹ * F⁻¹ * evalSylZn n E)).length = (evalWordZn F').length := by
    rw [hF'_inv_eq, evalWordZn_inv_eq_revInvZn hn1 hF'_mem, revInvZn_length]
  rw [hF'_len_eq] at hpre
  exact hpre

private theorem isRedZn_reverse_local (n : ℕ) :
    ∀ {L : List SylZn}, isRedZn n L = true → isRedZn n L.reverse = true
  | [], _ => rfl
  | [s], hs => hs
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedZn, Bool.and_eq_true] at h
      have ih := isRedZn_reverse_local n h.2
      rw [List.reverse_cons, isRedZn_append_iff]
      have hlast_rev : (s₂ :: tl).reverse.getLast? = some s₂ := by
        rw [List.getLast?_reverse]; rfl
      rw [ih, isRedZn_singleton_iff, h.1.1, hlast_rev, List.head?_singleton]
      exact bne_iff_ne.mpr (bne_iff_ne.mp h.1.2).symm

private theorem redListZn_of_isRedZn (n : ℕ) {L : List SylZn} (hL : isRedZn n L = true) :
    redListZn n L = L := by
  rw [← evalWordZn_evalSylZn_eq_redListZn n (isRedZn_all_valid n hL), evalWordZn_evalSylZn n hL]

private theorem cancelSeamZn_aux {n : ℕ} (hn : 1 ≤ n) :
    ∀ (X_rev Y : List SylZn),
      isRedZn n X_rev = true → isRedZn n Y = true →
      ∃ (X_keep D_Y Y_keep : List SylZn),
        isRedZn n D_Y = true ∧
        isRedZn n X_keep = true ∧
        isRedZn n Y_keep = true ∧
        Y = D_Y ++ Y_keep ∧
        X_rev.reverse = X_keep ++ revInvZn n D_Y ∧
        ((redListZn n (X_rev.reverse ++ Y) = X_keep ++ Y_keep ∧
          isRedZn n (X_keep ++ Y_keep) = true) ∨
         ∃ (X_base Y_base : List SylZn) (x y m : SylZn),
           X_keep = X_base ++ [x] ∧ Y_keep = y :: Y_base ∧
           x.1 = y.1 ∧ (x.2 + y.2) % modLim n x.1 ≠ 0 ∧
           validSyl n m = true ∧ m.1 = x.1 ∧
           redListZn n (X_rev.reverse ++ Y) = X_base ++ [m] ++ Y_base ∧
           isRedZn n (X_base ++ [m] ++ Y_base) = true)
  | [], Y, _, hY =>
      ⟨[], [], Y, rfl, rfl, hY, rfl, rfl, Or.inl ⟨redListZn_of_isRedZn n hY, hY⟩⟩
  | X_rev, [], hX, _ => by
      have hXr : isRedZn n X_rev.reverse = true := isRedZn_reverse_local n hX
      exact ⟨X_rev.reverse, [], [], rfl, hXr, rfl, rfl, by simp [revInvZn],
        Or.inl ⟨by rw [List.append_nil]; exact redListZn_of_isRedZn n hXr, by simpa using hXr⟩⟩
  | x :: xs, y :: ys, hX, hY => by
      have hx_v : validSyl n x = true := isRedZn_head_valid n hX
      have hxs_red : isRedZn n xs = true := isRedZn_tail n hX
      have hy_v : validSyl n y = true := isRedZn_head_valid n hY
      have hys_red : isRedZn n ys = true := isRedZn_tail n hY
      have hX_full : isRedZn n (xs.reverse ++ [x]) = true := by
        simpa using isRedZn_reverse_local n hX
      by_cases hxy : x.1 = y.1
      · by_cases hsum0 : (x.2 + y.2) % modLim n x.1 = 0
        · obtain ⟨Xk, DY, Yk, hDY, hXk, hYk, hY_sp, hX_sp, hres⟩ :=
            cancelSeamZn_aux hn xs ys hxs_red hys_red
          have hx_eq_inv : x = invSylZn n y := by
            rcases x with ⟨bx, ex⟩
            rcases y with ⟨by_, ey⟩
            dsimp only at hxy; subst hxy
            have hvx : 1 ≤ ex ∧ ex < modLim n bx := of_decide_eq_true hx_v
            have hvy : 1 ≤ ey ∧ ey < modLim n bx := of_decide_eq_true hy_v
            have hadd : ex + ey = modLim n bx := by
              have hlt : ex + ey < 2 * modLim n bx := by omega
              obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum0
              rcases q with _ | _ | q' <;> nlinarith
            unfold invSylZn; dsimp only; ext <;> [rfl; omega]
          have hy_DY_red : isRedZn n (y :: DY) = true := by
            rcases DY with _ | ⟨d₀, dtl⟩
            · exact hy_v
            · rw [hY_sp] at hY
              simp only [List.cons_append, isRedZn, Bool.and_eq_true] at hY ⊢
              exact ⟨hY.1, hDY⟩
          have hall1 : ((x :: xs).reverse ++ (y :: ys)).all (validSyl n) = true := by
            rw [List.all_append, isRedZn_all_valid n (isRedZn_reverse_local n hX),
              isRedZn_all_valid n hY]
            rfl
          have hall2 : (xs.reverse ++ ys).all (validSyl n) = true := by
            rw [List.all_append, isRedZn_all_valid n (isRedZn_reverse_local n hxs_red),
              isRedZn_all_valid n hys_red]
            rfl
          have hred_eq : redListZn n ((x :: xs).reverse ++ (y :: ys)) =
              redListZn n (xs.reverse ++ ys) := by
            rw [← evalWordZn_evalSylZn_eq_redListZn n hall1,
                ← evalWordZn_evalSylZn_eq_redListZn n hall2]
            congr 1
            rw [List.reverse_cons, evalSylZn_append, evalSylZn_append, evalSylZn_append]
            simp only [evalSylZn, mul_one]
            rcases x with ⟨bx, ex⟩
            rcases y with ⟨by_, ey⟩
            dsimp only at hxy; subst hxy
            have hmul := sylPermTotal_mul_same_bool n bx hx_v hy_v
            rw [if_pos hsum0] at hmul
            calc (evalSylZn n xs.reverse * sylPermTotal n (bx, ex)) *
                  (sylPermTotal n (bx, ey) * evalSylZn n ys)
                = evalSylZn n xs.reverse *
                    (sylPermTotal n (bx, ex) * sylPermTotal n (bx, ey)) *
                    evalSylZn n ys := by group
              _ = _ := by rw [hmul, mul_one]
          refine ⟨Xk, y :: DY, Yk, hy_DY_red, hXk, hYk,
            by simp [hY_sp], ?_, ?_⟩
          · rw [List.reverse_cons, hX_sp, hx_eq_inv]
            simp [revInvZn, List.append_assoc]
          · rwa [hred_eq]
        · let m : SylZn := (x.1, (x.2 + y.2) % modLim n x.1)
          have hm_v : validSyl n m = true := by
            have hvx : 1 ≤ x.2 ∧ x.2 < modLim n x.1 := of_decide_eq_true hx_v
            have hlt : (x.2 + y.2) % modLim n x.1 < modLim n x.1 := Nat.mod_lt _ (by omega)
            simp only [m, validSyl, decide_eq_true_eq]; omega
          have hxs_sep : ∀ z, xs.reverse.getLast? = some z → z.1 ≠ m.1 := by
            rw [isRedZn_append_iff] at hX_full
            simp only [Bool.and_eq_true, List.head?_singleton] at hX_full
            intro z hz; rw [hz] at hX_full; exact bne_iff_ne.mp hX_full.2
          have hys_sep : ∀ w, ys.head? = some w → m.1 ≠ w.1 := by
            rcases ys with _ | ⟨w₀, wtl⟩
            · intro _ hw; cases hw
            · simp only [isRedZn, Bool.and_eq_true] at hY
              intro w hw; simp at hw; subst hw
              dsimp [m]; rw [hxy]; exact bne_iff_ne.mp hY.1.2
          have hm_red : isRedZn n (xs.reverse ++ [m] ++ ys) = true := by
            rw [isRedZn_append_iff, isRedZn_append_iff]
            have hgl2 : (xs.reverse ++ [m]).getLast? = some m := List.getLast?_concat
            rw [isRedZn_reverse_local n hxs_red, isRedZn_singleton_iff, hm_v, hys_red, hgl2]
            rcases hgl : xs.reverse.getLast? with _ | ⟨z⟩ <;>
              rcases hhd : ys.head? with _ | ⟨w⟩
            · rfl
            · dsimp only; rw [bne_iff_ne.mpr (hys_sep w hhd)]; rfl
            · dsimp only [List.head?_cons]; rw [bne_iff_ne.mpr (hxs_sep z hgl)]; rfl
            · dsimp only [List.head?_cons]
              rw [bne_iff_ne.mpr (hxs_sep z hgl), bne_iff_ne.mpr (hys_sep w hhd)]; rfl
          have hall1 : ((x :: xs).reverse ++ (y :: ys)).all (validSyl n) = true := by
            rw [List.all_append, isRedZn_all_valid n (isRedZn_reverse_local n hX),
              isRedZn_all_valid n hY]
            rfl
          have hred_eq : redListZn n ((x :: xs).reverse ++ (y :: ys)) =
              xs.reverse ++ [m] ++ ys := by
            rw [← evalWordZn_evalSylZn_eq_redListZn n hall1]
            have hev : evalSylZn n ((x :: xs).reverse ++ (y :: ys)) =
                evalSylZn n (xs.reverse ++ [m] ++ ys) := by
              rw [List.reverse_cons, evalSylZn_append, evalSylZn_append, evalSylZn_append,
                evalSylZn_append]
              simp only [evalSylZn, mul_one]
              rcases x with ⟨bx, ex⟩
              rcases y with ⟨by_, ey⟩
              dsimp only at hxy; subst hxy
              have hmul := sylPermTotal_mul_same_bool n bx hx_v hy_v
              rw [if_neg hsum0] at hmul
              calc (evalSylZn n xs.reverse * sylPermTotal n (bx, ex)) *
                    (sylPermTotal n (bx, ey) * evalSylZn n ys)
                  = evalSylZn n xs.reverse *
                      (sylPermTotal n (bx, ex) * sylPermTotal n (bx, ey)) *
                      evalSylZn n ys := by group
                _ = _ := by rw [hmul]
            rw [hev, evalWordZn_evalSylZn n hm_red]
          exact ⟨xs.reverse ++ [x], [], y :: ys, rfl, hX_full, hY, rfl,
            by simp [revInvZn], Or.inr ⟨xs.reverse, ys, x, y, m, rfl, rfl, hxy, hsum0,
              hm_v, rfl, hred_eq, hm_red⟩⟩
      · have hcat_red : isRedZn n ((x :: xs).reverse ++ (y :: ys)) = true := by
          rw [List.reverse_cons, isRedZn_append_iff, List.getLast?_concat]
          simp [hX_full, hY, bne_iff_ne, hxy]
        exact ⟨(x :: xs).reverse, [], y :: ys, rfl, isRedZn_reverse_local n hX, hY, rfl,
          by simp [revInvZn], Or.inl ⟨redListZn_of_isRedZn n hcat_red, hcat_red⟩⟩

private theorem cancelSeamZn_spec {n : ℕ} (hn : 1 ≤ n) {X Y : List SylZn}
    (hX : isRedZn n X = true) (hY : isRedZn n Y = true) :
    ∃ (X_keep D_Y Y_keep : List SylZn),
      isRedZn n D_Y = true ∧
      isRedZn n X_keep = true ∧
      isRedZn n Y_keep = true ∧
      Y = D_Y ++ Y_keep ∧
      X = X_keep ++ revInvZn n D_Y ∧
      ((redListZn n (X ++ Y) = X_keep ++ Y_keep ∧
        isRedZn n (X_keep ++ Y_keep) = true) ∨
       ∃ (X_base Y_base : List SylZn) (x y m : SylZn),
         X_keep = X_base ++ [x] ∧ Y_keep = y :: Y_base ∧
         x.1 = y.1 ∧ (x.2 + y.2) % modLim n x.1 ≠ 0 ∧
         validSyl n m = true ∧ m.1 = x.1 ∧
         redListZn n (X ++ Y) = X_base ++ [m] ++ Y_base ∧
         isRedZn n (X_base ++ [m] ++ Y_base) = true) := by
  have hXr : isRedZn n X.reverse = true := isRedZn_reverse_local n hX
  have h := cancelSeamZn_aux hn X.reverse Y hXr hY
  rwa [List.reverse_reverse] at h

private theorem cycRedZn_conj_cancel_prefix (n : ℕ) :
    ∀ (D : List SylZn) (W : List SylZn),
      D.all (validSyl n) = true →
      cycRedZn n ((D ++ W) ++ revInvZn n D) = cycRedZn n W
  | [], W, _ => by simp [revInvZn]
  | d :: ds, W, hD => by
      simp only [List.all_cons, Bool.and_eq_true] at hD
      have hd_v : validSyl n d = true := hD.1
      have hds_v : ds.all (validSyl n) = true := hD.2
      have hrev : revInvZn n (d :: ds) = revInvZn n ds ++ [invSylZn n d] := by simp [revInvZn]
      have hshape : ((d :: ds) ++ W) ++ revInvZn n (d :: ds) =
          d :: (((ds ++ W) ++ revInvZn n ds) ++ [invSylZn n d]) := by
        rw [hrev]; simp [List.append_assoc]
      have hstep : cycStepZn n (d :: (((ds ++ W) ++ revInvZn n ds) ++ [invSylZn n d])) =
          some ((ds ++ W) ++ revInvZn n ds) := by
        rw [cycStepZn_snoc]
        rcases d with ⟨bd, ed⟩
        have hvd : 1 ≤ ed ∧ ed < modLim n bd := of_decide_eq_true hd_v
        have hsum : ((modLim n bd - ed) + ed) % modLim n bd = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simp [invSylZn, hsum]
      rw [hshape, cycRedZn_step_some n hstep]
      exact cycRedZn_conj_cancel_prefix n ds W hds_v

private theorem cycRedZn_of_ends_ne (n : ℕ) {L : List SylZn}
    (h1 : (L.headD (false, 0)).1 ≠ (L.getLastD (false, 0)).1) :
    cycRedZn n L = L := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · rfl
  · exact absurd rfl h1
  · have hsp : s₂ :: tl = (s₂ :: tl).dropLast ++ [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] :=
      (List.dropLast_append_getLast (List.cons_ne_nil s₂ tl)).symm
    have hlt_eq : ((s₁ :: s₂ :: tl).getLastD (false, 0)) =
        (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl) := by
      have hcat : s₁ :: s₂ :: tl = (s₁ :: (s₂ :: tl).dropLast) ++
          [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] := by
        simp [← hsp]
      rw [hcat, getLastD_concat]
    simp only [List.headD_cons, hlt_eq] at h1
    apply cycRedZn_step_none
    rw [hsp, cycStepZn_snoc, if_neg h1]

private def znMeasure {n : ℕ} (F₁ F₂ F₃ : Equiv.Perm (RedZn n)) : ℕ :=
  let a := (evalWordZn F₁).length
  let b := (evalWordZn F₂).length
  let c := (evalWordZn F₃).length
  4 * (a + b + c + 1) ^ 3 + (a ^ 2 + b ^ 2 + c ^ 2)

private theorem znMeasure_lt_of_psi {n : ℕ} {F₁' F₂' F₃' F₁ F₂ F₃ : Equiv.Perm (RedZn n)}
    (h : (evalWordZn F₁').length + (evalWordZn F₂').length + (evalWordZn F₃').length <
         (evalWordZn F₁).length + (evalWordZn F₂).length + (evalWordZn F₃).length) :
    znMeasure F₁' F₂' F₃' < znMeasure F₁ F₂ F₃ := by
  dsimp only [znMeasure]
  set a := (evalWordZn F₁').length
  set b := (evalWordZn F₂').length
  set c := (evalWordZn F₃').length
  set s' := a + b + c
  set s := (evalWordZn F₁).length + (evalWordZn F₂).length + (evalWordZn F₃).length
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 ≤ s' ^ 2 := by
    have hid : s' ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) + (2 * a * b + 2 * a * c + 2 * b * c) := by
      dsimp [s']; ring
    omega
  have hds : s = s' + 1 + (s - (s' + 1)) := by omega
  have hpow : 4 * (s' + 1) ^ 3 + s' ^ 2 < 4 * (s + 1) ^ 3 := by
    rw [hds]
    generalize s - (s' + 1) = d
    have hid : 4 * (s' + 1 + d + 1) ^ 3 =
        4 * (s' + 1) ^ 3 + s' ^ 2 +
          (11 * s' ^ 2 + 36 * s' + 28 +
            (12 * (s' + 2) ^ 2 * d + 12 * (s' + 2) * d ^ 2 + 4 * d ^ 3)) := by ring
    omega
  omega

private theorem znMeasure_lt_of_phi {n : ℕ} {F₁' F₂' F₃' F₁ F₂ F₃ : Equiv.Perm (RedZn n)}
    (hpsi : (evalWordZn F₁').length + (evalWordZn F₂').length + (evalWordZn F₃').length =
            (evalWordZn F₁).length + (evalWordZn F₂).length + (evalWordZn F₃).length)
    (hphi : (evalWordZn F₁').length ^ 2 + (evalWordZn F₂').length ^ 2 +
              (evalWordZn F₃').length ^ 2 <
            (evalWordZn F₁).length ^ 2 + (evalWordZn F₂).length ^ 2 +
              (evalWordZn F₃).length ^ 2) :
    znMeasure F₁' F₂' F₃' < znMeasure F₁ F₂ F₃ := by
  dsimp only [znMeasure]
  rw [hpsi]
  omega

private theorem znMeasure_rot {n : ℕ} (F₁ F₂ F₃ : Equiv.Perm (RedZn n)) :
    znMeasure F₂ F₃ F₁ = znMeasure F₁ F₂ F₃ := by
  dsimp only [znMeasure]; ring

def ZnObstructionOrCore (n : ℕ) (W : Equiv.Perm (RedZn n)) : Prop :=
  (cycRedZn n (evalWordZn W) ≠ [] ∧ hasBadSyl n (cycRedZn n (evalWordZn W)) = true) ∨
  ∃ (G₁ G₂ G₃ : List SylZn) (i₁ i₂ i₃ : Fin 12),
    isRedZn n G₁ = true ∧ G₁.length ≤ 1 ∧
    isRedZn n G₂ = true ∧ G₂.length ≤ 1 ∧
    isRedZn n G₃ = true ∧ G₃.length ≤ 1 ∧
    let F₁' := evalSylZn n G₁ * evalSylZn n (rotRZn n i₁) * (evalSylZn n G₁)⁻¹
    let F₂' := evalSylZn n G₂ * evalSylZn n (rotRZn n i₂) * (evalSylZn n G₂)⁻¹
    let F₃' := evalSylZn n G₃ * evalSylZn n (rotRZn n i₃) * (evalSylZn n G₃)⁻¹
    IsRotEqv (cycRedZn n (evalWordZn W)) (cycRedZn n (evalWordZn (F₁' * F₂' * F₃')))

private theorem ZnObstructionOrCore.of_isRotEqv {n : ℕ} {W₁ W₂ : Equiv.Perm (RedZn n)}
    (hrot : IsRotEqv (cycRedZn n (evalWordZn W₁)) (cycRedZn n (evalWordZn W₂)))
    (h2 : ZnObstructionOrCore n W₂) :
    ZnObstructionOrCore n W₁ := by
  rcases h2 with ⟨hne, hbad⟩ | ⟨G₁, G₂, G₃, i₁, i₂, i₃, hr1, hl1, hr2, hl2, hr3, hl3, hr_eq⟩
  · left
    refine ⟨?_, ?_⟩
    · intro hnil
      have hlen := isRotEqv_length hrot
      rw [hnil, List.length_nil] at hlen
      exact hne (List.eq_nil_of_length_eq_zero hlen.symm)
    · rw [hasBadSyl_of_isRotEqv n hrot]
      exact hbad
  · right
    exact ⟨G₁, G₂, G₃, i₁, i₂, i₃, hr1, hl1, hr2, hl2, hr3, hl3,
      Relation.EqvGen.trans _ _ _ hrot hr_eq⟩

private theorem ZnObstructionOrCore.of_conj {n : ℕ} (hn : 2 ≤ n)
    {g W : Equiv.Perm (RedZn n)} (hg : g ∈ HZn n) (hW : W ∈ HZn n)
    (h : ZnObstructionOrCore n (g * W * g⁻¹)) :
    ZnObstructionOrCore n W :=
  h.of_isRotEqv (Relation.EqvGen.symm _ _ (isRotEqv_cycRedZn_conj_HZn hn hg hW))

private theorem ZnObstructionOrCore.of_rot {n : ℕ} (hn : 2 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm (RedZn n)}
    (h1 : F₁ ∈ HZn n) (h2 : F₂ ∈ HZn n) (h3 : F₃ ∈ HZn n)
    (h : ZnObstructionOrCore n (F₂ * F₃ * F₁)) :
    ZnObstructionOrCore n (F₁ * F₂ * F₃) := by
  have heq : F₂ * F₃ * F₁ = F₁⁻¹ * (F₁ * F₂ * F₃) * (F₁⁻¹)⁻¹ := by group
  rw [heq] at h
  exact h.of_conj hn ((HZn n).inv_mem h1) ((HZn n).mul_mem ((HZn n).mul_mem h1 h2) h3)

private theorem zn_two_same_one_diff {n : ℕ} (hn : 3 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm (RedZn n)}
    {C₁ C₂ C₃ : List SylZn} {i₁ i₂ i₃ : Fin 12}
    (hC₁ : isRedZn n C₁ = true) (hm₁ : InnerMinZn n C₁ i₁) (hne₁ : C₁ ≠ [])
    (hF₁ : F₁ = evalSylZn n C₁ * evalSylZn n (rotRZn n i₁) * (evalSylZn n C₁)⁻¹)
    (hC₂ : isRedZn n C₂ = true) (hm₂ : InnerMinZn n C₂ i₂) (hne₂ : C₂ ≠ [])
    (hF₂ : F₂ = evalSylZn n C₂ * evalSylZn n (rotRZn n i₂) * (evalSylZn n C₂)⁻¹)
    (hC₃ : isRedZn n C₃ = true) (hm₃ : InnerMinZn n C₃ i₃) (hne₃ : C₃ ≠ [])
    (hF₃ : F₃ = evalSylZn n C₃ * evalSylZn n (rotRZn n i₃) * (evalSylZn n C₃)⁻¹)
    (h12 : (C₁.headD (false, 0)).1 = (C₂.headD (false, 0)).1)
    (h13 : (C₁.headD (false, 0)).1 ≠ (C₃.headD (false, 0)).1)
    (ih : ∀ G₁ G₂ G₃, IsRConjZn n G₁ → IsRConjZn n G₂ → IsRConjZn n G₃ →
      znMeasure G₁ G₂ G₃ < znMeasure F₁ F₂ F₃ → ZnObstructionOrCore n (G₁ * G₂ * G₃)) :
    ZnObstructionOrCore n (F₁ * F₂ * F₃) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hrc₁ : IsRConjZn n F₁ := ⟨C₁, i₁, hC₁, hF₁⟩
  have hrc₂ : IsRConjZn n F₂ := ⟨C₂, i₂, hC₂, hF₂⟩
  have hrc₃ : IsRConjZn n F₃ := ⟨C₃, i₃, hC₃, hF₃⟩
  let L₁ := evalWordZn F₁
  let L₂ := evalWordZn F₂
  let L₃ := evalWordZn F₃
  have hnf₁ := (innerMinZn_normal_form hn hC₁ hm₁).2 hne₁
  have hnf₂ := (innerMinZn_normal_form hn hC₂ hm₂).2 hne₂
  have hnf₃ := (innerMinZn_normal_form hn hC₃ hm₃).2 hne₃
  rw [← hF₁] at hnf₁; rw [← hF₂] at hnf₂; rw [← hF₃] at hnf₃
  let b := (C₁.headD (false, 0)).1
  have hL₁_hd : (L₁.headD (false, 0)).1 = b := hnf₁.2.1
  have hL₁_lt : (L₁.getLastD (false, 0)).1 = b := hnf₁.2.2.1
  have hL₂_hd : (L₂.headD (false, 0)).1 = b := hnf₂.2.1.trans h12.symm
  have hL₂_lt : (L₂.getLastD (false, 0)).1 = b := hnf₂.2.2.1.trans h12.symm
  have hL₃_hd : (L₃.headD (false, 0)).1 ≠ b := fun h => h13 (hnf₃.2.1.symm.trans h).symm
  have hL₃_lt : (L₃.getLastD (false, 0)).1 ≠ b := fun h => h13 (hnf₃.2.2.1.symm.trans h).symm
  obtain ⟨P₃, S₃, w₁, w₂, w₃, w₄, w₅, hL₃_sp, _, _, hbw₃, _, _⟩ := hnf₃.2.2.2.2
  have hL₃_bad : hasBadSyl n L₃ = true := by
    change hasBadSyl n (evalWordZn F₃) = true
    rw [hL₃_sp, show P₃ ++ [w₁, w₂, w₃, w₄, w₅] ++ S₃ =
      P₃ ++ [w₁, w₂, w₃, w₄] ++ ([w₅] ++ S₃) by simp [List.append_assoc]]
    exact hasBadSyl_true_of_infix n P₃ [w₁, w₂, w₃, w₄] ([w₅] ++ S₃) hbw₃
  have hL₃_ne : L₃ ≠ [] := List.ne_nil_of_length_pos (by dsimp [L₃]; rw [hnf₃.1]; omega)
  have hR₁₂_eq : evalWordZn (F₁ * F₂) = redListZn n (L₁ ++ L₂) := by
    have hev : F₁ * F₂ = evalSylZn n (L₁ ++ L₂) := by
      rw [evalSylZn_append, evalSylZn_evalWordZn n hrc₁.mem_HZn,
        evalSylZn_evalWordZn n hrc₂.mem_HZn]
    have hval : (L₁ ++ L₂).all (validSyl n) = true := by
      rw [List.all_append, isRedZn_all_valid n (evalWordZn_isRedZn F₁),
        isRedZn_all_valid n (evalWordZn_isRedZn F₂)]; rfl
    rw [hev, evalWordZn_evalSylZn_eq_redListZn n hval]
  obtain ⟨Xk, DY, Yk, _, hXk_red, hYk_red, hL₂_sp, hL₁_sp, hseam⟩ :=
    cancelSeamZn_spec hn1 (evalWordZn_isRedZn F₁) (evalWordZn_isRedZn F₂)
  change L₂ = DY ++ Yk at hL₂_sp
  change L₁ = Xk ++ revInvZn n DY at hL₁_sp
  rcases hseam with ⟨hred_12, hcat_red⟩ | ⟨Xb, Yb, x, y, m, hXk_eq, hYk_eq, hxy_b, _, _, hm_b, hred_12, hcat_red⟩
  · by_cases hXk_nil : Xk = []
    · subst hXk_nil
      by_cases hYk_nil : Yk = []
      · -- `F₁ * F₂ = 1`!
        subst hYk_nil
        have h12_one : F₁ * F₂ = 1 := by
          have hw0 : evalWordZn (F₁ * F₂) = [] := by rw [hR₁₂_eq, hred_12]; rfl
          rw [← evalSylZn_evalWordZn n ((HZn n).mul_mem hrc₁.mem_HZn hrc₂.mem_HZn), hw0]
          rfl
        rw [h12_one, one_mul]
        left
        have hcyc₃ : cycRedZn n (evalWordZn F₃) ≠ [] ∧
            hasBadSyl n (cycRedZn n (evalWordZn F₃)) = true := by
          rw [hF₃]
          have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (evalSylZn_mem_HZn n C₃)
            (evalSylZn_mem_HZn n (rotRZn n i₃))
          obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, hsh, hr_r, _, ha05, _, _, _, _, hb_m, _, _⟩ :=
            rotRZn_props hn i₃
          have hc_r : cycRedZn n (evalWordZn (evalSylZn n (rotRZn n i₃))) = rotRZn n i₃ := by
            rw [evalWordZn_evalSylZn n hr_r]
            apply cycRedZn_step_none
            rw [hsh]; change cycStepZn n (a₀ :: ([a₁, a₂, a₃, a₄] ++ [a₅])) = none
            rw [cycStepZn_snoc, if_neg ha05]
          rw [hc_r] at hrot
          refine ⟨?_, ?_⟩
          · intro hnil
            have hl := isRotEqv_length hrot
            rw [hnil, hsh] at hl; simp at hl
          · rw [hasBadSyl_of_isRotEqv n hrot, hsh]
            simpa using hasBadSyl_true_of_infix n [a₀] [a₁, a₂, a₃, a₄] [a₅] hb_m
        exact hcyc₃
      · -- `Xk = []`, `Yk ≠ []`: Hurwitz slide `(F₁ * F₂ * F₁⁻¹, F₁, F₃)` shrinks `Ψ`!
        have hF12_ev : F₁ * F₂ = evalSylZn n Yk := by
          rw [← evalSylZn_evalWordZn n ((HZn n).mul_mem hrc₁.mem_HZn hrc₂.mem_HZn),
            hR₁₂_eq, hred_12, List.nil_append]
        have hL₁_len : L₁.length = DY.length := by
          rw [hL₁_sp, List.nil_append, revInvZn_length]
        have hL₂_len : L₂.length = DY.length + Yk.length := by
          rw [hL₂_sp, List.length_append]
        have hYk_lt : (Yk.getLastD (false, 0)).1 = b := by
          rw [← getLastD_append_of_ne_nil (false, 0) DY Yk hYk_nil, ← hL₂_sp]
          exact hL₂_lt
        have hrevL₁_ne : revInvZn n L₁ ≠ [] := by
          intro h0
          have hl := congrArg List.length h0
          rw [revInvZn_length] at hl
          dsimp [L₁] at hl; rw [hnf₁.1] at hl; omega
        have hrevL₁_hd : ((revInvZn n L₁).headD (true, 0)).1 = b := by
          have hne_L₁ : L₁ ≠ [] := List.ne_nil_of_length_pos (by dsimp [L₁]; rw [hnf₁.1]; omega)
          obtain ⟨Li, l_last, _, hLi_eq⟩ := splitSnoc_spec L₁ hne_L₁
          have hll : l_last.1 = b := by
            rw [hLi_eq, getLastD_concat] at hL₁_lt; exact hL₁_lt
          rw [hLi_eq, revInvZn_append]; simp [revInvZn, invSylZn_fst, hll]
        let G₁ := F₁ * F₂ * F₁⁻¹
        have hG₁_ev : G₁ = evalSylZn n (Yk ++ revInvZn n L₁) := by
          dsimp [G₁]
          rw [hF12_ev, evalSylZn_append, evalSylZn_revInvZn hn1 L₁,
            evalSylZn_evalWordZn n hrc₁.mem_HZn]
        have hall_g1 : (Yk ++ revInvZn n L₁).all (validSyl n) = true := by
          rw [List.all_append, isRedZn_all_valid n hYk_red,
            isRedZn_all_valid n (isRedZn_revInvZn n (evalWordZn_isRedZn F₁))]; rfl
        have hG₁_len : (evalWordZn G₁).length ≤ L₂.length - 1 := by
          rw [hG₁_ev, evalWordZn_evalSylZn_eq_redListZn n hall_g1]
          have hb1 := redListZn_append_merge_len_le n hYk_nil hrevL₁_ne
            (isRedZn_all_valid n hYk_red)
            (isRedZn_all_valid n (isRedZn_revInvZn n (evalWordZn_isRedZn F₁)))
            (by rw [hYk_lt, hrevL₁_hd])
          rw [revInvZn_length] at hb1
          omega
        have hprod_eq : G₁ * F₁ * F₃ = F₁ * F₂ * F₃ := by dsimp [G₁]; group
        rw [← hprod_eq]
        exact ih G₁ F₁ F₃ (hrc₂.conj hrc₁.mem_HZn) hrc₁ hrc₃
          (znMeasure_lt_of_psi (by dsimp [L₁, L₂, L₃] at hG₁_len ⊢; omega))
    · by_cases hYk_nil : Yk = []
      · -- `Yk = []`, `Xk ≠ []`: Hurwitz slide `(F₂, F₂⁻¹ * F₁ * F₂, F₃)` shrinks `Ψ`!
        subst hYk_nil
        have hF12_ev : F₁ * F₂ = evalSylZn n Xk := by
          rw [← evalSylZn_evalWordZn n ((HZn n).mul_mem hrc₁.mem_HZn hrc₂.mem_HZn),
            hR₁₂_eq, hred_12, List.append_nil]
        have hL₂_len : L₂.length = DY.length := by rw [hL₂_sp, List.append_nil]
        have hL₁_len : L₁.length = Xk.length + DY.length := by
          rw [hL₁_sp, List.length_append, revInvZn_length]
        have hXk_hd : (Xk.headD (true, 0)).1 = b := by
          rcases Xk with _ | ⟨x₀, _⟩
          · exact absurd rfl hXk_nil
          · rw [hL₁_sp] at hL₁_hd; exact hL₁_hd
        have hrevL₂_ne : revInvZn n L₂ ≠ [] := by
          intro h0; have hl := congrArg List.length h0
          rw [revInvZn_length] at hl; dsimp [L₂] at hl; rw [hnf₂.1] at hl; omega
        have hrevL₂_lt : ((revInvZn n L₂).getLastD (false, 0)).1 = b := by
          have hne_L₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by dsimp [L₂]; rw [hnf₂.1]; omega)
          rcases hL2c : L₂ with _ | ⟨y₀, ytl⟩
          · exact absurd hL2c hne_L₂
          · have hy0 : y₀.1 = b := by rw [hL2c] at hL₂_hd; exact hL₂_hd
            have hrev : revInvZn n (y₀ :: ytl) = revInvZn n ytl ++ [invSylZn n y₀] := by
              simp [revInvZn]
            rw [hrev, getLastD_concat, invSylZn_fst, hy0]
        let G₂ := F₂⁻¹ * F₁ * F₂
        have hG₂_ev : G₂ = evalSylZn n (revInvZn n L₂ ++ Xk) := by
          dsimp [G₂]
          rw [mul_assoc, hF12_ev, evalSylZn_append, evalSylZn_revInvZn hn1 L₂,
            evalSylZn_evalWordZn n hrc₂.mem_HZn]
        have hall_g2 : (revInvZn n L₂ ++ Xk).all (validSyl n) = true := by
          rw [List.all_append, isRedZn_all_valid n (isRedZn_revInvZn n (evalWordZn_isRedZn F₂)),
            isRedZn_all_valid n hXk_red]; rfl
        have hG₂_len : (evalWordZn G₂).length ≤ L₁.length - 1 := by
          rw [hG₂_ev, evalWordZn_evalSylZn_eq_redListZn n hall_g2]
          have hb2 := redListZn_append_merge_len_le n hrevL₂_ne hXk_nil
            (isRedZn_all_valid n (isRedZn_revInvZn n (evalWordZn_isRedZn F₂)))
            (isRedZn_all_valid n hXk_red)
            (by rw [hrevL₂_lt, hXk_hd])
          rw [revInvZn_length] at hb2
          omega
        have hprod_eq : F₂ * G₂ * F₃ = F₁ * F₂ * F₃ := by dsimp [G₂]; group
        rw [← hprod_eq]
        exact ih F₂ G₂ F₃ hrc₂ (hrc₁.conj ((HZn n).inv_mem hrc₂.mem_HZn)) hrc₃
          (znMeasure_lt_of_psi (by dsimp [L₁, L₂, L₃] at hG₂_len ⊢; omega))
      · -- Both `Xk ≠ []` and `Yk ≠ []`: `(Xk ++ Yk) ++ L₃` is already cyclically reduced!
        let R₁₂ := Xk ++ Yk
        have hR_ne : R₁₂ ≠ [] := by simp [R₁₂, hXk_nil]
        have hR_hd : (R₁₂.headD (false, 0)).1 = b := by
          dsimp [R₁₂]; rw [headD_append_of_ne_nil _ Yk hXk_nil]
          rw [hL₁_sp, headD_append_of_ne_nil _ _ hXk_nil] at hL₁_hd
          exact hL₁_hd
        have hR_lt : (R₁₂.getLastD (false, 0)).1 = b := by
          dsimp [R₁₂]; rw [getLastD_append_of_ne_nil _ Xk Yk hYk_nil]
          rw [hL₂_sp, getLastD_append_of_ne_nil _ DY Yk hYk_nil] at hL₂_lt
          exact hL₂_lt
        have hRL₃_red : isRedZn n (R₁₂ ++ L₃) = true := by
          rw [isRedZn_append_iff]
          obtain ⟨Ri, r_last, _, hRi_eq⟩ := splitSnoc_spec R₁₂ hR_ne
          rcases hL3c : L₃ with _ | ⟨l₀, ltl⟩
          · exact absurd hL3c hL₃_ne
          · have hrl_b : r_last.1 = b := by rw [hRi_eq, getLastD_concat] at hR_lt; exact hR_lt
            have hl0_nb : l₀.1 ≠ b := by rw [hL3c] at hL₃_hd; exact hL₃_hd
            have hgl : R₁₂.getLast? = some r_last := by rw [hRi_eq, List.getLast?_concat]
            have hL3_red : isRedZn n (l₀ :: ltl) = true := by
              rw [← hL3c]; exact evalWordZn_isRedZn F₃
            have hR_red : isRedZn n R₁₂ = true := hcat_red
            rw [hR_red, hL3_red, hgl]
            simp [bne_iff_ne, hrl_b, hl0_nb.symm]
        have hW_ev : evalWordZn (F₁ * F₂ * F₃) = R₁₂ ++ L₃ := by
          have hev : F₁ * F₂ * F₃ = evalSylZn n (R₁₂ ++ L₃) := by
            rw [evalSylZn_append]
            have h12_ev : F₁ * F₂ = evalSylZn n R₁₂ := by
              rw [← evalSylZn_evalWordZn n ((HZn n).mul_mem hrc₁.mem_HZn hrc₂.mem_HZn),
                hR₁₂_eq, hred_12]
            rw [h12_ev, evalSylZn_evalWordZn n hrc₃.mem_HZn]
          rw [hev, evalWordZn_evalSylZn n hRL₃_red]
        have hcyc_eq : cycRedZn n (R₁₂ ++ L₃) = R₁₂ ++ L₃ := by
          apply cycRedZn_of_ends_ne
          rw [headD_append_of_ne_nil _ L₃ hR_ne, getLastD_append_of_ne_nil _ R₁₂ L₃ hL₃_ne, hR_hd]
          exact hL₃_lt.symm
        left
        rw [hW_ev, hcyc_eq]
        exact ⟨by simp [hL₃_ne], by rw [hasBadSyl_append, hL₃_bad, Bool.or_true]⟩
  · -- Merged seam `R₁₂ = Xb ++ [m] ++ Yb` (`R₁₂` starts and ends with `.1 = b`!):
    let R₁₂ := Xb ++ [m] ++ Yb
    have hR_ne : R₁₂ ≠ [] := by simp [R₁₂]
    have hR_hd : (R₁₂.headD (false, 0)).1 = b := by
      rcases Xb with _ | ⟨x₀, xtl⟩
      · dsimp [R₁₂]
        have hx1 : (L₁.headD (false, 0)).1 = x.1 := by rw [hL₁_sp, hXk_eq]; rfl
        rw [hm_b, ← hx1, hL₁_hd]
      · dsimp [R₁₂]
        have hx0 : (L₁.headD (false, 0)).1 = x₀.1 := by rw [hL₁_sp, hXk_eq]; rfl
        rw [← hx0, hL₁_hd]
    have hR_lt : (R₁₂.getLastD (false, 0)).1 = b := by
      by_cases hYb : Yb = []
      · subst hYb
        have hcat_m : R₁₂ = Xb ++ [m] := by simp [R₁₂]
        rw [hcat_m, getLastD_concat, hm_b, hxy_b]
        have hy_lt : (L₂.getLastD (false, 0)).1 = y.1 := by
          rw [hL₂_sp, hYk_eq]; exact congrArg Prod.fst (getLastD_concat (false, 0) y DY)
        rw [← hy_lt, hL₂_lt]
      · dsimp [R₁₂]
        rw [getLastD_append_of_ne_nil _ (Xb ++ [m]) Yb hYb]
        have hyb_lt : (L₂.getLastD (false, 0)).1 = (Yb.getLastD (false, 0)).1 := by
          rw [hL₂_sp, hYk_eq, show DY ++ (y :: Yb) = (DY ++ [y]) ++ Yb by simp [List.append_assoc],
            getLastD_append_of_ne_nil _ (DY ++ [y]) Yb hYb]
        rw [← hyb_lt, hL₂_lt]
    have hRL₃_red : isRedZn n (R₁₂ ++ L₃) = true := by
      rw [isRedZn_append_iff]
      obtain ⟨Ri, r_last, _, hRi_eq⟩ := splitSnoc_spec R₁₂ hR_ne
      rcases hL3c : L₃ with _ | ⟨l₀, ltl⟩
      · exact absurd hL3c hL₃_ne
      · have hrl_b : r_last.1 = b := by rw [hRi_eq, getLastD_concat] at hR_lt; exact hR_lt
        have hl0_nb : l₀.1 ≠ b := by rw [hL3c] at hL₃_hd; exact hL₃_hd
        have hgl : R₁₂.getLast? = some r_last := by rw [hRi_eq, List.getLast?_concat]
        have hL3_red : isRedZn n (l₀ :: ltl) = true := by
          rw [← hL3c]; exact evalWordZn_isRedZn F₃
        have hR_red : isRedZn n R₁₂ = true := hcat_red
        rw [hR_red, hL3_red, hgl]
        simp [bne_iff_ne, hrl_b, hl0_nb.symm]
    have hW_ev : evalWordZn (F₁ * F₂ * F₃) = R₁₂ ++ L₃ := by
      have hev : F₁ * F₂ * F₃ = evalSylZn n (R₁₂ ++ L₃) := by
        rw [evalSylZn_append]
        have h12_ev : F₁ * F₂ = evalSylZn n R₁₂ := by
          rw [← evalSylZn_evalWordZn n ((HZn n).mul_mem hrc₁.mem_HZn hrc₂.mem_HZn),
            hR₁₂_eq, hred_12]
        rw [h12_ev, evalSylZn_evalWordZn n hrc₃.mem_HZn]
      rw [hev, evalWordZn_evalSylZn n hRL₃_red]
    have hcyc_eq : cycRedZn n (R₁₂ ++ L₃) = R₁₂ ++ L₃ := by
      apply cycRedZn_of_ends_ne
      rw [headD_append_of_ne_nil _ L₃ hR_ne, getLastD_append_of_ne_nil _ R₁₂ L₃ hL₃_ne, hR_hd]
      exact hL₃_lt.symm
    left
    rw [hW_ev, hcyc_eq]
    exact ⟨by simp [hL₃_ne], by rw [hasBadSyl_append, hL₃_bad, Bool.or_true]⟩

private theorem zn_zero_coat_bridge {n : ℕ} (hn : 3 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm (RedZn n)}
    {C₂ C₃ : List SylZn} {i₁ i₂ i₃ : Fin 12}
    (hF₁ : F₁ = evalSylZn n [] * evalSylZn n (rotRZn n i₁) * (evalSylZn n [])⁻¹)
    (hC₂ : isRedZn n C₂ = true) (hm₂ : InnerMinZn n C₂ i₂) (hne₂ : C₂ ≠ [])
    (hF₂ : F₂ = evalSylZn n C₂ * evalSylZn n (rotRZn n i₂) * (evalSylZn n C₂)⁻¹)
    (hC₃ : isRedZn n C₃ = true) (hm₃ : InnerMinZn n C₃ i₃) (hne₃ : C₃ ≠ [])
    (hF₃ : F₃ = evalSylZn n C₃ * evalSylZn n (rotRZn n i₃) * (evalSylZn n C₃)⁻¹)
    (hsum_ge3 : 3 ≤ C₂.length + C₃.length)
    (h23 : (C₂.headD (false, 0)).1 ≠ (C₃.headD (false, 0)).1)
    (ih : ∀ G₁ G₂ G₃, IsRConjZn n G₁ → IsRConjZn n G₂ → IsRConjZn n G₃ →
      znMeasure G₁ G₂ G₃ < znMeasure F₁ F₂ F₃ → ZnObstructionOrCore n (G₁ * G₂ * G₃)) :
    ZnObstructionOrCore n (F₁ * F₂ * F₃) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hrc₁ : IsRConjZn n F₁ := ⟨[], i₁, rfl, hF₁⟩
  have hrc₂ : IsRConjZn n F₂ := ⟨C₂, i₂, hC₂, hF₂⟩
  have hrc₃ : IsRConjZn n F₃ := ⟨C₃, i₃, hC₃, hF₃⟩
  let L₁ := evalWordZn F₁
  let L₂ := evalWordZn F₂
  let L₃ := evalWordZn F₃
  have hnf₁ := (innerMinZn_normal_form hn (C := []) (idx := i₁) rfl (fun _ _ h => by simp at h)).1 rfl
  have hnf₂ := (innerMinZn_normal_form hn hC₂ hm₂).2 hne₂
  have hnf₃ := (innerMinZn_normal_form hn hC₃ hm₃).2 hne₃
  rw [← hF₁] at hnf₁; rw [← hF₂] at hnf₂; rw [← hF₃] at hnf₃
  have hL₁_eq_rot : L₁ = rotRZn n i₁ := hnf₁.1
  have hL₁_len : L₁.length = 6 := hnf₁.2
  have hL₂_len : L₂.length = 2 * C₂.length + 5 := hnf₂.1
  have hL₃_len : L₃.length = 2 * C₃.length + 5 := hnf₃.1
  have hc₂_pos : 1 ≤ C₂.length := List.length_pos_iff.mpr hne₂
  have hc₃_pos : 1 ≤ C₃.length := List.length_pos_iff.mpr hne₃
  let b₂ := (C₂.headD (false, 0)).1
  let b₃ := (C₃.headD (false, 0)).1
  have hb₂₃ : b₂ ≠ b₃ := h23
  have hL₂_hd : (L₂.headD (false, 0)).1 = b₂ := hnf₂.2.1
  have hL₂_lt : (L₂.getLastD (false, 0)).1 = b₂ := hnf₂.2.2.1
  have hL₃_hd : (L₃.headD (false, 0)).1 = b₃ := hnf₃.2.1
  have hL₃_lt : (L₃.getLastD (false, 0)).1 = b₃ := hnf₃.2.2.1
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, hrot₁_sh, hrot₁_red, _, ha05, _, _, _, _, _, _, _⟩ :=
    rotRZn_props hn i₁
  have hL₁_sh : L₁ = [a₀, a₁, a₂, a₃, a₄, a₅] := hL₁_eq_rot.trans hrot₁_sh
  have hL₂₃_red : isRedZn n (L₂ ++ L₃) = true := by
    rw [isRedZn_append_iff]
    have hneL₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hneL₃ : L₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨L₂i, l₂_last, _, hL₂i_eq⟩ := splitSnoc_spec L₂ hneL₂
    rcases hL3c : L₃ with _ | ⟨l₃_hd, l₃_tl⟩
    · exact absurd hL3c hneL₃
    · have hl2b : l₂_last.1 = b₂ := by rw [hL₂i_eq, getLastD_concat] at hL₂_lt; exact hL₂_lt
      have hl3b : l₃_hd.1 = b₃ := by rw [hL3c] at hL₃_hd; exact hL₃_hd
      have hgl : L₂.getLast? = some l₂_last := by rw [hL₂i_eq, List.getLast?_concat]
      have h2r : isRedZn n L₂ = true := evalWordZn_isRedZn F₂
      have h3r : isRedZn n (l₃_hd :: l₃_tl) = true := by rw [← hL3c]; exact evalWordZn_isRedZn F₃
      rw [h2r, h3r, hgl]
      simp [bne_iff_ne, hl2b, hl3b, hb₂₃]
  obtain ⟨P₂, S₂, u₁, u₂, u₃, u₄, u₅, hL₂_core, hP₂_len, hS₂_len, _, hbw₂_r, _⟩ := hnf₂.2.2.2.2
  obtain ⟨P₃, S₃, v₁, v₂, v₃, v₄, v₅, hL₃_core, hP₃_len, hS₃_len, hbw₃_l, _, _⟩ := hnf₃.2.2.2.2
  by_cases ha0_b2 : a₀.1 = b₂
  · -- Subcase A: `a₀.1 = b₂` and `a₅.1 = b₃` — ZERO cancellation at ALL three seams!
    have ha5_b3 : a₅.1 = b₃ := bool_ne_pair ha05 hb₂₃ ha0_b2
    have h123_red : isRedZn n (L₁ ++ (L₂ ++ L₃)) = true := by
      rw [isRedZn_append_iff]
      have hgl1 : L₁.getLast? = some a₅ := by rw [hL₁_sh]; rfl
      have hneL₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
      rcases hL2c : L₂ with _ | ⟨y₀, ytl⟩
      · exact absurd hL2c hneL₂
      · have hy0 : y₀.1 = b₂ := by rw [hL2c] at hL₂_hd; exact hL₂_hd
        have h1r : isRedZn n L₁ = true := evalWordZn_isRedZn F₁
        have hhd23 : (y₀ :: ytl ++ L₃).head? = some y₀ := rfl
        rw [h1r, show isRedZn n (y₀ :: ytl ++ L₃) = true by rwa [← hL2c], hgl1, hhd23]
        simp [bne_iff_ne, ha5_b3, hy0, hb₂₃.symm]
    have hW_ev : evalWordZn (F₁ * F₂ * F₃) = L₁ ++ (L₂ ++ L₃) := by
      have hev : F₁ * F₂ * F₃ = evalSylZn n (L₁ ++ (L₂ ++ L₃)) := by
        rw [evalSylZn_append, evalSylZn_append, evalSylZn_evalWordZn n hrc₁.mem_HZn,
          evalSylZn_evalWordZn n hrc₂.mem_HZn, evalSylZn_evalWordZn n hrc₃.mem_HZn, mul_assoc]
      rw [hev, evalWordZn_evalSylZn n h123_red]
    have hcyc_eq : cycRedZn n (L₁ ++ (L₂ ++ L₃)) = L₁ ++ (L₂ ++ L₃) := by
      apply cycRedZn_of_ends_ne
      have hne1 : L₁ ≠ [] := by rw [hL₁_sh]; simp
      have hne3 : L₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hne23 : L₂ ++ L₃ ≠ [] := by simp [hne3]
      rw [headD_append_of_ne_nil _ _ hne1, getLastD_append_of_ne_nil _ L₁ _ hne23,
        getLastD_append_of_ne_nil _ L₂ L₃ hne3]
      have h1hd : (L₁.headD (false, 0)).1 = b₂ := by rw [hL₁_sh]; exact ha0_b2
      rw [h1hd, hL₃_lt]; exact hb₂₃
    have hL₃_bad : hasBadSyl n L₃ = true := by
      change hasBadSyl n (evalWordZn F₃) = true
      rw [hL₃_core, show P₃ ++ [v₁, v₂, v₃, v₄, v₅] ++ S₃ =
        P₃ ++ [v₁, v₂, v₃, v₄] ++ ([v₅] ++ S₃) by simp [List.append_assoc]]
      exact hasBadSyl_true_of_infix n P₃ [v₁, v₂, v₃, v₄] ([v₅] ++ S₃) hbw₃_l
    left
    rw [hW_ev, hcyc_eq]
    exact ⟨by rw [hL₁_sh]; simp,
      by rw [hasBadSyl_append, hasBadSyl_append, hL₃_bad, Bool.or_true, Bool.or_true]⟩
  · -- Subcase B: `a₀.1 = b₃` and `a₅.1 = b₂`!
    have ha0_b3 : a₀.1 = b₃ := (bool_three_pigeonhole ha0_b2 hb₂₃).symm
    have ha5_b2 : a₅.1 = b₂ := bool_ne_pair ha05 hb₂₃.symm ha0_b3
    -- Decompose `L₃ · L₁` first (`L₁ = DR ++ L₁_tail`), then `L₁_tail · L₂` (`L₁_tail = Mid₁ ++ DL`)!
    obtain ⟨L₃_keep, DR, L₁_tail, hDR_red, hL₃k_red, hL₁t_red, hL₁_sp1, hL₃_sp1, hseamR⟩ :=
      cancelSeamZn_spec hn1 (evalWordZn_isRedZn F₃) (evalWordZn_isRedZn F₁)
    change L₁ = DR ++ L₁_tail at hL₁_sp1
    change L₃ = L₃_keep ++ revInvZn n DR at hL₃_sp1
    obtain ⟨Mid₁, DL_inv, L₂_keep, hDLi_red, hMid₁_red, hL₂k_red, hL₂_sp1, hL₁t_sp, hseamL⟩ :=
      cancelSeamZn_spec hn1 hL₁t_red (evalWordZn_isRedZn F₂)
    change L₂ = DL_inv ++ L₂_keep at hL₂_sp1
    let DL := revInvZn n DL_inv
    have hDL_len : DL.length = DL_inv.length := revInvZn_length n DL_inv
    have hL₁_sp_all : L₁ = DR ++ Mid₁ ++ DL := by
      rw [hL₁_sp1, hL₁t_sp, List.append_assoc]
    have hsum_len : DR.length + Mid₁.length + DL.length = 6 := by
      have hl := congrArg List.length hL₁_sp_all
      rw [hL₁_len, List.length_append, List.length_append] at hl
      omega
    -- Helper: any split `L₁ = UL_w ++ UR_w` gives a valid Split-Slide triple `(G₃, G₂, G₁)`
    -- with `G₃ = UL⁻¹ F₃ UL`, `G₂ = UR F₂ UR⁻¹`, `G₁ = UR * UL`, and `(evalWordZn G₁).length = 6`!
    have h_slide : ∀ (UL_w UR_w : List SylZn),
        L₁ = UL_w ++ UR_w →
        let UL := evalSylZn n UL_w
        let UR := evalSylZn n UR_w
        let G₃ := UL⁻¹ * F₃ * UL
        let G₂ := UR * F₂ * UR⁻¹
        let G₁ := UR * UL
        IsRConjZn n G₃ ∧ IsRConjZn n G₂ ∧ IsRConjZn n G₁ ∧
        (evalWordZn G₁).length = 6 ∧
        (ZnObstructionOrCore n (G₃ * G₂ * G₁) → ZnObstructionOrCore n (F₁ * F₂ * F₃)) := by
      intro UL_w UR_w hL1_uv UL UR G₃ G₂ G₁
      have hUL_mem : UL ∈ HZn n := evalSylZn_mem_HZn n UL_w
      have hUR_mem : UR ∈ HZn n := evalSylZn_mem_HZn n UR_w
      have hF₁_uv : F₁ = UL * UR := by
        rw [← evalSylZn_evalWordZn n hrc₁.mem_HZn, show evalWordZn F₁ = L₁ from rfl,
          hL1_uv, evalSylZn_append]
      have hG₁_conj : G₁ = UL⁻¹ * F₁ * UL := by dsimp [G₁]; rw [hF₁_uv]; group
      have hG₁_rc : IsRConjZn n G₁ := by rw [hG₁_conj]; exact hrc₁.conj ((HZn n).inv_mem hUL_mem)
      have hG₃_rc : IsRConjZn n G₃ := hrc₃.conj ((HZn n).inv_mem hUL_mem)
      have hG₂_rc : IsRConjZn n G₂ := hrc₂.conj hUR_mem
      have hG₁_len : (evalWordZn G₁).length = 6 := by
        -- `UL_w ++ UR_w = rotRZn n i₁` is cyclically reduced (`ha05`), so `UR_w ++ UL_w = cycIterRot UL_w.length L₁`!
        have hrot_eq : UR_w ++ UL_w = cycIterRot UL_w.length L₁ :=
          (cycIterRot_prefix_len UL_w UR_w).symm.trans (by rw [← hL1_uv])
        have hL₁_none : cycStepZn n L₁ = none := by
          rw [hL₁_sh]; change cycStepZn n (a₀ :: ([a₁, a₂, a₃, a₄] ++ [a₅])) = none
          rw [cycStepZn_snoc, if_neg ha05]
        obtain ⟨hrot_r, _, _⟩ := cycIterRot_preserves_cycRedZn hn1 UL_w.length
          (evalWordZn_isRedZn F₁) hL₁_none
        have hG₁_ev : G₁ = evalSylZn n (UR_w ++ UL_w) := (evalSylZn_append n UR_w UL_w).symm
        rw [hG₁_ev, hrot_eq, evalWordZn_evalSylZn n hrot_r, cycIterRot_length, hL₁_len]
      refine ⟨hG₃_rc, hG₂_rc, hG₁_rc, hG₁_len, ?_⟩
      intro hG_ok
      have hprod_id : G₃ * G₂ * G₁ = UL⁻¹ * (F₃ * F₁ * F₂) * (UL⁻¹)⁻¹ := by
        dsimp [G₃, G₂, G₁]; rw [hF₁_uv]; group
      rw [hprod_id] at hG_ok
      have h312 : ZnObstructionOrCore n (F₃ * F₁ * F₂) :=
        hG_ok.of_conj hn2 ((HZn n).inv_mem hUL_mem)
          ((HZn n).mul_mem ((HZn n).mul_mem hrc₃.mem_HZn hrc₁.mem_HZn) hrc₂.mem_HZn)
      exact ZnObstructionOrCore.of_rot hn2 hrc₁.mem_HZn hrc₂.mem_HZn hrc₃.mem_HZn
        (ZnObstructionOrCore.of_rot hn2 hrc₂.mem_HZn hrc₃.mem_HZn hrc₁.mem_HZn h312)
    -- Helper bounds on `UL⁻¹ * F₃ * UL` (from `DR`) and `UR * F₂ * UR⁻¹` (from `DL`):
    have hDR_bound :
        let G₃ := (evalSylZn n DR)⁻¹ * F₃ * evalSylZn n DR
        (DR.length < C₃.length → (evalWordZn G₃).length = L₃.length - 2 * DR.length) ∧
        (C₃.length ≤ DR.length → (evalWordZn G₃).length ≤ 6) := by
      intro G₃
      rcases Nat.eq_zero_or_pos DR.length with hk0 | hk_pos
      · have hnil : DR = [] := List.eq_nil_of_length_eq_zero hk0
        subst hnil
        have hG₃_eq : G₃ = F₃ := by simp [G₃, evalSylZn]
        rw [hG₃_eq]
        exact ⟨fun _ => rfl, fun hle => absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)) hne₃⟩
      · have hF₃_sp : evalWordZn (evalSylZn n C₃ * evalSylZn n (rotRZn n i₃) *
            (evalSylZn n C₃)⁻¹) = L₃_keep ++ revInvZn n DR := by
          rw [← hF₃]; exact hL₃_sp1
        have hsuf := strip_suffix_len_zn hn hC₃ hm₃ hne₃ hF₃_sp
          (by rw [revInvZn_length]; exact hk_pos) (by rw [revInvZn_length]; omega)
        dsimp only at hsuf
        rw [revInvZn_length, evalSylZn_revInvZn hn1 DR, ← hF₃] at hsuf
        have hg3_rw : (evalSylZn n DR)⁻¹ * F₃ * ((evalSylZn n DR)⁻¹)⁻¹ = G₃ := by
          dsimp [G₃]; group
        rwa [hg3_rw] at hsuf
    have hDL_bound :
        let G₂ := evalSylZn n DL * F₂ * (evalSylZn n DL)⁻¹
        (DL.length < C₂.length → (evalWordZn G₂).length = L₂.length - 2 * DL.length) ∧
        (C₂.length ≤ DL.length → (evalWordZn G₂).length ≤ 6) := by
      intro G₂
      rcases Nat.eq_zero_or_pos DL.length with hk0 | hk_pos
      · have hnil : DL = [] := List.eq_nil_of_length_eq_zero hk0
        have hnil_i : DL_inv = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil_i
        have hG₂_eq : G₂ = F₂ := by simp [G₂, DL, revInvZn, evalSylZn]
        rw [hG₂_eq]
        exact ⟨fun _ => rfl, fun hle => by
          dsimp [DL, revInvZn] at hle
          exact absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)) hne₂⟩
      · have hF₂_sp : evalWordZn (evalSylZn n C₂ * evalSylZn n (rotRZn n i₂) *
            (evalSylZn n C₂)⁻¹) = DL_inv ++ L₂_keep := by
          rw [← hF₂]; exact hL₂_sp1
        have hpre := strip_prefix_len_zn hn hC₂ hm₂ hne₂ hF₂_sp
          (by omega) (by omega)
        dsimp only at hpre
        have hg2_rw : (evalSylZn n DL_inv)⁻¹ * F₂ * evalSylZn n DL_inv = G₂ := by
          dsimp [G₂, DL]; rw [evalSylZn_revInvZn hn1 DL_inv]; group
        rw [← hF₂, hg2_rw, ← hDL_len] at hpre
        exact hpre
    -- Split on `Mid₁.length`: `0`, `1`, or `≥ 2`!
    rcases hMid_cases : Mid₁ with _ | ⟨m₁, _ | ⟨m₂, m_rest⟩⟩
    · -- Case `Mid₁ = []` (`DR.length + DL.length = 6`):
      rw [hMid_cases] at hsum_len hL₁_sp_all
      have hk6 : DR.length + DL.length = 6 := by simp at hsum_len; omega
      have hL₁_uv : L₁ = DR ++ DL := by rw [hL₁_sp_all]; simp
      obtain ⟨hG₃_rc, hG₂_rc, hG₁_rc, hG₁_len, hback⟩ := h_slide DR DL hL₁_uv
      apply hback
      apply ih _ _ _ hG₃_rc hG₂_rc hG₁_rc
      apply znMeasure_lt_of_psi
      rw [hG₁_len]
      change (evalWordZn ((evalSylZn n DR)⁻¹ * F₃ * evalSylZn n DR)).length +
          (evalWordZn (evalSylZn n DL * F₂ * (evalSylZn n DL)⁻¹)).length + 6 <
          L₁.length + L₂.length + L₃.length
      by_cases h1 : DR.length < C₃.length <;> by_cases h2 : DL.length < C₂.length
      · rw [hDR_bound.1 h1, hDL_bound.1 h2, hL₁_len, hL₂_len, hL₃_len]; omega
      · have h2' := hDL_bound.2 (Nat.le_of_not_lt h2)
        rw [hDR_bound.1 h1, hL₁_len, hL₂_len, hL₃_len]; omega
      · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
        rw [hDL_bound.1 h2, hL₁_len, hL₂_len, hL₃_len]; omega
      · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
        have h2' := hDL_bound.2 (Nat.le_of_not_lt h2)
        rw [hL₁_len, hL₂_len, hL₃_len]; omega
    · -- Case `Mid₁ = [m₁]` (`DR.length + DL.length = 5`):
      rw [hMid_cases] at hsum_len hL₁_sp_all hMid₁_red
      have hk5 : DR.length + DL.length = 5 := by simp at hsum_len; omega
      have hm1_val : validSyl n m₁ = true := isRedZn_head_valid n hMid₁_red
      by_cases h2_lt : DL.length < C₂.length
      · -- Subcase `DL.length < C₂.length`: split as `UL_w = DR`, `UR_w = [m₁] ++ DL`!
        have hL₁_uv : L₁ = DR ++ ([m₁] ++ DL) := by
          rw [hL₁_sp_all]; simp [List.append_assoc]
        obtain ⟨hG₃_rc, hG₂_rc, hG₁_rc, hG₁_len, hback⟩ := h_slide DR ([m₁] ++ DL) hL₁_uv
        have hG₂_step :
            (evalWordZn (evalSylZn n ([m₁] ++ DL) * F₂ * (evalSylZn n ([m₁] ++ DL))⁻¹)).length ≤
              (evalWordZn (evalSylZn n DL * F₂ * (evalSylZn n DL)⁻¹)).length + 2 := by
          have heq : evalSylZn n ([m₁] ++ DL) * F₂ * (evalSylZn n ([m₁] ++ DL))⁻¹ =
              sylPermTotal n m₁ * (evalSylZn n DL * F₂ * (evalSylZn n DL)⁻¹) *
                (sylPermTotal n m₁)⁻¹ := by
            simp only [List.singleton_append, evalSylZn]; group
          rw [heq]
          exact evalWordZn_conj_syl_len_le hn1
            (hrc₂.conj (evalSylZn_mem_HZn n DL)).mem_HZn hm1_val
        by_cases hDR_5 : DR.length = 5 ∧ C₃.length = 1
        · -- Single point `DR.length = 5, DL.length = 0, C₃.length = 1`:
          -- Here `DL = []`, so `[m₁] ++ DL = [a₅]` with `a₅.1 = b₂`, giving `ΔL₂ ≤ 0`!
          have hDL0 : DL = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hm1_a5 : m₁ = a₅ := by
            have hcat : L₁ = DR ++ [m₁] := by rw [hL₁_uv, hDL0]; simp
            have h1 : L₁.getLastD (false, 0) = (DR ++ [m₁]).getLastD (false, 0) :=
              congrArg (fun X => X.getLastD (false, 0)) hcat
            rw [getLastD_concat, hL₁_sh] at h1
            exact h1.symm
          have hG₂_le0 :
              (evalWordZn (evalSylZn n ([m₁] ++ DL) * F₂ *
                (evalSylZn n ([m₁] ++ DL))⁻¹)).length ≤ L₂.length := by
            rw [hDL0, hm1_a5]
            have hrew : evalSylZn n ([a₅] ++ []) * F₂ * (evalSylZn n ([a₅] ++ []))⁻¹ =
                (sylPermTotal n (invSylZn n a₅))⁻¹ * F₂ * sylPermTotal n (invSylZn n a₅) := by
              have ha5_v : validSyl n a₅ = true := by rw [← hm1_a5]; exact hm1_val
              rw [sylPermTotal_inv hn1 (invSylZn n a₅), invSylZn_involutive ha5_v,
                ← sylPermTotal_inv hn1 a₅]
              simp only [List.append_nil, evalSylZn, mul_one]
            dsimp only [L₂]
            rw [hrew, hF₂]
            have ha5i_v : validSyl n (invSylZn n a₅) = true := validSyl_invSylZn n
              (by rw [← hm1_a5]; exact hm1_val)
            obtain ⟨p₂_0, t₂, hC2c⟩ := List.exists_cons_of_ne_nil hne₂
            have hp2_b : p₂_0.1 = (invSylZn n a₅).1 := by
              have hb2_eq : p₂_0.1 = b₂ := by dsimp [b₂]; rw [hC2c]; rfl
              rw [invSylZn_fst, ha5_b2, hb2_eq]
            exact (conj_inv_syl_len_zn hn hC₂ hm₂ ha5i_v).2.2.2.1 p₂_0 t₂ hC2c hp2_b
          have hG₃_le6 : (evalWordZn ((evalSylZn n DR)⁻¹ * F₃ * evalSylZn n DR)).length ≤ 6 :=
            hDR_bound.2 (by omega)
          apply hback
          apply ih _ _ _ hG₃_rc hG₂_rc hG₁_rc
          apply znMeasure_lt_of_psi
          rw [hG₁_len]
          change (evalWordZn ((evalSylZn n DR)⁻¹ * F₃ * evalSylZn n DR)).length +
              (evalWordZn (evalSylZn n ([m₁] ++ DL) * F₂ * (evalSylZn n ([m₁] ++ DL))⁻¹)).length + 6 <
              L₁.length + L₂.length + L₃.length
          rw [hL₁_len, hL₃_len]; omega
        · apply hback
          apply ih _ _ _ hG₃_rc hG₂_rc hG₁_rc
          apply znMeasure_lt_of_psi
          rw [hG₁_len]
          change (evalWordZn ((evalSylZn n DR)⁻¹ * F₃ * evalSylZn n DR)).length +
              (evalWordZn (evalSylZn n ([m₁] ++ DL) * F₂ * (evalSylZn n ([m₁] ++ DL))⁻¹)).length + 6 <
              L₁.length + L₂.length + L₃.length
          rw [hDL_bound.1 h2_lt, hL₂_len] at hG₂_step
          by_cases h1 : DR.length < C₃.length
          · rw [hDR_bound.1 h1, hL₁_len, hL₂_len, hL₃_len]; omega
          · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
            have hnot : ¬ (DR.length = 5 ∧ C₃.length = 1) := hDR_5
            rw [hL₁_len, hL₂_len, hL₃_len]; omega
      · -- Subcase `C₂.length ≤ DL.length`: split as `UL_w = DR ++ [m₁]`, `UR_w = DL`!
        have h2_ge : C₂.length ≤ DL.length := Nat.le_of_not_lt h2_lt
        have hL₁_uv : L₁ = (DR ++ [m₁]) ++ DL := by rw [hL₁_sp_all]
        obtain ⟨hG₃_rc, hG₂_rc, hG₁_rc, hG₁_len, hback⟩ := h_slide (DR ++ [m₁]) DL hL₁_uv
        have hG₂_le6 : (evalWordZn (evalSylZn n DL * F₂ * (evalSylZn n DL)⁻¹)).length ≤ 6 :=
          hDL_bound.2 h2_ge
        have hG₃_step :
            (evalWordZn ((evalSylZn n (DR ++ [m₁]))⁻¹ * F₃ * evalSylZn n (DR ++ [m₁]))).length ≤
              (evalWordZn ((evalSylZn n DR)⁻¹ * F₃ * evalSylZn n DR)).length + 2 := by
          have heq : (evalSylZn n (DR ++ [m₁]))⁻¹ * F₃ * evalSylZn n (DR ++ [m₁]) =
              sylPermTotal n (invSylZn n m₁) * ((evalSylZn n DR)⁻¹ * F₃ * evalSylZn n DR) *
                (sylPermTotal n (invSylZn n m₁))⁻¹ := by
            rw [evalSylZn_append, ← sylPermTotal_inv hn1 m₁]
            simp only [evalSylZn, mul_one]; group
          rw [heq]
          exact evalWordZn_conj_syl_len_le hn1
            (hrc₃.conj ((HZn n).inv_mem (evalSylZn_mem_HZn n DR))).mem_HZn
            (validSyl_invSylZn n hm1_val)
        by_cases hDL_5 : DL.length = 5 ∧ C₂.length = 1
        · -- Single point `DL.length = 5, DR.length = 0, C₂.length = 1`:
          -- Here `DR = []`, so `DR ++ [m₁] = [a₀]` with `a₀.1 = b₃`, giving `ΔL₃ ≤ 0`!
          have hDR0 : DR = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hm1_a0 : m₁ = a₀ := by
            have hcat : L₁ = a₀ :: [a₁, a₂, a₃, a₄, a₅] := hL₁_sh
            have hcat2 : L₁ = m₁ :: DL := by rw [hL₁_uv, hDR0]; rfl
            exact (List.cons.inj (hcat2.symm.trans hcat)).1
          have hG₃_le0 :
              (evalWordZn ((evalSylZn n (DR ++ [m₁]))⁻¹ * F₃ *
                evalSylZn n (DR ++ [m₁]))).length ≤ L₃.length := by
            rw [hDR0, hm1_a0]
            have hrew : (evalSylZn n ([] ++ [a₀]))⁻¹ * F₃ * evalSylZn n ([] ++ [a₀]) =
                (sylPermTotal n a₀)⁻¹ * F₃ * sylPermTotal n a₀ := by simp [evalSylZn]
            dsimp only [L₃]
            rw [hrew, hF₃]
            have ha0_v : validSyl n a₀ = true := by rw [← hm1_a0]; exact hm1_val
            obtain ⟨p₃_0, t₃, hC3c⟩ := List.exists_cons_of_ne_nil hne₃
            have hp3_b : p₃_0.1 = a₀.1 := by
              have hb3_eq : p₃_0.1 = b₃ := by dsimp [b₃]; rw [hC3c]; rfl
              rw [ha0_b3, hb3_eq]
            exact (conj_inv_syl_len_zn hn hC₃ hm₃ ha0_v).2.2.2.1 p₃_0 t₃ hC3c hp3_b
          apply hback
          apply ih _ _ _ hG₃_rc hG₂_rc hG₁_rc
          apply znMeasure_lt_of_psi
          rw [hG₁_len]
          change (evalWordZn ((evalSylZn n (DR ++ [m₁]))⁻¹ * F₃ * evalSylZn n (DR ++ [m₁]))).length +
              (evalWordZn (evalSylZn n DL * F₂ * (evalSylZn n DL)⁻¹)).length + 6 <
              L₁.length + L₂.length + L₃.length
          rw [hL₁_len, hL₂_len]; omega
        · apply hback
          apply ih _ _ _ hG₃_rc hG₂_rc hG₁_rc
          apply znMeasure_lt_of_psi
          rw [hG₁_len]
          change (evalWordZn ((evalSylZn n (DR ++ [m₁]))⁻¹ * F₃ * evalSylZn n (DR ++ [m₁]))).length +
              (evalWordZn (evalSylZn n DL * F₂ * (evalSylZn n DL)⁻¹)).length + 6 <
              L₁.length + L₂.length + L₃.length
          by_cases h1 : DR.length < C₃.length
          · rw [hDR_bound.1 h1, hL₃_len] at hG₃_step
            have hnot : ¬ (DL.length = 5 ∧ C₂.length = 1) := hDL_5
            rw [hL₁_len, hL₂_len, hL₃_len]; omega
          · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
            rw [hL₁_len, hL₂_len, hL₃_len]; omega
    · -- Case `|Mid₁| ≥ 2` (`Mid₁ = m₁ :: m₂ :: m_rest`, so `DR.length + DL.length ≤ 4`):
      have hk4 : DR.length + DL.length ≤ 4 := by
        rw [hMid_cases] at hsum_len; simp at hsum_len; omega
      -- Compute `cycRedZn n (evalWordZn (F₂ * F₃ * F₁))` explicitly!
      apply ZnObstructionOrCore.of_rot hn2 hrc₁.mem_HZn hrc₂.mem_HZn hrc₃.mem_HZn
      left
      -- Extract `L₃_base` (`L₃_keep = L₃_base ++ ...`, `|L₃_base| ≥ |L₃| - (DR.length + 1)`)
      -- and `M_after_R = m₁' :: m₂ :: m_rest` such that `redListZn n (L₃ ++ L₁) = L₃_base ++ (m₁' :: m₂ :: m_rest) ++ DL`!
      have h_after_R :
          ∃ (L₃_base : List SylZn) (m₁' : SylZn),
            (∃ dropR, dropR.length ≤ DR.length + 1 ∧ L₃ = L₃_base ++ dropR) ∧
            m₁'.1 = m₁.1 ∧
            isRedZn n (L₂ ++ L₃_base ++ (m₁' :: m₂ :: m_rest) ++ DL) = true ∧
            evalWordZn (F₂ * F₃ * F₁) = L₂ ++ L₃_base ++ (m₁' :: m₂ :: m_rest) ++ DL := by
        have hL₃_pos_k : 2 * C₃.length + 5 > DR.length + 1 := by omega
        rcases hseamR with ⟨hredR, hcatR⟩ | ⟨XbR, YbR, xR, yR, mR, hXkR, hYkR, hxyR, _, hmR_v, hmR_b, hredR, hcatR⟩
        · -- No merge at `L₃ · L₁`: `L₁_tail = Mid₁ ++ DL = m₁ :: m₂ :: m_rest ++ DL`!
          have hcat_eq : L₃_keep ++ L₁_tail = L₃_keep ++ (m₁ :: m₂ :: m_rest) ++ DL := by
            rw [hL₁t_sp, hMid_cases, List.append_assoc]
          have hL₃k_ne : L₃_keep ≠ [] := by
            have hl := congrArg List.length hL₃_sp1
            rw [hL₃_len, List.length_append, revInvZn_length] at hl
            exact List.ne_nil_of_length_pos (by omega)
          have hL₃k_hd : (L₃_keep.headD (false, 0)).1 = b₃ := by
            rw [hL₃_sp1, headD_append_of_ne_nil _ _ hL₃k_ne] at hL₃_hd; exact hL₃_hd
          have hfull_red : isRedZn n (L₂ ++ (L₃_keep ++ L₁_tail)) = true := by
            rw [isRedZn_append_iff]
            have hneL₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
            obtain ⟨L₂i, l₂_l, _, hL₂i_eq⟩ := splitSnoc_spec L₂ hneL₂
            rcases hL3kc : L₃_keep with _ | ⟨z₀, ztl⟩
            · exact absurd hL3kc hL₃k_ne
            · have hz0 : z₀.1 = b₃ := by rw [hL3kc] at hL₃k_hd; exact hL₃k_hd
              have hl2 : l₂_l.1 = b₂ := by rw [hL₂i_eq, getLastD_concat] at hL₂_lt; exact hL₂_lt
              have hgl : L₂.getLast? = some l₂_l := by rw [hL₂i_eq, List.getLast?_concat]
              have h2r : isRedZn n L₂ = true := evalWordZn_isRedZn F₂
              have hcr : isRedZn n (z₀ :: ztl ++ L₁_tail) = true := by rwa [← hL3kc]
              rw [h2r, hcr, hgl]
              simp [bne_iff_ne, hl2, hz0, hb₂₃]
          have hfull_red' : isRedZn n (L₂ ++ L₃_keep ++ (m₁ :: m₂ :: m_rest) ++ DL) = true := by
            simpa [hcat_eq, List.append_assoc] using hfull_red
          have hev_231 : F₂ * F₃ * F₁ = evalSylZn n (L₂ ++ L₃_keep ++ (m₁ :: m₂ :: m_rest) ++ DL) := by
            have h31 : F₃ * F₁ = evalSylZn n (L₃_keep ++ L₁_tail) := by
              have hval31 : (L₃ ++ L₁).all (validSyl n) = true := by
                rw [List.all_append, isRedZn_all_valid n (evalWordZn_isRedZn F₃),
                  isRedZn_all_valid n (evalWordZn_isRedZn F₁)]; rfl
              have h1 := evalWordZn_evalSylZn_eq_redListZn n hval31
              rw [evalSylZn_append, evalSylZn_evalWordZn n hrc₃.mem_HZn,
                evalSylZn_evalWordZn n hrc₁.mem_HZn] at h1
              rw [← evalSylZn_evalWordZn n ((HZn n).mul_mem hrc₃.mem_HZn hrc₁.mem_HZn), h1, hredR]
            rw [mul_assoc, h31, ← evalSylZn_evalWordZn n hrc₂.mem_HZn]
            change evalSylZn n L₂ * evalSylZn n (L₃_keep ++ L₁_tail) = _
            rw [← evalSylZn_append, hcat_eq]
            simp [List.append_assoc]
          exact ⟨L₃_keep, m₁,
            ⟨revInvZn n DR, by rw [revInvZn_length]; omega, hL₃_sp1⟩,
            rfl, hfull_red', by rw [hev_231, evalWordZn_evalSylZn n hfull_red']⟩
        · -- Merge at `L₃ · L₁`: `L₃_keep = XbR ++ [xR]`, `L₁_tail = yR :: YbR`!
          have hyR_eq : yR = m₁ ∧ YbR = (m₂ :: m_rest) ++ DL := by
            have h1 : yR :: YbR = m₁ :: ((m₂ :: m_rest) ++ DL) := by
              rw [← hYkR, hL₁t_sp, hMid_cases]; rfl
            exact List.cons.inj h1
          rcases hyR_eq with ⟨rfl, hYbR_eq⟩
          have hXbR_ne : XbR ≠ [] := by
            have hl := congrArg List.length hL₃_sp1
            rw [hXkR, hL₃_len, List.length_append, List.length_append, revInvZn_length] at hl
            exact List.ne_nil_of_length_pos (by simp at hl; omega)
          have hXbR_hd : (XbR.headD (false, 0)).1 = b₃ := by
            rw [hL₃_sp1, hXkR, List.append_assoc, headD_append_of_ne_nil _ _ hXbR_ne] at hL₃_hd
            exact hL₃_hd
          have hcat_eq : XbR ++ [mR] ++ YbR = XbR ++ (mR :: m₂ :: m_rest) ++ DL := by
            rw [hYbR_eq]; simp [List.append_assoc]
          have hfull_red : isRedZn n (L₂ ++ (XbR ++ [mR] ++ YbR)) = true := by
            rw [isRedZn_append_iff]
            have hneL₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
            obtain ⟨L₂i, l₂_l, _, hL₂i_eq⟩ := splitSnoc_spec L₂ hneL₂
            rcases hXbc : XbR with _ | ⟨z₀, ztl⟩
            · exact absurd hXbc hXbR_ne
            · have hz0 : z₀.1 = b₃ := by rw [hXbc] at hXbR_hd; exact hXbR_hd
              have hl2 : l₂_l.1 = b₂ := by rw [hL₂i_eq, getLastD_concat] at hL₂_lt; exact hL₂_lt
              have hgl : L₂.getLast? = some l₂_l := by rw [hL₂i_eq, List.getLast?_concat]
              have h2r : isRedZn n L₂ = true := evalWordZn_isRedZn F₂
              have hcr : isRedZn n (z₀ :: ztl ++ [mR] ++ YbR) = true := by rwa [← hXbc]
              rw [h2r, hcr, hgl]
              simp [bne_iff_ne, hl2, hz0, hb₂₃]
          have hfull_red' : isRedZn n (L₂ ++ XbR ++ (mR :: m₂ :: m_rest) ++ DL) = true := by
            simpa [hcat_eq, List.append_assoc] using hfull_red
          have hev_231 : F₂ * F₃ * F₁ = evalSylZn n (L₂ ++ XbR ++ (mR :: m₂ :: m_rest) ++ DL) := by
            have h31 : F₃ * F₁ = evalSylZn n (XbR ++ [mR] ++ YbR) := by
              have hval31 : (L₃ ++ L₁).all (validSyl n) = true := by
                rw [List.all_append, isRedZn_all_valid n (evalWordZn_isRedZn F₃),
                  isRedZn_all_valid n (evalWordZn_isRedZn F₁)]; rfl
              have h1 := evalWordZn_evalSylZn_eq_redListZn n hval31
              rw [evalSylZn_append, evalSylZn_evalWordZn n hrc₃.mem_HZn,
                evalSylZn_evalWordZn n hrc₁.mem_HZn] at h1
              rw [← evalSylZn_evalWordZn n ((HZn n).mul_mem hrc₃.mem_HZn hrc₁.mem_HZn), h1, hredR]
            rw [mul_assoc, h31, ← evalSylZn_evalWordZn n hrc₂.mem_HZn]
            change evalSylZn n L₂ * evalSylZn n (XbR ++ [mR] ++ YbR) = _
            rw [← evalSylZn_append, hcat_eq]
            simp [List.append_assoc]
          refine ⟨XbR, mR, ⟨[xR] ++ revInvZn n DR, ?_, ?_⟩, hmR_b.trans hxyR,
            hfull_red', by rw [hev_231, evalWordZn_evalSylZn n hfull_red']⟩
          · simp [revInvZn_length]
          · rw [hL₃_sp1, hXkR, List.append_assoc]
      obtain ⟨L₃_base, m₁', ⟨dropR, hdropR_len, hL₃_sp_b⟩, hm₁'_b, hW_red, hW_eq⟩ := h_after_R
      -- Now peel `DL_inv` against `DL = revInvZn n DL_inv` via `cycRedZn_conj_cancel_prefix`!
      have hDLi_val : DL_inv.all (validSyl n) = true := isRedZn_all_valid n hDLi_red
      have hW_shape : L₂ ++ L₃_base ++ (m₁' :: m₂ :: m_rest) ++ DL =
          (DL_inv ++ (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest))) ++ revInvZn n DL_inv := by
        rw [hL₂_sp1]; simp [DL, List.append_assoc]
      rw [hW_eq, hW_shape, cycRedZn_conj_cancel_prefix n DL_inv _ hDLi_val]
      -- Next, inspect `hseamL` at `(m₁ :: m₂ :: m_rest) · L₂_keep` (`Mid₁ · L₂_keep`)!
      have h_cyc_final :
          ∃ (L₂_base : List SylZn) (pre_cyc suf_cyc : List SylZn),
            (∃ dropL, dropL.length ≤ DL.length + 1 ∧ L₂ = dropL ++ L₂_base) ∧
            cycRedZn n (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)) =
              pre_cyc ++ L₂_base ++ L₃_base ++ suf_cyc ∧
            pre_cyc ++ L₂_base ++ L₃_base ++ suf_cyc ≠ [] := by
        have hL₂k_ne : L₂_keep ≠ [] := by
          have hl := congrArg List.length hL₂_sp1
          rw [hL₂_len, List.length_append, ← hDL_len] at hl
          exact List.ne_nil_of_length_pos (by omega)
        obtain ⟨m_init, m_last, _, hm_sp⟩ := splitSnoc_spec (m₂ :: m_rest) (by simp)
        have hMid_snoc : Mid₁ = (m₁ :: m_init) ++ [m_last] := by
          rw [hMid_cases, hm_sp]; rfl
        have hMid'_snoc : (m₁' :: m₂ :: m_rest) = (m₁' :: m_init) ++ [m_last] := by
          rw [hm_sp]; rfl
        rcases hseamL with ⟨_, hcatL⟩ | ⟨XbL, YbL, xL, yL, mL, hXkL, hYkL, hxyL, hsumL_ne0, _, hmL_b, _, _⟩
        · -- No merge at `Mid₁ · L₂_keep`: `(L₂_keep.head).1 ≠ m_last.1`, so `cycStepZn = none`!
          rcases hL2kc : L₂_keep with _ | ⟨y₀, ytl⟩
          · exact absurd hL2kc hL₂k_ne
          · have hcatL' : isRedZn n (((m₁ :: m_init) ++ [m_last]) ++ (y₀ :: ytl)) = true := by
              rwa [← hMid_snoc, ← hL2kc]
            rw [isRedZn_append_iff, List.getLast?_concat] at hcatL'
            simp only [Bool.and_eq_true, List.head?_cons] at hcatL'
            have hml_ne_y0 : y₀.1 ≠ m_last.1 := (bne_iff_ne.mp hcatL'.2).symm
            have hcyc0 : cycRedZn n (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)) =
                L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest) := by
              apply cycRedZn_of_ends_ne
              have hhd0 : ((L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)).headD (false, 0)) = y₀ := by
                rw [List.append_assoc, headD_append_of_ne_nil _ _ hL₂k_ne, hL2kc]; rfl
              have hlt0 : ((L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)).getLastD (false, 0)) = m_last := by
                rw [hMid'_snoc, ← List.append_assoc, getLastD_concat]
              rw [hhd0, hlt0]; exact hml_ne_y0
            exact ⟨L₂_keep, [], (m₁' :: m₂ :: m_rest),
              ⟨DL_inv, by omega, hL₂_sp1⟩,
              by rw [← hL2kc, List.nil_append]; exact hcyc0,
              by simp⟩
        · -- Merge at `Mid₁ · L₂_keep`: `Mid₁ = XbL ++ [xL]`, `L₂_keep = yL :: YbL`!
          have hxL_eq : XbL = m₁ :: m_init ∧ m_last = xL := by
            have h1 : XbL ++ [xL] = (m₁ :: m_init) ++ [m_last] := hXkL.symm.trans hMid_snoc
            have hinj := List.append_inj_right' h1 rfl
            have hx : m_last = xL := by simpa using hinj.symm
            subst hx
            exact ⟨List.append_inj_left' h1 rfl, rfl⟩
          rcases hxL_eq with ⟨hXbL_eq, hml_eq⟩
          subst m_last
          -- One step of `cycStepZn_snoc` merges `xL` and `yL` into `ms := (yL.1, (xL.2 + yL.2) % modLim)`!
          have hsum_comm : (xL.2 + yL.2) % modLim n yL.1 ≠ 0 := by
            rw [← hxyL]; exact hsumL_ne0
          let ms : SylZn := (yL.1, (xL.2 + yL.2) % modLim n yL.1)
          have hstep1 : cycStepZn n (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)) =
              some (ms :: (YbL ++ L₃_base ++ (m₁' :: m_init))) := by
            have hsh1 : L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest) =
                yL :: ((YbL ++ L₃_base ++ (m₁' :: m_init)) ++ [xL]) := by
              simp [hYkL, hMid'_snoc, List.append_assoc]
            rw [hsh1, cycStepZn_snoc, if_pos hxyL.symm, if_neg hsum_comm]
          -- Now prove `((m₁' :: m_init).getLastD).1 ≠ ms.1`!
          have hprev_ne : ((m₁' :: m_init).getLastD (false, 0)).1 ≠ ms.1 := by
            have hMid_r : isRedZn n ((m₁ :: m_init) ++ [xL]) = true := by
              rwa [← hMid_snoc]
            rw [isRedZn_append_iff] at hMid_r
            simp only [Bool.and_eq_true, List.head?_singleton] at hMid_r
            rcases hm_init_c : m_init with _ | ⟨mi₀, mitl⟩
            · rw [hm_init_c] at hMid_r
              simp only [List.getLast?_singleton, List.getLastD_cons,
                List.getLastD_nil] at hMid_r ⊢
              have hne1 : m₁.1 ≠ xL.1 := bne_iff_ne.mp hMid_r.2
              dsimp [ms]; rw [hm₁'_b, ← hxyL]; exact hne1
            · obtain ⟨mii, mil, _, hmi_sp⟩ := splitSnoc_spec (mi₀ :: mitl) (by simp)
              have hgl1 : (m₁ :: mi₀ :: mitl).getLast? = some mil := by
                have hc1 : m₁ :: mi₀ :: mitl = (m₁ :: mii) ++ [mil] := by simp [hmi_sp]
                rw [hc1, List.getLast?_concat]
              have hgd2 : (m₁' :: mi₀ :: mitl).getLastD (false, 0) = mil := by
                have hc2 : m₁' :: mi₀ :: mitl = (m₁' :: mii) ++ [mil] := by simp [hmi_sp]
                rw [hc2, getLastD_concat]
              rw [hm_init_c, hgl1] at hMid_r
              rw [hgd2]
              dsimp [ms]; rw [← hxyL]
              exact bne_iff_ne.mp hMid_r.2
          have hcyc_stop : cycRedZn n (ms :: (YbL ++ L₃_base ++ (m₁' :: m_init))) =
              ms :: (YbL ++ L₃_base ++ (m₁' :: m_init)) := by
            apply cycRedZn_of_ends_ne
            have hlt_s : ((ms :: (YbL ++ L₃_base ++ (m₁' :: m_init))).getLastD (false, 0)) =
                (m₁' :: m_init).getLastD (false, 0) := by
              have hc : ms :: (YbL ++ L₃_base ++ (m₁' :: m_init)) =
                  (ms :: (YbL ++ L₃_base)) ++ (m₁' :: m_init) := by simp [List.append_assoc]
              rw [hc, getLastD_append_of_ne_nil _ _ _ (by simp)]
            simp only [List.headD_cons, hlt_s]
            exact hprev_ne.symm
          rw [cycRedZn_step_some n hstep1, hcyc_stop]
          exact ⟨YbL, [ms], (m₁' :: m_init),
            ⟨DL_inv ++ [yL], by simp [hDL_len], by rw [hL₂_sp1, hYkL]; simp [List.append_assoc]⟩,
            by simp [List.append_assoc],
            by simp⟩
      obtain ⟨L₂_base, pre_cyc, suf_cyc, ⟨dropL, hdropL_len, hL₂_sp_b⟩, hcyc_val, hcyc_ne⟩ := h_cyc_final
      rw [hcyc_val]
      refine ⟨hcyc_ne, ?_⟩
      -- Since `DR.length + DL.length ≤ 4` and `C₂.length + C₃.length ≥ 3`,
      -- either `DR.length ≤ C₃.length` (`[v₁, v₂, v₃, v₄]` in `L₃_base`)
      -- or `DL.length ≤ C₂.length` (`[u₂, u₃, u₄, u₅]` in `L₂_base`)!
      by_cases hR_le : DR.length ≤ C₃.length
      · -- `[v₁, v₂, v₃, v₄]` is an infix of `L₃_base`!
        have heq3 : (P₃ ++ [v₁, v₂, v₃, v₄]) ++ ([v₅] ++ S₃) = L₃_base ++ dropR := by
          have h1 : L₃ = (P₃ ++ [v₁, v₂, v₃, v₄]) ++ ([v₅] ++ S₃) := by
            simpa [List.append_assoc] using hL₃_core
          exact h1.symm.trans hL₃_sp_b
        have hlen_le3 : (P₃ ++ [v₁, v₂, v₃, v₄]).length ≤ L₃_base.length := by
          have hl := congrArg List.length heq3
          simp only [List.length_append, List.length_cons, List.length_nil, hP₃_len, hS₃_len] at hl ⊢
          omega
        obtain ⟨R_rem, hL₃b_sp, _⟩ := append_prefix_le heq3 hlen_le3
        have hbad_L₃b : hasBadSyl n L₃_base = true := by
          rw [hL₃b_sp]
          exact hasBadSyl_true_of_infix n P₃ [v₁, v₂, v₃, v₄] R_rem hbw₃_l
        rw [hasBadSyl_append, hasBadSyl_append, hbad_L₃b, Bool.or_true, Bool.true_or]
      · have hL_le : DL.length ≤ C₂.length := by omega
        -- `[u₂, u₃, u₄, u₅]` is an infix of `L₂_base`!
        have heq2 : dropL ++ L₂_base = (P₂ ++ [u₁]) ++ ([u₂, u₃, u₄, u₅] ++ S₂) := by
          have h1 : L₂ = (P₂ ++ [u₁]) ++ ([u₂, u₃, u₄, u₅] ++ S₂) := by
            simpa [List.append_assoc] using hL₂_core
          exact hL₂_sp_b.symm.trans h1
        have hdrop_le2 : dropL.length ≤ (P₂ ++ [u₁]).length := by
          simp only [List.length_append, List.length_singleton, hP₂_len]; omega
        obtain ⟨L_pre, _, hL₂b_sp⟩ := append_prefix_le heq2 hdrop_le2
        have hbad_L₂b : hasBadSyl n L₂_base = true := by
          rw [← hL₂b_sp, ← List.append_assoc]
          exact hasBadSyl_true_of_infix n L_pre [u₂, u₃, u₄, u₅] S₂ hbw₂_r
        rw [hasBadSyl_append, hasBadSyl_append, hasBadSyl_append, hbad_L₂b]
        simp

/-- **Unconditional All-`n` Three-`R` `(Ψ, Φ₂)`-Minimal Split-Slide Reduction Theorem (`∀ n ≥ 3`):**
Every product `F₁ * F₂ * F₃` of three `relAK^±1` conjugates in `HZn n` either satisfies
`cycRedZn n ≠ [] ∧ hasBadSyl n = true` symbolically (for all `n ≥ 3`), or has `cycRedZn n`
cyclically equivalent (`IsRotEqv`) to a `(1, 1, 1)` short-coat triple (`|G₁|, |G₂|, |G₃| ≤ 1`). -/
theorem three_R_zn_coat_reduction {n : ℕ} (hn : 3 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm (RedZn n)}
    (h1 : IsRConjZn n F₁) (h2 : IsRConjZn n F₂) (h3 : IsRConjZn n F₃) :
    ZnObstructionOrCore n (F₁ * F₂ * F₃) := by
  have hn2 : 2 ≤ n := by omega
  suffices hrec : ∀ (m : ℕ) (A B C : Equiv.Perm (RedZn n)),
      znMeasure A B C = m →
      IsRConjZn n A → IsRConjZn n B → IsRConjZn n C →
      ZnObstructionOrCore n (A * B * C) from
    hrec (znMeasure F₁ F₂ F₃) F₁ F₂ F₃ rfl h1 h2 h3
  intro m
  refine Nat.strongRecOn m (fun m ih_m A B C hm hA hB hC => ?_)
  subst hm
  have ih : ∀ G₁ G₂ G₃, IsRConjZn n G₁ → IsRConjZn n G₂ → IsRConjZn n G₃ →
      znMeasure G₁ G₂ G₃ < znMeasure A B C → ZnObstructionOrCore n (G₁ * G₂ * G₃) :=
    fun G₁ G₂ G₃ hG₁ hG₂ hG₃ hlt => ih_m _ hlt G₁ G₂ G₃ rfl hG₁ hG₂ hG₃
  -- Helper: solve any cyclic shift `(X, Y, Z)` that already has `max(|CX|, |CY|, |CZ|) ≤ 1` or
  -- normalize so that EITHER `CX = []` (when some coat is `[]`) OR `|CZ| = max` (when all `≠ []`)!
  obtain ⟨CA, iA, hCA, hmA, hA_eq⟩ := exists_innerMinZn hn hA
  obtain ⟨CB, iB, hCB, hmB, hB_eq⟩ := exists_innerMinZn hn hB
  obtain ⟨CC, iC, hCC, hmC, hC_eq⟩ := exists_innerMinZn hn hC
  by_cases hall_le1 : CA.length ≤ 1 ∧ CB.length ≤ 1 ∧ CC.length ≤ 1
  · right
    refine ⟨CA, CB, CC, iA, iB, iC, hCA, hall_le1.1, hCB, hall_le1.2.1, hCC, hall_le1.2.2, ?_⟩
    rw [← hA_eq, ← hB_eq, ← hC_eq]
    exact Relation.EqvGen.refl _
  · -- At least one coat has length `≥ 2`!
    -- Helper on ANY triple `(X, Y, Z)` with `znMeasure X Y Z = znMeasure A B C` and `max coat ≥ 2`:
    have h_step : ∀ (X Y Z : Equiv.Perm (RedZn n))
        (CX CY CZ : List SylZn) (iX iY iZ : Fin 12),
        znMeasure X Y Z = znMeasure A B C →
        isRedZn n CX = true → InnerMinZn n CX iX →
        X = evalSylZn n CX * evalSylZn n (rotRZn n iX) * (evalSylZn n CX)⁻¹ →
        isRedZn n CY = true → InnerMinZn n CY iY →
        Y = evalSylZn n CY * evalSylZn n (rotRZn n iY) * (evalSylZn n CY)⁻¹ →
        isRedZn n CZ = true → InnerMinZn n CZ iZ →
        Z = evalSylZn n CZ * evalSylZn n (rotRZn n iZ) * (evalSylZn n CZ)⁻¹ →
        ((CX = [] ∧ (2 ≤ CY.length ∨ 2 ≤ CZ.length)) ∨
         (CX ≠ [] ∧ CY ≠ [] ∧ CZ ≠ [] ∧ 2 ≤ CZ.length)) →
        ZnObstructionOrCore n (X * Y * Z) := by
      intro X Y Z CX CY CZ iX iY iZ hmeas hCX hmX hX_eq hCY hmY hY_eq hCZ hmZ hZ_eq hnorm
      have ih_xyz : ∀ G₁ G₂ G₃, IsRConjZn n G₁ → IsRConjZn n G₂ → IsRConjZn n G₃ →
          znMeasure G₁ G₂ G₃ < znMeasure X Y Z → ZnObstructionOrCore n (G₁ * G₂ * G₃) := by
        rw [hmeas]; exact ih
      have hrcX : IsRConjZn n X := ⟨CX, iX, hCX, hX_eq⟩
      have hrcY : IsRConjZn n Y := ⟨CY, iY, hCY, hY_eq⟩
      have hrcZ : IsRConjZn n Z := ⟨CZ, iZ, hCZ, hZ_eq⟩
      rcases hnorm with ⟨hCX0, hYZ_ge2⟩ | ⟨hneX, hneY, hneZ, hCZ_ge2⟩
      · -- Case 1: `CX = []` (`|LX| = 6`), and `2 ≤ CY.length ∨ 2 ≤ CZ.length`!
        subst hCX0
        have hLX_len : (evalWordZn X).length = 6 := by
          rw [hX_eq]
          exact ((innerMinZn_normal_form hn (C := []) (idx := iX) rfl
            (fun _ _ h => by simp at h)).1 rfl).2
        by_cases hCY0 : CY = []
        · -- `(0, 0, CZ ≥ 2)`: peel `pZ` from `CZ`!
          subst hCY0
          have hCZ_ge2 : 2 ≤ CZ.length := hYZ_ge2.resolve_left (by simp)
          rcases hCZ_c : CZ with _ | ⟨pZ, tZ⟩
          · simp [hCZ_c] at hCZ_ge2
          · have htZ_ne : tZ ≠ [] := by
              intro h0; rw [hCZ_c, h0] at hCZ_ge2; simp at hCZ_ge2
            have hpZ_v : validSyl n pZ = true := by rw [hCZ_c] at hCZ; exact isRedZn_head_valid n hCZ
            have hLY_len : (evalWordZn Y).length = 6 := by
              rw [hY_eq]
              exact ((innerMinZn_normal_form hn (C := []) (idx := iY) rfl
                (fun _ _ h => by simp at h)).1 rfl).2
            have hLZ_len : (evalWordZn Z).length = 2 * CZ.length + 5 := by
              rw [hZ_eq]
              exact ((innerMinZn_normal_form hn hCZ hmZ).2 (by rw [hCZ_c]; simp)).1
            let g := (sylPermTotal n pZ)⁻¹
            have hg_mem : g ∈ HZn n := (HZn n).inv_mem (sylPermTotal_mem_HZn n pZ)
            have hcX_le : (evalWordZn (g * X * g⁻¹)).length ≤ 7 := by
              dsimp [g]; rw [hX_eq]
              exact (conj_inv_syl_len_zn hn rfl (fun _ _ h => by simp at h) hpZ_v).1 rfl
            have hcY_le : (evalWordZn (g * Y * g⁻¹)).length ≤ 7 := by
              dsimp [g]; rw [hY_eq]
              exact (conj_inv_syl_len_zn hn rfl (fun _ _ h => by simp at h) hpZ_v).1 rfl
            have hcZ_eq : (evalWordZn (g * Z * g⁻¹)).length = (evalWordZn Z).length - 2 := by
              dsimp [g]; rw [hZ_eq]
              exact (conj_inv_syl_len_zn hn hCZ hmZ hpZ_v).2.2.1 tZ hCZ_c htZ_ne
            apply ZnObstructionOrCore.of_conj hn2 hg_mem
              ((HZn n).mul_mem ((HZn n).mul_mem hrcX.mem_HZn hrcY.mem_HZn) hrcZ.mem_HZn)
            have hconj_prod : g * (X * Y * Z) * g⁻¹ = (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by
              group
            rw [hconj_prod]
            apply ih_xyz _ _ _ (hrcX.conj hg_mem) (hrcY.conj hg_mem) (hrcZ.conj hg_mem)
            have hLZ_ge9 : 9 ≤ (evalWordZn Z).length := by omega
            by_cases hpsi_lt :
                (evalWordZn (g * X * g⁻¹)).length + (evalWordZn (g * Y * g⁻¹)).length +
                  (evalWordZn (g * Z * g⁻¹)).length <
                (evalWordZn X).length + (evalWordZn Y).length + (evalWordZn Z).length
            · exact znMeasure_lt_of_psi hpsi_lt
            · apply znMeasure_lt_of_phi (by omega)
              have hx7 : (evalWordZn (g * X * g⁻¹)).length = 7 := by omega
              have hy7 : (evalWordZn (g * Y * g⁻¹)).length = 7 := by omega
              rw [hx7, hy7, hcZ_eq, hLX_len, hLY_len]
              nlinarith [Nat.sub_add_cancel (show 2 ≤ (evalWordZn Z).length by omega)]
        · by_cases hCZ0 : CZ = []
          · -- `(0, CY ≥ 2, 0)`: cycle `(X, Y, Z) ↦ (Z, X, Y)` which is `(0, 0, CY ≥ 2)`!
            subst hCZ0
            have hCY_ge2 : 2 ≤ CY.length := hYZ_ge2.resolve_right (by simp)
            rcases hCY_c : CY with _ | ⟨pY, tY⟩
            · simp [hCY_c] at hCY_ge2
            · have htY_ne : tY ≠ [] := by
                intro h0; rw [hCY_c, h0] at hCY_ge2; simp at hCY_ge2
              have hpY_v : validSyl n pY = true := by rw [hCY_c] at hCY; exact isRedZn_head_valid n hCY
              have hLZ_len : (evalWordZn Z).length = 6 := by
                rw [hZ_eq]
                exact ((innerMinZn_normal_form hn (C := []) (idx := iZ) rfl
                  (fun _ _ h => by simp at h)).1 rfl).2
              have hLY_len : (evalWordZn Y).length = 2 * CY.length + 5 := by
                rw [hY_eq]
                exact ((innerMinZn_normal_form hn hCY hmY).2 (by rw [hCY_c]; simp)).1
              let g := (sylPermTotal n pY)⁻¹
              have hg_mem : g ∈ HZn n := (HZn n).inv_mem (sylPermTotal_mem_HZn n pY)
              have hcX_le : (evalWordZn (g * X * g⁻¹)).length ≤ 7 := by
                dsimp [g]; rw [hX_eq]
                exact (conj_inv_syl_len_zn hn rfl (fun _ _ h => by simp at h) hpY_v).1 rfl
              have hcZ_le : (evalWordZn (g * Z * g⁻¹)).length ≤ 7 := by
                dsimp [g]; rw [hZ_eq]
                exact (conj_inv_syl_len_zn hn rfl (fun _ _ h => by simp at h) hpY_v).1 rfl
              have hcY_eq : (evalWordZn (g * Y * g⁻¹)).length = (evalWordZn Y).length - 2 := by
                dsimp [g]; rw [hY_eq]
                exact (conj_inv_syl_len_zn hn hCY hmY hpY_v).2.2.1 tY hCY_c htY_ne
              apply ZnObstructionOrCore.of_conj hn2 hg_mem
                ((HZn n).mul_mem ((HZn n).mul_mem hrcX.mem_HZn hrcY.mem_HZn) hrcZ.mem_HZn)
              have hconj_prod : g * (X * Y * Z) * g⁻¹ = (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by
                group
              rw [hconj_prod]
              apply ih_xyz _ _ _ (hrcX.conj hg_mem) (hrcY.conj hg_mem) (hrcZ.conj hg_mem)
              have hLY_ge9 : 9 ≤ (evalWordZn Y).length := by omega
              by_cases hpsi_lt :
                  (evalWordZn (g * X * g⁻¹)).length + (evalWordZn (g * Y * g⁻¹)).length +
                    (evalWordZn (g * Z * g⁻¹)).length <
                  (evalWordZn X).length + (evalWordZn Y).length + (evalWordZn Z).length
              · exact znMeasure_lt_of_psi hpsi_lt
              · apply znMeasure_lt_of_phi (by omega)
                have hx7 : (evalWordZn (g * X * g⁻¹)).length = 7 := by omega
                have hz7 : (evalWordZn (g * Z * g⁻¹)).length = 7 := by omega
                rw [hx7, hz7, hcY_eq, hLX_len, hLZ_len]
                nlinarith [Nat.sub_add_cancel (show 2 ≤ (evalWordZn Y).length by omega)]
          · -- `CX = [], CY ≠ [], CZ ≠ [], 2 ≤ CY.length ∨ 2 ≤ CZ.length`!
            by_cases hYZ_same : (CY.headD (false, 0)).1 = (CZ.headD (false, 0)).1
            · -- Same `.1`: peel from whichever of `CY, CZ` has length `≥ 2` (`ΔΨ ≤ +1 + 0 - 2 = -1 < 0`)!
              rcases hYZ_ge2 with hCY2 | hCZ2
              · rcases hCY_c : CY with _ | ⟨pY, tY⟩
                · simp [hCY_c] at hCY2
                · have htY_ne : tY ≠ [] := by
                    intro h0; rw [hCY_c, h0] at hCY2; simp at hCY2
                  have hpY_v : validSyl n pY = true := by rw [hCY_c] at hCY; exact isRedZn_head_valid n hCY
                  rcases hCZ_c : CZ with _ | ⟨pZ, tZ⟩
                  · exact absurd hCZ_c hCZ0
                  · have hpZ_b : pZ.1 = pY.1 := by rw [hCY_c, hCZ_c] at hYZ_same; exact hYZ_same.symm
                    let g := (sylPermTotal n pY)⁻¹
                    have hg_mem : g ∈ HZn n := (HZn n).inv_mem (sylPermTotal_mem_HZn n pY)
                    have hcX_le : (evalWordZn (g * X * g⁻¹)).length ≤ 7 := by
                      dsimp [g]; rw [hX_eq]
                      exact (conj_inv_syl_len_zn hn rfl (fun _ _ h => by simp at h) hpY_v).1 rfl
                    have hcY_eq : (evalWordZn (g * Y * g⁻¹)).length = (evalWordZn Y).length - 2 := by
                      dsimp [g]; rw [hY_eq]
                      exact (conj_inv_syl_len_zn hn hCY hmY hpY_v).2.2.1 tY hCY_c htY_ne
                    have hcZ_le : (evalWordZn (g * Z * g⁻¹)).length ≤ (evalWordZn Z).length := by
                      dsimp [g]; rw [hZ_eq]
                      exact (conj_inv_syl_len_zn hn hCZ hmZ hpY_v).2.2.2.1 pZ tZ hCZ_c hpZ_b
                    have hLY_ge9 : 9 ≤ (evalWordZn Y).length := by
                      rw [hY_eq, ((innerMinZn_normal_form hn hCY hmY).2 hCY0).1]; omega
                    apply ZnObstructionOrCore.of_conj hn2 hg_mem
                      ((HZn n).mul_mem ((HZn n).mul_mem hrcX.mem_HZn hrcY.mem_HZn) hrcZ.mem_HZn)
                    have hconj_prod : g * (X * Y * Z) * g⁻¹ =
                        (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by group
                    rw [hconj_prod]
                    exact ih_xyz _ _ _ (hrcX.conj hg_mem) (hrcY.conj hg_mem) (hrcZ.conj hg_mem)
                      (znMeasure_lt_of_psi (by omega))
              · rcases hCZ_c : CZ with _ | ⟨pZ, tZ⟩
                · simp [hCZ_c] at hCZ2
                · have htZ_ne : tZ ≠ [] := by
                    intro h0; rw [hCZ_c, h0] at hCZ2; simp at hCZ2
                  have hpZ_v : validSyl n pZ = true := by rw [hCZ_c] at hCZ; exact isRedZn_head_valid n hCZ
                  rcases hCY_c : CY with _ | ⟨pY, tY⟩
                  · exact absurd hCY_c hCY0
                  · have hpY_b : pY.1 = pZ.1 := by rw [hCY_c, hCZ_c] at hYZ_same; exact hYZ_same
                    let g := (sylPermTotal n pZ)⁻¹
                    have hg_mem : g ∈ HZn n := (HZn n).inv_mem (sylPermTotal_mem_HZn n pZ)
                    have hcX_le : (evalWordZn (g * X * g⁻¹)).length ≤ 7 := by
                      dsimp [g]; rw [hX_eq]
                      exact (conj_inv_syl_len_zn hn rfl (fun _ _ h => by simp at h) hpZ_v).1 rfl
                    have hcZ_eq : (evalWordZn (g * Z * g⁻¹)).length = (evalWordZn Z).length - 2 := by
                      dsimp [g]; rw [hZ_eq]
                      exact (conj_inv_syl_len_zn hn hCZ hmZ hpZ_v).2.2.1 tZ hCZ_c htZ_ne
                    have hcY_le : (evalWordZn (g * Y * g⁻¹)).length ≤ (evalWordZn Y).length := by
                      dsimp [g]; rw [hY_eq]
                      exact (conj_inv_syl_len_zn hn hCY hmY hpZ_v).2.2.2.1 pY tY hCY_c hpY_b
                    have hLZ_ge9 : 9 ≤ (evalWordZn Z).length := by
                      rw [hZ_eq, ((innerMinZn_normal_form hn hCZ hmZ).2 hCZ0).1]; omega
                    apply ZnObstructionOrCore.of_conj hn2 hg_mem
                      ((HZn n).mul_mem ((HZn n).mul_mem hrcX.mem_HZn hrcY.mem_HZn) hrcZ.mem_HZn)
                    have hconj_prod : g * (X * Y * Z) * g⁻¹ =
                        (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by group
                    rw [hconj_prod]
                    exact ih_xyz _ _ _ (hrcX.conj hg_mem) (hrcY.conj hg_mem) (hrcZ.conj hg_mem)
                      (znMeasure_lt_of_psi (by omega))
            · -- Opposite `.1`: `zn_zero_coat_bridge`!
              have hsum3 : 3 ≤ CY.length + CZ.length := by
                have hy1 : 1 ≤ CY.length := List.length_pos_iff.mpr hCY0
                have hz1 : 1 ≤ CZ.length := List.length_pos_iff.mpr hCZ0
                rcases hYZ_ge2 with h2 | h2 <;> omega
              exact zn_zero_coat_bridge hn hX_eq hCY hmY hCY0 hY_eq hCZ hmZ hCZ0 hZ_eq
                hsum3 hYZ_same ih_xyz
      · -- Case 2: `CX ≠ [], CY ≠ [], CZ ≠ [], 2 ≤ CZ.length`!
        let bX := (CX.headD (false, 0)).1
        let bY := (CY.headD (false, 0)).1
        let bZ := (CZ.headD (false, 0)).1
        by_cases hall_eq : bX = bZ ∧ bY = bZ
        · -- All three `.1` equal `bZ`: peel `pZ` from `CZ` (`ΔΨ ≤ 0 + 0 - 2 = -2 < 0`)!
          rcases hCZ_c : CZ with _ | ⟨pZ, tZ⟩
          · simp [hCZ_c] at hCZ_ge2
          · have htZ_ne : tZ ≠ [] := by
              intro h0; rw [hCZ_c, h0] at hCZ_ge2; simp at hCZ_ge2
            have hpZ_v : validSyl n pZ = true := by rw [hCZ_c] at hCZ; exact isRedZn_head_valid n hCZ
            rcases hCX_c : CX with _ | ⟨pX, tX⟩
            · exact absurd hCX_c hneX
            · rcases hCY_c : CY with _ | ⟨pY, tY⟩
              · exact absurd hCY_c hneY
              · have hpX_b : pX.1 = pZ.1 := by
                  dsimp [bX, bZ] at hall_eq; rw [hCX_c, hCZ_c] at hall_eq; exact hall_eq.1
                have hpY_b : pY.1 = pZ.1 := by
                  dsimp [bY, bZ] at hall_eq; rw [hCY_c, hCZ_c] at hall_eq; exact hall_eq.2
                let g := (sylPermTotal n pZ)⁻¹
                have hg_mem : g ∈ HZn n := (HZn n).inv_mem (sylPermTotal_mem_HZn n pZ)
                have hcX_le : (evalWordZn (g * X * g⁻¹)).length ≤ (evalWordZn X).length := by
                  dsimp [g]; rw [hX_eq]
                  exact (conj_inv_syl_len_zn hn hCX hmX hpZ_v).2.2.2.1 pX tX hCX_c hpX_b
                have hcY_le : (evalWordZn (g * Y * g⁻¹)).length ≤ (evalWordZn Y).length := by
                  dsimp [g]; rw [hY_eq]
                  exact (conj_inv_syl_len_zn hn hCY hmY hpZ_v).2.2.2.1 pY tY hCY_c hpY_b
                have hcZ_eq : (evalWordZn (g * Z * g⁻¹)).length = (evalWordZn Z).length - 2 := by
                  dsimp [g]; rw [hZ_eq]
                  exact (conj_inv_syl_len_zn hn hCZ hmZ hpZ_v).2.2.1 tZ hCZ_c htZ_ne
                have hLZ_ge9 : 9 ≤ (evalWordZn Z).length := by
                  rw [hZ_eq, ((innerMinZn_normal_form hn hCZ hmZ).2 hneZ).1]; omega
                apply ZnObstructionOrCore.of_conj hn2 hg_mem
                  ((HZn n).mul_mem ((HZn n).mul_mem hrcX.mem_HZn hrcY.mem_HZn) hrcZ.mem_HZn)
                have hconj_prod : g * (X * Y * Z) * g⁻¹ =
                    (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by group
                rw [hconj_prod]
                exact ih_xyz _ _ _ (hrcX.conj hg_mem) (hrcY.conj hg_mem) (hrcZ.conj hg_mem)
                  (znMeasure_lt_of_psi (by omega))
        · -- Two of `(bX, bY, bZ)` are equal and the third is opposite (`zn_two_same_one_diff` on cyclic shift)!
          by_cases hXY : bX = bY
          · have hXZ : bX ≠ bZ := fun h => hall_eq ⟨h, hXY.symm.trans h⟩
            exact zn_two_same_one_diff hn hCX hmX hneX hX_eq hCY hmY hneY hY_eq hCZ hmZ hneZ hZ_eq
              hXY hXZ ih_xyz
          · by_cases hYZ : bY = bZ
            · apply ZnObstructionOrCore.of_rot hn2 hrcX.mem_HZn hrcY.mem_HZn hrcZ.mem_HZn
              exact zn_two_same_one_diff hn hCY hmY hneY hY_eq hCZ hmZ hneZ hZ_eq hCX hmX hneX hX_eq
                hYZ (Ne.symm hXY) (by rw [znMeasure_rot]; exact ih_xyz)
            · have hZX : bZ = bX := bool_three_pigeonhole hXY hYZ
              apply ZnObstructionOrCore.of_rot hn2 hrcX.mem_HZn hrcY.mem_HZn hrcZ.mem_HZn
              apply ZnObstructionOrCore.of_rot hn2 hrcY.mem_HZn hrcZ.mem_HZn hrcX.mem_HZn
              exact zn_two_same_one_diff hn hCZ hmZ hneZ hZ_eq hCX hmX hneX hX_eq hCY hmY hneY hY_eq
                hZX (fun h => hYZ h.symm)
                (by rw [znMeasure_rot, znMeasure_rot]; exact ih_xyz)
    -- Route `(A, B, C)` into `h_step` via at most 2 cyclic rotations!
    by_cases hCA0 : CA = []
    · have hBC2 : 2 ≤ CB.length ∨ 2 ≤ CC.length := by simp [hCA0] at hall_le1; omega
      exact h_step A B C CA CB CC iA iB iC rfl hCA hmA hA_eq hCB hmB hB_eq hCC hmC hC_eq
        (Or.inl ⟨hCA0, hBC2⟩)
    · by_cases hCB0 : CB = []
      · have hCA2 : 2 ≤ CC.length ∨ 2 ≤ CA.length := by simp [hCB0] at hall_le1; omega
        apply ZnObstructionOrCore.of_rot hn2 hA.mem_HZn hB.mem_HZn hC.mem_HZn
        exact h_step B C A CB CC CA iB iC iA (znMeasure_rot A B C)
          hCB hmB hB_eq hCC hmC hC_eq hCA hmA hA_eq (Or.inl ⟨hCB0, hCA2⟩)
      · by_cases hCC0 : CC = []
        · have hAB2 : 2 ≤ CA.length ∨ 2 ≤ CB.length := by simp [hCC0] at hall_le1; omega
          apply ZnObstructionOrCore.of_rot hn2 hA.mem_HZn hB.mem_HZn hC.mem_HZn
          apply ZnObstructionOrCore.of_rot hn2 hB.mem_HZn hC.mem_HZn hA.mem_HZn
          exact h_step C A B CC CA CB iC iA iB
            ((znMeasure_rot B C A).trans (znMeasure_rot A B C))
            hCC hmC hC_eq hCA hmA hA_eq hCB hmB hB_eq (Or.inl ⟨hCC0, hAB2⟩)
        · -- All three `CA, CB, CC ≠ []`; rotate so the last coat has length `≥ 2`!
          by_cases hCC2 : 2 ≤ CC.length
          · exact h_step A B C CA CB CC iA iB iC rfl hCA hmA hA_eq hCB hmB hB_eq hCC hmC hC_eq
              (Or.inr ⟨hCA0, hCB0, hCC0, hCC2⟩)
          · by_cases hCA2 : 2 ≤ CA.length
            · apply ZnObstructionOrCore.of_rot hn2 hA.mem_HZn hB.mem_HZn hC.mem_HZn
              exact h_step B C A CB CC CA iB iC iA (znMeasure_rot A B C)
                hCB hmB hB_eq hCC hmC hC_eq hCA hmA hA_eq (Or.inr ⟨hCB0, hCC0, hCA0, hCA2⟩)
            · have hCB2 : 2 ≤ CB.length := by omega
              apply ZnObstructionOrCore.of_rot hn2 hA.mem_HZn hB.mem_HZn hC.mem_HZn
              apply ZnObstructionOrCore.of_rot hn2 hB.mem_HZn hC.mem_HZn hA.mem_HZn
              exact h_step C A B CC CA CB iC iA iB
                ((znMeasure_rot B C A).trans (znMeasure_rot A B C))
                hCC hmC hC_eq hCA hmA hA_eq hCB hmB hB_eq (Or.inr ⟨hCC0, hCA0, hCB0, hCB2⟩)

theorem isRotEqv_singleton {α : Type} [DecidableEq α] {u : List α} {a : α}
    (h : IsRotEqv u [a]) : u = [a] := by
  have hlen := isRotEqv_length h
  have hcnt := count_of_isRotEqv h a
  rcases u with _ | ⟨x, _ | _⟩
  · simp at hlen
  · simp only [List.count_cons, List.count_nil] at hcnt
    by_cases hxa : x = a
    · subst hxa; rfl
    · simp [beq_false_of_ne hxa] at hcnt
  · simp at hlen

end AKnCoatReductionAllN
