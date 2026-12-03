import AKnZnQuotient
import AKnZnFiniteChecks

/-! The cyclically reduced forms of one and two braid-relator factors. -/

namespace AKnZnBridgeObstruction

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj)
open TheoremBAllN
open AKnTwoTAllN
open AKnThreeTAnalysis
open AKnZnQuotient
open AKnZnFiniteChecks

-- Section 3c: Antipodal `relAK` Rotations & Universal Two-`R` Obstruction (`∀ n ≥ 3`)
-- ============================================================================

def redListZn (n : ℕ) : List SylZn → List SylZn
  | [] => []
  | s :: tl => actSylList n s (redListZn n tl)

theorem isRedZn_redListZn (n : ℕ) :
    ∀ {L : List SylZn}, L.all (validSyl n) = true → isRedZn n (redListZn n L) = true
  | [], _ => rfl
  | s :: tl, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      exact isRedZn_actSylList n h.1 (isRedZn_redListZn n h.2)

theorem evalWordZn_evalSylZn_eq_redListZn (n : ℕ) :
    ∀ {L : List SylZn}, L.all (validSyl n) = true →
      evalWordZn (evalSylZn n L) = redListZn n L
  | [], _ => rfl
  | s :: tl, h => by
      simp only [List.all_cons, Bool.and_eq_true] at h
      have ih := evalWordZn_evalSylZn_eq_redListZn n h.2
      unfold evalWordZn at ih ⊢
      simp only [evalSylZn, sylPermTotal_valid n h.1]
      change actSylList n s (evalSylZn n tl (emptyRedZn n)).1 = actSylList n s (redListZn n tl)
      rw [ih]

/-- The 12 cyclic rotations of `relAK` (`0..5`) and `relAK⁻¹` (`6..11`) in `ℤ_n * ℤ_{n+1}`. -/
def rotRZn (n : ℕ) : Fin 12 → List SylZn
  | ⟨0, _⟩  => [(true, n), (false, n - 1), (true, n), (false, 1), (true, 1), (false, 1)]
  | ⟨1, _⟩  => [(false, n - 1), (true, n), (false, 1), (true, 1), (false, 1), (true, n)]
  | ⟨2, _⟩  => [(true, n), (false, 1), (true, 1), (false, 1), (true, n), (false, n - 1)]
  | ⟨3, _⟩  => [(false, 1), (true, 1), (false, 1), (true, n), (false, n - 1), (true, n)]
  | ⟨4, _⟩  => [(true, 1), (false, 1), (true, n), (false, n - 1), (true, n), (false, 1)]
  | ⟨5, _⟩  => [(false, 1), (true, n), (false, n - 1), (true, n), (false, 1), (true, 1)]
  | ⟨6, _⟩  => [(false, n - 1), (true, n), (false, n - 1), (true, 1), (false, 1), (true, 1)]
  | ⟨7, _⟩  => [(true, n), (false, n - 1), (true, 1), (false, 1), (true, 1), (false, n - 1)]
  | ⟨8, _⟩  => [(false, n - 1), (true, 1), (false, 1), (true, 1), (false, n - 1), (true, n)]
  | ⟨9, _⟩  => [(true, 1), (false, 1), (true, 1), (false, n - 1), (true, n), (false, n - 1)]
  | ⟨10, _⟩ => [(false, 1), (true, 1), (false, n - 1), (true, n), (false, n - 1), (true, 1)]
  | ⟨11, _⟩ => [(true, 1), (false, n - 1), (true, n), (false, n - 1), (true, 1), (false, 1)]

def nextRotIdx : Fin 12 → Fin 12
  | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 4 | ⟨4, _⟩ => 5 | ⟨5, _⟩ => 0
  | ⟨6, _⟩ => 7 | ⟨7, _⟩ => 8 | ⟨8, _⟩ => 9 | ⟨9, _⟩ => 10 | ⟨10, _⟩ => 11 | ⟨11, _⟩ => 6

def prevRotIdx : Fin 12 → Fin 12
  | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 2 | ⟨4, _⟩ => 3 | ⟨5, _⟩ => 4
  | ⟨6, _⟩ => 11 | ⟨7, _⟩ => 6 | ⟨8, _⟩ => 7 | ⟨9, _⟩ => 8 | ⟨10, _⟩ => 9 | ⟨11, _⟩ => 10

theorem rhoZn_relAK_rot0 {n : ℕ} (hn : 3 ≤ n) :
    rhoZn n (by omega) relAK = evalSylZn n (rotRZn n 0) ∧
    rhoZn n (by omega) relAK⁻¹ = evalSylZn n (rotRZn n 6) := by
  have hn2 : 2 ≤ n := by omega
  have hx : rhoZn n hn2 gx = sylPermTotal n (false, 1) := by
    rw [rhoZn_gx, permXZn, sylPermTotal_valid n (validSyl_unit_x hn2)]
  have hy : rhoZn n hn2 gy = sylPermTotal n (true, 1) := by
    rw [rhoZn_gy, permYZn, sylPermTotal_valid n (validSyl_unit_y (by omega))]
  have hX : rhoZn n hn2 gx⁻¹ = sylPermTotal n (false, n - 1) := by
    rw [map_inv, hx, sylPermTotal_inv (by omega)]; rfl
  have hY : rhoZn n hn2 gy⁻¹ = sylPermTotal n (true, n) := by
    rw [map_inv, hy, sylPermTotal_inv (by omega)]; rfl
  constructor
  · unfold relAK
    simp only [map_mul, hx, hy, hX, hY, rotRZn, evalSylZn, mul_one, mul_assoc]
  · have hinv : relAK⁻¹ = gx⁻¹ * gy⁻¹ * gx⁻¹ * gy * gx * gy := by unfold relAK; group
    rw [hinv]
    simp only [map_mul, hx, hy, hX, hY, rotRZn, evalSylZn, mul_one, mul_assoc]

theorem rotRZn_props {n : ℕ} (hn : 3 ≤ n) (idx : Fin 12) :
    ∃ a₀ a₁ a₂ a₃ a₄ a₅ : SylZn,
      rotRZn n idx = [a₀, a₁, a₂, a₃, a₄, a₅] ∧
      isRedZn n (rotRZn n idx) = true ∧
      (rotRZn n idx).all (validSyl n) = true ∧
      a₀.1 ≠ a₅.1 ∧ a₀.1 ≠ a₁.1 ∧ a₄.1 ≠ a₅.1 ∧
      (a₀.2 = 1 ∨ a₀.2 = modLim n a₀.1 - 1) ∧
      (a₅.2 = 1 ∨ a₅.2 = modLim n a₅.1 - 1) ∧
      hasBadSyl n [a₁, a₂, a₃, a₄] = true ∧
      (sylPermTotal n a₀)⁻¹ * evalSylZn n (rotRZn n idx) * sylPermTotal n a₀ =
        evalSylZn n (rotRZn n (nextRotIdx idx)) ∧
      sylPermTotal n a₅ * evalSylZn n (rotRZn n idx) * (sylPermTotal n a₅)⁻¹ =
        evalSylZn n (rotRZn n (prevRotIdx idx)) := by
  fin_cases idx <;>
  · dsimp only [rotRZn]
    refine ⟨_, _, _, _, _, _, rfl, ?_, ?_, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
        decide_eq_true_eq, Bool.and_eq_true]
      exact ⟨⟨⟨by omega, by omega⟩, rfl⟩, ⟨⟨by omega, by omega⟩, rfl⟩,
        ⟨⟨by omega, by omega⟩, rfl⟩, ⟨⟨by omega, by omega⟩, rfl⟩,
        ⟨⟨by omega, by omega⟩, rfl⟩, ⟨by omega, by omega⟩⟩
    · simp only [List.all_cons, List.all_nil, validSyl, modLim, Bool.false_eq_true,
        if_false, if_true, decide_eq_true_eq, Bool.and_true, Bool.and_eq_true]
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · first | (left; rfl) | (right; rfl)
    · first | (left; rfl) | (right; rfl)
    · simp only [hasBadSyl, badSylPred, List.any_cons, List.any_nil, Bool.or_false,
        Bool.false_eq_true, if_false, if_true, Bool.or_eq_true, decide_eq_true_eq,
        ne_self_iff_false, false_and, and_false, or_false, false_or]
      omega
    · simp only [nextRotIdx, evalSylZn, mul_one]; group
    · simp only [prevRotIdx, evalSylZn, mul_one]; group

/-- Single-`R` obstruction in `ℤ_n * ℤ_{n+1}` (`∀ n ≥ 3`): every `relAK^±1` has `cycRedZn ≠ []`
and `hasBadSyl n = true`. -/
theorem one_R_zn_obstruction {n : ℕ} (hn : 3 ≤ n) (pos : Bool) :
    let u := rhoZn n (by omega) (zpowBool relAK pos)
    cycRedZn n (evalWordZn u) ≠ [] ∧
    hasBadSyl n (cycRedZn n (evalWordZn u)) = true := by
  have hrel := rhoZn_relAK_rot0 hn
  let idx : Fin 12 := if pos then 0 else 6
  have hu_eq : rhoZn n (by omega) (zpowBool relAK pos) = evalSylZn n (rotRZn n idx) := by
    cases pos
    · simpa [zpowBool, idx] using hrel.2
    · simpa [zpowBool, idx] using hrel.1
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, hshape, hred, _, ha05, _, _, _, _, hbad_mid, _, _⟩ :=
    rotRZn_props hn idx
  dsimp only
  rw [hu_eq, evalWordZn_evalSylZn n hred]
  have hnone : cycStepZn n (rotRZn n idx) = none := by
    rw [hshape]
    change cycStepZn n (a₀ :: ([a₁, a₂, a₃, a₄] ++ [a₅])) = none
    rw [cycStepZn_snoc, if_neg ha05]
  rw [cycRedZn_step_none n hnone, hshape]
  refine ⟨by simp, ?_⟩
  simpa using hasBadSyl_true_of_infix n [a₀] [a₁, a₂, a₃, a₄] [a₅] hbad_mid

-- Soundness of imported zero-import short-bridge tables (`AKnZnFiniteChecks`)

private theorem all12_true_imp {f : ℕ → Bool} (h : all12 f = true) (i : Fin 12) :
    f i.1 = true := by
  unfold all12 at h
  simp only [Bool.and_eq_true] at h
  fin_cases i
  · exact h.1.1.1.1.1.1.1.1.1.1.1
  · exact h.1.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.1.2
  · exact h.1.1.1.1.1.2
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

private theorem okFinal8_iff (C : List Syl8) :
    okFinal8 C = true ↔ C = [] ∨ C.any badSyl8 = true := by
  cases C <;> simp [okFinal8]

private theorem okFinalFast_iff (n : ℕ) (C : List SylZn) :
    okFinalFast n C = true ↔ C = [] ∨ C.any (badSylFast n) = true := by
  cases C <;> simp [okFinalFast]

def shortBridgesZn (n : ℕ) : List (List SylZn) :=
  [[], [(false, 1)], [(false, n - 1)], [(false, 2)], [(false, n - 2)],
   [(true, 1)], [(true, n)], [(true, 2)], [(true, n - 1)]]

private theorem modLimFast_eq (n : ℕ) (b : Bool) :
    modLimFast n b = modLim n b := by
  cases b <;> rfl

private theorem actSylFast_eq (n : ℕ) (s : SylZn) (L : List SylZn) :
    actSylFast n s L = actSylList n s L := by
  rcases L with _ | ⟨h, t⟩
  · rfl
  · simp only [actSylFast, actSylList, modLimFast_eq]
    by_cases hb : s.1 = h.1
    · rw [(bEq_eq_true s.1 h.1).mpr hb, if_pos hb]
      dsimp only
      change (match (s.2 + h.2) % modLim n s.1 with | 0 => t | sum => (s.1, sum) :: t) = _
      rcases hs0 : (s.2 + h.2) % modLim n s.1 with _ | k
      · rfl
      · rw [if_neg (Nat.succ_ne_zero k)]; rfl
    · rw [(bEq_eq_false s.1 h.1).mpr hb, if_neg hb]

private theorem redListFast_eq (n : ℕ) :
    ∀ L : List SylZn, redListFast n L = some (redListZn n L)
  | [] => rfl
  | s :: tl => by simp only [redListFast, redListFast_eq n tl, redListZn, actSylFast_eq]

private theorem cycStepFast_eq (n : ℕ) (L : List SylZn) :
    cycStepFast n L = cycStepZn n L := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · rfl
  · rfl
  · conv_rhs => rw [← initList_append_lastElem s₂ tl, cycStepZn_snoc]
    simp only [cycStepFast, modLimFast_eq]
    let last := lastElem s₂ tl
    by_cases hb : s₁.1 = last.1
    · rw [(bEq_eq_true s₁.1 last.1).mpr hb, if_pos hb]
      dsimp only
      change (match (last.2 + s₁.2) % modLim n s₁.1 with
        | 0 => some (initList s₂ tl) | sum => some ((s₁.1, sum) :: initList s₂ tl)) = _
      rcases hs0 : (last.2 + s₁.2) % modLim n s₁.1 with _ | k
      · rfl
      · rw [if_neg (Nat.succ_ne_zero k)]; rfl
    · rw [(bEq_eq_false s₁.1 last.1).mpr hb, if_neg hb]

private theorem cycRedFastAux_eq (n : ℕ) :
    ∀ (fuel : ℕ) (L : List SylZn), cycRedFastAux n fuel L = cycRedZnAux n fuel L
  | 0, _ => rfl
  | fuel + 1, L => by
      simp only [cycRedFastAux, cycRedZnAux, cycStepFast_eq]
      cases cycStepZn n L with
      | none => rfl
      | some Lnext => exact cycRedFastAux_eq n fuel Lnext

private theorem badSylFast_eq (n : ℕ) (s : SylZn) :
    badSylFast n s = badSylPred n s := by
  rcases s with ⟨b, e⟩
  cases b
  · simp only [badSylFast, badSylPred, Bool.false_eq_true, if_false]
    by_cases h1 : e = 1
    · subst h1; rfl
    · have hnb : Nat.beq e 1 = false := Bool.eq_false_iff.mpr (fun hc => h1 (Nat.beq_eq.mp hc))
      rw [hnb, decide_eq_true h1]; rfl
  · simp only [badSylFast, badSylPred, if_true]
    have hsub : n.sub 1 = n - 1 := rfl
    rw [hsub]
    by_cases hn1 : e = n
    · subst hn1
      have hnb : Nat.beq e e = true := Nat.beq_eq.mpr rfl
      rw [hnb, Bool.true_or, decide_eq_false (by omega)]; rfl
    · have hnb1 : Nat.beq e n = false := Bool.eq_false_iff.mpr (fun hc => hn1 (Nat.beq_eq.mp hc))
      by_cases hn2 : e = n - 1
      · subst hn2
        have hnb2 : Nat.beq (n - 1) (n - 1) = true := Nat.beq_eq.mpr rfl
        rw [hnb1, hnb2, Bool.false_or, decide_eq_false (by omega)]; rfl
      · have hnb2 : Nat.beq e (n - 1) = false :=
          Bool.eq_false_iff.mpr (fun hc => hn2 (Nat.beq_eq.mp hc))
        rw [hnb1, hnb2, decide_eq_true ⟨hn1, hn2⟩]; rfl

private theorem rotRFast_eq (n : ℕ) (idx : Fin 12) :
    rotRFast n idx.1 = rotRZn n idx := by
  fin_cases idx <;> rfl

private theorem revInvFast_eq (n : ℕ) (L : List SylZn) :
    revInvFast n L = revInvZn n L := by
  unfold revInvFast revInvZn
  congr 1
  apply List.map_congr_left
  intro ⟨b, e⟩ _
  cases b <;> rfl

private theorem runOneFast_eq (n : ℕ) (i j : Fin 12) (M : List SylZn) :
    runOneFast n i.1 j.1 M =
      okFinalFast n (cycRedZn n (redListZn n (rotRZn n i ++ M ++ rotRZn n j ++ revInvZn n M))) := by
  unfold runOneFast cycRedZn
  have happ : List.append (List.append (List.append (rotRFast n i.1) M) (rotRFast n j.1))
      (revInvFast n M) = rotRZn n i ++ M ++ rotRZn n j ++ revInvZn n M := by
    rw [rotRFast_eq, rotRFast_eq, revInvFast_eq]; rfl
  rw [happ, redListFast_eq]
  dsimp only
  rw [cycRedFastAux_eq]

-- Soundness of `Exp8` symbolic reduction for all `n ≥ 6`

private def mapIntSyl (n : ℕ) (b : Bool) (z : ℤ) : SylZn :=
  (b, if 0 ≤ z then z.toNat else ((modLim n b : ℤ) + z).toNat)

private def mapSyl8 (n : ℕ) (s : Syl8) : SylZn :=
  mapIntSyl n s.1 s.2.toInt

private theorem exp8_toInt_bounds (e : Exp8) :
    1 ≤ e.toInt.natAbs ∧ e.toInt.natAbs ≤ 4 := by
  cases e <;> decide

private theorem exp8_neg_toInt (e : Exp8) :
    e.neg.toInt = -e.toInt := by
  cases e <;> rfl

private theorem addExp8_zero_toInt {e₁ e₂ : Exp8} (h : addExp8 e₁ e₂ = .zero) :
    e₁.toInt + e₂.toInt = 0 := by
  cases e₁ <;> cases e₂ <;> first | rfl | cases h

private theorem addExp8_ok_toInt {e₁ e₂ e : Exp8} (h : addExp8 e₁ e₂ = .ok e) :
    e₁.toInt + e₂.toInt = e.toInt := by
  cases e₁ <;> cases e₂ <;> cases h <;> rfl

private theorem mapIntSyl_add_mod {n : ℕ} (hn : 6 ≤ n) (b : Bool) (z₁ z₂ : ℤ)
    (hz₁ : 1 ≤ z₁.natAbs ∧ z₁.natAbs ≤ 4)
    (hz₂ : 1 ≤ z₂.natAbs ∧ z₂.natAbs ≤ 4)
    (hsum : (z₁ + z₂).natAbs ≤ 4) :
    ((mapIntSyl n b z₁).2 + (mapIntSyl n b z₂).2) % modLim n b =
      if z₁ + z₂ = 0 then 0 else (mapIntSyl n b (z₁ + z₂)).2 := by
  have hm_mod : ∀ (m : ℕ), 6 ≤ m →
      ((if 0 ≤ z₁ then z₁.toNat else ((m : ℤ) + z₁).toNat) +
        (if 0 ≤ z₂ then z₂.toNat else ((m : ℤ) + z₂).toNat)) % m =
      if z₁ + z₂ = 0 then 0
      else (if 0 ≤ z₁ + z₂ then (z₁ + z₂).toNat else ((m : ℤ) + (z₁ + z₂)).toNat) := by
    intro m hm
    split_ifs with h1 h2 h0 h12
    · exfalso; omega
    · rw [show z₁.toNat + z₂.toNat = (z₁ + z₂).toNat by omega]
      exact Nat.mod_eq_of_lt (by omega)
    · exfalso; omega
    · have hsum_m : z₁.toNat + ((m : ℤ) + z₂).toNat = m := by omega
      rw [hsum_m, Nat.mod_self]
    · have hsum_m : z₁.toNat + ((m : ℤ) + z₂).toNat = m + (z₁ + z₂).toNat := by omega
      rw [hsum_m, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · have hlt : z₁.toNat + ((m : ℤ) + z₂).toNat = ((m : ℤ) + (z₁ + z₂)).toNat := by omega
      rw [hlt]
      exact Nat.mod_eq_of_lt (by omega)
    · have hsum_m : ((m : ℤ) + z₁).toNat + z₂.toNat = m := by omega
      rw [hsum_m, Nat.mod_self]
    · have hsum_m : ((m : ℤ) + z₁).toNat + z₂.toNat = m + (z₁ + z₂).toNat := by omega
      rw [hsum_m, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · have hlt : ((m : ℤ) + z₁).toNat + z₂.toNat = ((m : ℤ) + (z₁ + z₂)).toNat := by omega
      rw [hlt]
      exact Nat.mod_eq_of_lt (by omega)
    · exfalso; omega
    · exfalso; omega
    · have hsum_m : ((m : ℤ) + z₁).toNat + ((m : ℤ) + z₂).toNat =
          m + ((m : ℤ) + (z₁ + z₂)).toNat := by omega
      rw [hsum_m, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
  dsimp only [mapIntSyl]
  have hm6 : 6 ≤ modLim n b := by cases b <;> (simp [modLim]; omega)
  exact hm_mod (modLim n b) hm6

private theorem mapSyl8_nonzero {n : ℕ} (hn : 6 ≤ n) (b : Bool) (e : Exp8) :
    (mapSyl8 n (b, e)).2 ≠ 0 := by
  have hb := exp8_toInt_bounds e
  have hm : 6 ≤ modLim n b := by cases b <;> (simp [modLim]; omega)
  dsimp [mapSyl8, mapIntSyl]
  split_ifs <;> omega

private theorem mapSyl8_redList8 {n : ℕ} (hn : 6 ≤ n) :
    ∀ {L R : List Syl8}, redList8 L = some R →
      R.map (mapSyl8 n) = redListZn n (L.map (mapSyl8 n))
  | [], R, h => by injection h with hR; subst hR; rfl
  | s :: tl, R, h => by
      simp only [redList8] at h
      rcases htl : redList8 tl with _ | ⟨R_tl⟩
      · rw [htl] at h; cases h
      · rw [htl] at h
        have ih := mapSyl8_redList8 hn htl
        simp only [List.map_cons, redListZn, ← ih]
        rcases R_tl with _ | ⟨x, xs⟩
        · simp only [actSyl8] at h
          injection h with hR; subst hR; rfl
        · rcases s with ⟨bs, es⟩
          rcases x with ⟨bx, ex⟩
          simp only [actSyl8] at h
          by_cases hb : bs = bx
          · subst hb
            have hbeq : bEq bs bs = true := (bEq_eq_true bs bs).mpr rfl
            rw [hbeq] at h; dsimp only at h
            simp only [List.map_cons, actSylList]
            have h1 : (mapSyl8 n (bs, es)).1 = (mapSyl8 n (bs, ex)).1 := rfl
            rw [if_pos h1]
            rcases hadd : addExp8 es ex with _ | ⟨e⟩ | _
            · rw [hadd] at h
              injection h with hR; subst hR
              have hz0 := addExp8_zero_toInt hadd
              have hmod := mapIntSyl_add_mod hn bs es.toInt ex.toInt
                (exp8_toInt_bounds es) (exp8_toInt_bounds ex) (by rw [hz0]; decide)
              rw [if_pos hz0] at hmod
              have hfst : (mapSyl8 n (bs, es)).1 = bs := rfl
              rw [hfst]
              unfold mapSyl8
              dsimp only
              rw [hmod]; rfl
            · rw [hadd] at h
              injection h with hR; subst hR
              have hze := addExp8_ok_toInt hadd
              have heb := exp8_toInt_bounds e
              have hne0 : es.toInt + ex.toInt ≠ 0 := by omega
              have hmod := mapIntSyl_add_mod hn bs es.toInt ex.toInt
                (exp8_toInt_bounds es) (exp8_toInt_bounds ex) (by rw [hze]; exact heb.2)
              rw [if_neg hne0, hze] at hmod
              have hnz := mapSyl8_nonzero hn bs e
              have hfst : (mapSyl8 n (bs, es)).1 = bs := rfl
              rw [hfst]
              simp only [List.map_cons]
              unfold mapSyl8 at hnz ⊢
              dsimp only at hnz ⊢
              rw [hmod, if_neg hnz]
              rfl
            · rw [hadd] at h; cases h
          · rw [(bEq_eq_false bs bx).mpr hb] at h; dsimp only at h
            injection h with hR; subst hR
            simp only [List.map_cons, actSylList]
            have hne_m : (mapSyl8 n (bs, es)).1 ≠ (mapSyl8 n (bx, ex)).1 := hb
            rw [if_neg hne_m]

private theorem mapSyl8_cycRed8Aux {n : ℕ} (hn : 6 ≤ n) :
    ∀ (fuel : ℕ) (L C : List Syl8),
      cycRed8Aux fuel L = some C →
      C.map (mapSyl8 n) = cycRedZnAux n fuel (L.map (mapSyl8 n))
  | 0, L, C, h => by injection h with hC; subst hC; rfl
  | fuel + 1, [], C, h => by injection h with hC; subst hC; rfl
  | fuel + 1, [s], C, h => by injection h with hC; subst hC; rfl
  | fuel + 1, s₁ :: s₂ :: tl, C, h => by
      simp only [cycRed8Aux] at h
      have hsp := initList_append_lastElem s₂ tl
      let mid := initList s₂ tl
      rcases hp : lastElem s₂ tl with ⟨b₂, e₂⟩
      rw [hp] at h hsp
      dsimp only at h
      have hmap_shape : (s₁ :: s₂ :: tl).map (mapSyl8 n) =
          mapSyl8 n s₁ :: (mid.map (mapSyl8 n) ++ [mapSyl8 n (b₂, e₂)]) := by
        rw [← hsp, List.map_cons, List.map_append, List.map_singleton]
      rw [hmap_shape, cycRedZnAux, cycStepZn_snoc]
      rcases s₁ with ⟨b₁, e₁⟩
      by_cases hb : b₁ = b₂
      · subst hb
        have hbeq : bEq b₁ b₁ = true := (bEq_eq_true b₁ b₁).mpr rfl
        rw [hbeq] at h; dsimp only at h
        have h1 : (mapSyl8 n (b₁, e₁)).1 = (mapSyl8 n (b₁, e₂)).1 := rfl
        rw [if_pos h1]
        have hfst : (mapSyl8 n (b₁, e₁)).1 = b₁ := rfl
        rw [hfst]
        rcases hadd : addExp8 e₂ e₁ with _ | ⟨e⟩ | _
        · rw [hadd] at h; dsimp only at h
          have hz0 := addExp8_zero_toInt hadd
          have hmod := mapIntSyl_add_mod hn b₁ e₂.toInt e₁.toInt
            (exp8_toInt_bounds e₂) (exp8_toInt_bounds e₁) (by rw [hz0]; decide)
          rw [if_pos hz0] at hmod
          unfold mapSyl8
          dsimp only
          rw [hmod, if_pos rfl]
          exact mapSyl8_cycRed8Aux hn fuel mid C h
        · rw [hadd] at h; dsimp only at h
          have hze := addExp8_ok_toInt hadd
          have heb := exp8_toInt_bounds e
          have hne0 : e₂.toInt + e₁.toInt ≠ 0 := by omega
          have hmod := mapIntSyl_add_mod hn b₁ e₂.toInt e₁.toInt
            (exp8_toInt_bounds e₂) (exp8_toInt_bounds e₁) (by rw [hze]; exact heb.2)
          rw [if_neg hne0, hze] at hmod
          have hnz := mapSyl8_nonzero hn b₁ e
          unfold mapSyl8 at hnz ⊢
          dsimp only at hnz ⊢
          rw [hmod, if_neg hnz]
          simpa [mapSyl8] using mapSyl8_cycRed8Aux hn fuel ((b₁, e) :: mid) C h
        · rw [hadd] at h; cases h
      · rw [(bEq_eq_false b₁ b₂).mpr hb] at h; dsimp only at h
        injection h with hC; subst hC
        have hne_m : (mapSyl8 n (b₁, e₁)).1 ≠ (mapSyl8 n (b₂, e₂)).1 := hb
        rw [if_neg hne_m, ← hmap_shape]

private theorem badSyl8_imp_badSylPred {n : ℕ} (hn : 6 ≤ n) {s : Syl8}
    (hb : badSyl8 s = true) :
    badSylPred n (mapSyl8 n s) = true := by
  rcases s with ⟨b, e⟩
  cases b
  · cases e <;> simp only [badSyl8] at hb
    all_goals
      first
      | exact Bool.noConfusion hb
      | (simp only [mapSyl8, mapIntSyl, Exp8.toInt, badSylPred, modLim,
           Bool.false_eq_true, if_false, decide_eq_true_eq];
         split_ifs <;> omega)
  · cases e <;> simp only [badSyl8] at hb
    all_goals
      first
      | exact Bool.noConfusion hb
      | (simp only [mapSyl8, mapIntSyl, Exp8.toInt, badSylPred, modLim,
           if_true, decide_eq_true_eq];
         split_ifs <;> exact ⟨by omega, by omega⟩)

private theorem mapSyl8_p1 (n : ℕ) (b : Bool) :
    mapSyl8 n (b, .p1) = (b, 1) := rfl

private theorem mapSyl8_p2 (n : ℕ) (b : Bool) :
    mapSyl8 n (b, .p2) = (b, 2) := rfl

private theorem mapSyl8_m1_false {n : ℕ} (hn : 1 ≤ n) :
    mapSyl8 n (false, .m1) = (false, n - 1) := by
  dsimp [mapSyl8, mapIntSyl, Exp8.toInt, modLim]; ext <;> [rfl; omega]

private theorem mapSyl8_m1_true (n : ℕ) :
    mapSyl8 n (true, .m1) = (true, n) := by
  dsimp [mapSyl8, mapIntSyl, Exp8.toInt, modLim]; ext <;> [rfl; omega]

private theorem mapSyl8_m2_false {n : ℕ} (hn : 2 ≤ n) :
    mapSyl8 n (false, .m2) = (false, n - 2) := by
  dsimp [mapSyl8, mapIntSyl, Exp8.toInt, modLim]; ext <;> [rfl; omega]

private theorem mapSyl8_m2_true {n : ℕ} (hn : 1 ≤ n) :
    mapSyl8 n (true, .m2) = (true, n - 1) := by
  dsimp [mapSyl8, mapIntSyl, Exp8.toInt, modLim]; ext <;> [rfl; omega]

private theorem short_bridge_zn_check {n : ℕ} (hn : 3 ≤ n) (i j : Fin 12) (M : List SylZn)
    (hM : M ∈ shortBridgesZn n) :
    let W := rotRZn n i ++ M ++ rotRZn n j ++ revInvZn n M
    cycRedZn n (redListZn n W) = [] ∨ hasBadSyl n (cycRedZn n (redListZn n W)) = true := by
  by_cases hn6 : 6 ≤ n
  · have hm1f := mapSyl8_m1_false (n := n) (by omega)
    have hm1t := mapSyl8_m1_true n
    have hm2f := mapSyl8_m2_false (n := n) (by omega)
    have hm2t := mapSyl8_m2_true (n := n) (by omega)
    have hrot_map : ∀ idx : Fin 12, (rotR8 idx.1).map (mapSyl8 n) = rotRZn n idx := by
      intro idx
      fin_cases idx <;>
        simp [rotR8, rotRZn, mapSyl8_p1, hm1f, hm1t]
    have hM_lift : ∃ M8 ∈ shortBridges8,
        M8.map (mapSyl8 n) = M ∧ (revInv8 M8).map (mapSyl8 n) = revInvZn n M := by
      simp only [shortBridgesZn, List.mem_cons, List.not_mem_nil, or_false] at hM
      rcases hM with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨[], by simp [shortBridges8], rfl, rfl⟩
      · refine ⟨[(false, .p1)], by simp [shortBridges8], rfl, ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, hm1f, invSylZn, modLim]
      · refine ⟨[(false, .m1)], by simp [shortBridges8], by simp [hm1f], ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, mapSyl8_p1, invSylZn, modLim]; omega
      · refine ⟨[(false, .p2)], by simp [shortBridges8], rfl, ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, hm2f, invSylZn, modLim]
      · refine ⟨[(false, .m2)], by simp [shortBridges8], by simp [hm2f], ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, mapSyl8_p2, invSylZn, modLim]; omega
      · refine ⟨[(true, .p1)], by simp [shortBridges8], rfl, ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, hm1t, invSylZn, modLim]
      · refine ⟨[(true, .m1)], by simp [shortBridges8], by simp [hm1t], ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, mapSyl8_p1, invSylZn, modLim]
      · refine ⟨[(true, .p2)], by simp [shortBridges8], rfl, ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, hm2t, invSylZn, modLim]
      · refine ⟨[(true, .m2)], by simp [shortBridges8], by simp [hm2t], ?_⟩
        simp [revInv8, revInvZn, Exp8.neg, mapSyl8_p2, invSylZn, modLim]; omega
    obtain ⟨M8, hM_mem, hM_eq, hMi_eq⟩ := hM_lift
    have hi := all12_true_imp checkShort8_true i
    have hj := all12_true_imp hi j
    have hM_ok := List.all_eq_true.mp hj M8 hM_mem
    unfold checkOne8 at hM_ok
    let W8 := rotR8 i.1 ++ M8 ++ rotR8 j.1 ++ revInv8 M8
    have hW8_eq : List.append (List.append (List.append (rotR8 i.1) M8) (rotR8 j.1)) (revInv8 M8) =
        W8 := rfl
    rw [hW8_eq] at hM_ok
    rcases hR8 : redList8 W8 with _ | ⟨R8⟩
    · rw [hR8] at hM_ok; cases hM_ok
    · rw [hR8] at hM_ok; dsimp only at hM_ok
      rcases hC8 : cycRed8Aux R8.length R8 with _ | ⟨C8⟩
      · rw [hC8] at hM_ok; cases hM_ok
      · rw [hC8] at hM_ok; dsimp only at hM_ok
        rw [okFinal8_iff] at hM_ok
        have hW_map : W8.map (mapSyl8 n) = rotRZn n i ++ M ++ rotRZn n j ++ revInvZn n M := by
          dsimp [W8]
          simp [List.map_append, hrot_map, hM_eq, hMi_eq]
        have hR_map : R8.map (mapSyl8 n) =
            redListZn n (rotRZn n i ++ M ++ rotRZn n j ++ revInvZn n M) := by
          rw [← hW_map]; exact mapSyl8_redList8 hn6 hR8
        have hC_map : C8.map (mapSyl8 n) =
            cycRedZn n (redListZn n (rotRZn n i ++ M ++ rotRZn n j ++ revInvZn n M)) := by
          unfold cycRedZn
          rw [← hR_map, List.length_map]
          exact mapSyl8_cycRed8Aux hn6 R8.length R8 C8 hC8
        rcases hM_ok with hnil | hany
        · left; rw [← hC_map, hnil]; rfl
        · right
          rw [← hC_map]
          obtain ⟨s, hs_mem, hs_bad⟩ := List.any_eq_true.mp hany
          exact List.any_eq_true.mpr ⟨mapSyl8 n s, List.mem_map_of_mem hs_mem,
            badSyl8_imp_badSylPred hn6 hs_bad⟩
  · have h345 : ∀ (k : ℕ), checkShortFast k = true → M ∈ shortBridgesZn k →
        let W := rotRZn k i ++ M ++ rotRZn k j ++ revInvZn k M
        cycRedZn k (redListZn k W) = [] ∨ hasBadSyl k (cycRedZn k (redListZn k W)) = true := by
      intro k hk hMk
      have h1 := all12_true_imp hk i
      have h2 := all12_true_imp h1 j
      have hMk' : M ∈ shortBridgesFast k := hMk
      have h3 := List.all_eq_true.mp h2 M hMk'
      rw [runOneFast_eq, okFinalFast_iff] at h3
      rcases h3 with hnil | hany
      · exact Or.inl hnil
      · right
        obtain ⟨s, hs_mem, hs_bad⟩ := List.any_eq_true.mp hany
        rw [badSylFast_eq] at hs_bad
        exact List.any_eq_true.mpr ⟨s, hs_mem, hs_bad⟩
    have hn345 : n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hn345 with rfl | rfl | rfl
    · exact h345 3 checkShortFast_3 hM
    · exact h345 4 checkShortFast_4 hM
    · exact h345 5 checkShortFast_5 hM

/-- Unified untouched-interior lemma: whenever `W_mid = s_L :: mid ++ [s_R]` (`mid ≠ []`) is reduced
with `s_L.1 = bp`, `s_R.1 = bp`, and neither `s_R + u₀` nor `u₅ + s_L` cancels to `0`, the
antipodal 4-syllable interior `[u₁, u₂, u₃, u₄]` of `u = rotRZn n idx` survives untouched inside
`cycRedZn n`, forcing `hasBadSyl n = true`. -/
private theorem untouched_u_interior_hasBadSyl {n : ℕ} (hn : 3 ≤ n) (idx : Fin 12)
    (bp : Bool) (s_L s_R : SylZn) (mid : List SylZn)
    (hmid_ne : mid ≠ [])
    (hW_red : isRedZn n (s_L :: (mid ++ [s_R])) = true)
    (hsL_b : s_L.1 = bp) (hsR_b : s_R.1 = bp)
    (hno_left : ∀ u₀ : SylZn, (rotRZn n idx).headD (false, 0) = u₀ → u₀.1 = bp →
      (s_R.2 + u₀.2) % modLim n bp ≠ 0)
    (hno_right : ∀ u₅ : SylZn, (rotRZn n idx).getLastD (false, 0) = u₅ → u₅.1 = bp →
      (u₅.2 + s_L.2) % modLim n bp ≠ 0) :
    hasBadSyl n (cycRedZn n (evalWordZn
      (evalSylZn n (rotRZn n idx) * evalSylZn n (s_L :: (mid ++ [s_R]))))) = true := by
  obtain ⟨u₀, u₁, u₂, u₃, u₄, u₅, hu_eq, hu_red, _, hu05, hu01, hu45, _, _, hbad_mid, _, _⟩ :=
    rotRZn_props hn idx
  have hu_hd : (rotRZn n idx).headD (false, 0) = u₀ := by rw [hu_eq]; rfl
  have hu_lt : (rotRZn n idx).getLastD (false, 0) = u₅ := by rw [hu_eq]; rfl
  have hsL_val : validSyl n s_L = true := isRedZn_head_valid n hW_red
  have hmid_sR_red : isRedZn n (mid ++ [s_R]) = true := isRedZn_tail n hW_red
  have hmid_red : isRedZn n mid = true := by
    rw [isRedZn_append_iff] at hmid_sR_red
    simp only [Bool.and_eq_true] at hmid_sR_red; exact hmid_sR_red.1.1
  have hsR_val : validSyl n s_R = true := by
    rw [isRedZn_append_iff] at hmid_sR_red
    simp only [Bool.and_eq_true] at hmid_sR_red; exact hmid_sR_red.1.2
  have hmid_last_ne : (mid.getLast hmid_ne).1 ≠ bp := by
    rw [isRedZn_append_iff] at hmid_sR_red
    simp only [Bool.and_eq_true] at hmid_sR_red
    have hget : mid.getLast? = some (mid.getLast hmid_ne) := List.getLast?_eq_some_getLast hmid_ne
    rw [hget, List.head?_singleton] at hmid_sR_red
    dsimp only at hmid_sR_red
    rw [hsR_b] at hmid_sR_red
    exact bne_iff_ne.mp hmid_sR_red.2
  have hsL_ne_mid0 : bp ≠ (mid.head hmid_ne).1 := by
    rcases mid with _ | ⟨m₀, mtl⟩
    · exact absurd rfl hmid_ne
    · simp only [List.cons_append, isRedZn, Bool.and_eq_true, bne_iff_ne] at hW_red
      rw [← hsL_b]; exact hW_red.1.2
  by_cases hbu0 : u₀.1 = bp
  · -- `u₀.1 = bp`, hence `u₅.1 ≠ bp = s_L.1`: zero cancellation at `u₅ · s_L`!
    have hu5_ne : u₅.1 ≠ s_L.1 := by rw [hsL_b, ← hbu0]; exact hu05.symm
    let P_list := rotRZn n idx ++ (s_L :: (mid ++ [s_R]))
    have hP_red : isRedZn n P_list = true := by
      dsimp [P_list]
      rw [isRedZn_append_iff]
      have hget_u : (rotRZn n idx).getLast? = some u₅ := by rw [hu_eq]; rfl
      simp [hu_red, hW_red, hget_u, bne_iff_ne, hu5_ne]
    rw [← evalSylZn_append, evalWordZn_evalSylZn n hP_red]
    have hP_snoc : P_list = u₀ :: (([u₁, u₂, u₃, u₄, u₅, s_L] ++ mid) ++ [s_R]) := by
      dsimp [P_list]; rw [hu_eq]; simp
    have hne_sum : (s_R.2 + u₀.2) % modLim n u₀.1 ≠ 0 := by
      rw [hbu0]; exact hno_left u₀ hu_hd hbu0
    have hstep1 : cycStepZn n P_list =
        some ((u₀.1, (s_R.2 + u₀.2) % modLim n u₀.1) :: ([u₁, u₂, u₃, u₄, u₅, s_L] ++ mid)) := by
      rw [hP_snoc, cycStepZn_snoc, if_pos (hbu0.trans hsR_b.symm), if_neg hne_sum]
    rw [cycRedZn_step_some n hstep1]
    have hsp_mid : mid = mid.dropLast ++ [mid.getLast hmid_ne] :=
      (List.dropLast_append_getLast hmid_ne).symm
    have hstep2 : cycStepZn n ((u₀.1, (s_R.2 + u₀.2) % modLim n u₀.1) ::
        ([u₁, u₂, u₃, u₄, u₅, s_L] ++ mid)) = none := by
      have hrew : [u₁, u₂, u₃, u₄, u₅, s_L] ++ mid =
          ([u₁, u₂, u₃, u₄, u₅, s_L] ++ mid.dropLast) ++ [mid.getLast hmid_ne] := by
        conv_lhs => rw [hsp_mid]
        simp
      rw [hrew, cycStepZn_snoc, if_neg (by dsimp only; rw [hbu0]; exact hmid_last_ne.symm)]
    rw [cycRedZn_step_none n hstep2]
    have hcontain : (u₀.1, (s_R.2 + u₀.2) % modLim n u₀.1) :: ([u₁, u₂, u₃, u₄, u₅, s_L] ++ mid) =
        [(u₀.1, (s_R.2 + u₀.2) % modLim n u₀.1)] ++ [u₁, u₂, u₃, u₄] ++ ([u₅, s_L] ++ mid) := by
      simp
    rw [hcontain]
    exact hasBadSyl_true_of_infix n _ _ _ hbad_mid
  · -- `u₀.1 ≠ bp`, hence `u₅.1 = bp`: `u₅ + s_L` merges into 1 nonzero syllable and `cycStepZn = none`!
    have hbu5 : u₅.1 = bp := by
      cases hu0_b : u₀.1 <;> cases hu5_b : u₅.1 <;> cases bp <;>
        first | rfl | exact absurd (hu0_b.trans hu5_b.symm) hu05 | exact absurd hu0_b hbu0
    have hne_sum : (u₅.2 + s_L.2) % modLim n bp ≠ 0 := hno_right u₅ hu_lt hbu5
    let s_m : SylZn := (bp, (u₅.2 + s_L.2) % modLim n bp)
    have hu5_val : validSyl n u₅ = true := by
      rw [hu_eq] at hu_red
      simp only [isRedZn, Bool.and_eq_true] at hu_red
      exact hu_red.2.2.2.2.2
    have hsm_val : validSyl n s_m = true := by
      have hv5 : 1 ≤ u₅.2 ∧ u₅.2 < modLim n bp := by rw [← hbu5]; exact of_decide_eq_true hu5_val
      have hlt : (u₅.2 + s_L.2) % modLim n bp < modLim n bp := Nat.mod_lt _ (by omega)
      simp only [s_m, validSyl, decide_eq_true_eq]; omega
    let P_list := [u₀, u₁, u₂, u₃, u₄] ++ (s_m :: (mid ++ [s_R]))
    have hu04_red : isRedZn n [u₀, u₁, u₂, u₃, u₄] = true := by
      rw [hu_eq] at hu_red
      simp only [isRedZn, Bool.and_eq_true] at hu_red ⊢
      exact ⟨hu_red.1, hu_red.2.1, hu_red.2.2.1, hu_red.2.2.2.1, hu_red.2.2.2.2.1.1⟩
    have hsm_tail_red : isRedZn n (s_m :: (mid ++ [s_R])) = true := by
      rcases mid with _ | ⟨m₀, mtl⟩
      · exact absurd rfl hmid_ne
      · simp only [List.head_cons] at hsL_ne_mid0
        simp only [List.cons_append] at hmid_sR_red ⊢
        simp only [isRedZn, Bool.and_eq_true]
        exact ⟨⟨hsm_val, bne_iff_ne.mpr hsL_ne_mid0⟩, hmid_sR_red⟩
    have hP_red : isRedZn n P_list = true := by
      change isRedZn n ([u₀, u₁, u₂, u₃, u₄] ++ (s_m :: (mid ++ [s_R]))) = true
      rw [isRedZn_append_iff]
      have hlast_u04 : [u₀, u₁, u₂, u₃, u₄].getLast? = some u₄ := rfl
      have hhead_sm : (s_m :: (mid ++ [s_R])).head? = some s_m := rfl
      have hu4_ne_bp : u₄.1 ≠ bp := by rw [← hbu5]; exact hu45
      rw [hlast_u04, hhead_sm, hu04_red, hsm_tail_red]
      dsimp only
      simp [bne_iff_ne, s_m, hu4_ne_bp]
    have hP_eval : evalSylZn n (rotRZn n idx) * evalSylZn n (s_L :: (mid ++ [s_R])) =
        evalSylZn n P_list := by
      rcases u₅ with ⟨bu₅, eu₅⟩
      rcases s_L with ⟨bsL, esL⟩
      dsimp only at hbu5 hsL_b; subst bu₅; subst bsL
      have hmul := sylPermTotal_mul_same_bool n bp hu5_val hsL_val
      rw [if_neg hne_sum] at hmul
      change _ = evalSylZn n ([u₀, u₁, u₂, u₃, u₄] ++ (s_m :: (mid ++ [s_R])))
      rw [hu_eq, evalSylZn_append]
      simp only [evalSylZn, mul_one]
      calc sylPermTotal n u₀ * (sylPermTotal n u₁ * (sylPermTotal n u₂ *
              (sylPermTotal n u₃ * (sylPermTotal n u₄ * sylPermTotal n (bp, eu₅))))) *
            (sylPermTotal n (bp, esL) * evalSylZn n (mid ++ [s_R]))
          = sylPermTotal n u₀ * (sylPermTotal n u₁ * (sylPermTotal n u₂ *
              (sylPermTotal n u₃ * (sylPermTotal n u₄ *
                ((sylPermTotal n (bp, eu₅) * sylPermTotal n (bp, esL)) *
                  evalSylZn n (mid ++ [s_R])))))) := by group
        _ = _ := by rw [hmul]; simp [s_m, mul_assoc]
    rw [hP_eval, evalWordZn_evalSylZn n hP_red]
    have hP_none : cycStepZn n P_list = none := by
      have hsnoc : P_list = u₀ :: (([u₁, u₂, u₃, u₄, s_m] ++ mid) ++ [s_R]) := rfl
      rw [hsnoc, cycStepZn_snoc, if_neg (by rw [hsR_b]; exact hbu0)]
    rw [cycRedZn_step_none n hP_none]
    have hcontain : P_list = [u₀] ++ [u₁, u₂, u₃, u₄] ++ (s_m :: (mid ++ [s_R])) := rfl
    rw [hcontain]
    exact hasBadSyl_true_of_infix n _ _ _ hbad_mid

/-- Single non-absorbing syllable conjugation on `rotRZn n j` produces a length-7 reduced word
`s_L :: mid_v ++ [s_R]` with `s_L.1 = q.1` and `s_R.1 = q.1`. -/
private theorem conj_rotRZn_nonabsorbing {n : ℕ} (hn : 3 ≤ n) (j : Fin 12) (q : SylZn)
    (hq : validSyl n q = true)
    (hnot_v0 : q ≠ invSylZn n ((rotRZn n j).headD (false, 0)))
    (hnot_v5 : q ≠ (rotRZn n j).getLastD (false, 0)) :
    ∃ (s_L s_R : SylZn) (mid_v : List SylZn),
      mid_v ≠ [] ∧
      isRedZn n (s_L :: (mid_v ++ [s_R])) = true ∧
      s_L.1 = q.1 ∧ s_R.1 = q.1 ∧
      sylPermTotal n q * evalSylZn n (rotRZn n j) * (sylPermTotal n q)⁻¹ =
        evalSylZn n (s_L :: (mid_v ++ [s_R])) ∧
      ((3 ≤ q.2 ∧ q.2 ≤ modLim n q.1 - 3) →
        (2 ≤ s_L.2 ∧ s_L.2 ≤ modLim n q.1 - 2) ∧
        (2 ≤ s_R.2 ∧ s_R.2 ≤ modLim n q.1 - 2)) := by
  obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅, hv_eq, hv_red, _, hv05, hv01, hv45, hv0_e, hv5_e, _, _, _⟩ :=
    rotRZn_props hn j
  have hv_hd : (rotRZn n j).headD (false, 0) = v₀ := by rw [hv_eq]; rfl
  have hv_lt : (rotRZn n j).getLastD (false, 0) = v₅ := by rw [hv_eq]; rfl
  rw [hv_hd] at hnot_v0
  rw [hv_lt] at hnot_v5
  have hq_inv : validSyl n (invSylZn n q) = true := validSyl_invSylZn n hq
  have hv0_val : validSyl n v₀ = true := by rw [hv_eq] at hv_red; exact isRedZn_head_valid n hv_red
  have hv15_red : isRedZn n [v₁, v₂, v₃, v₄, v₅] = true := by
    rw [hv_eq] at hv_red; exact isRedZn_tail n hv_red
  have hv04_red : isRedZn n [v₀, v₁, v₂, v₃, v₄] = true := by
    rw [hv_eq] at hv_red
    simp only [isRedZn, Bool.and_eq_true] at hv_red ⊢
    exact ⟨hv_red.1, hv_red.2.1, hv_red.2.2.1, hv_red.2.2.2.1, hv_red.2.2.2.2.1.1⟩
  have hv5_val : validSyl n v₅ = true := by
    rw [hv_eq] at hv_red; simp only [isRedZn, Bool.and_eq_true] at hv_red; exact hv_red.2.2.2.2.2
  by_cases hqv0 : q.1 = v₀.1
  · rcases q with ⟨bq, eq⟩
    rcases v₀ with ⟨bv₀, ev₀⟩
    dsimp only at hqv0; subst hqv0
    have hsum_ne0 : (eq + ev₀) % modLim n bq ≠ 0 := by
      intro h0
      apply hnot_v0
      have hvq : 1 ≤ eq ∧ eq < modLim n bq := of_decide_eq_true hq
      have hvv : 1 ≤ ev₀ ∧ ev₀ < modLim n bq := of_decide_eq_true hv0_val
      have hadd : eq + ev₀ = modLim n bq := by
        have hlt : eq + ev₀ < 2 * modLim n bq := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        rcases k with _ | _ | k' <;> nlinarith
      unfold invSylZn; dsimp only; ext <;> [rfl; omega]
    let s_L : SylZn := (bq, (eq + ev₀) % modLim n bq)
    let s_R : SylZn := invSylZn n (bq, eq)
    have hsL_val : validSyl n s_L = true := by
      have hvq : 1 ≤ eq ∧ eq < modLim n bq := of_decide_eq_true hq
      have hlt : (eq + ev₀) % modLim n bq < modLim n bq := Nat.mod_lt _ (by omega)
      simp only [s_L, validSyl, decide_eq_true_eq]; omega
    have hred_out : isRedZn n (s_L :: ([v₁, v₂, v₃, v₄, v₅] ++ [s_R])) = true := by
      have ht : isRedZn n ([v₁, v₂, v₃, v₄, v₅] ++ [s_R]) = true := by
        rw [isRedZn_append_iff]
        have hlast_v : [v₁, v₂, v₃, v₄, v₅].getLast? = some v₅ := rfl
        rw [hlast_v, List.head?_singleton, hv15_red, isRedZn_singleton_iff, hq_inv]
        simp [s_R, invSylZn, bne_iff_ne, hv05.symm]
      change isRedZn n (s_L :: v₁ :: ([v₂, v₃, v₄, v₅] ++ [s_R])) = true
      rw [isRedZn]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hsL_val, bne_iff_ne.mpr hv01⟩, ht⟩
    have heval_out : sylPermTotal n (bq, eq) * evalSylZn n (rotRZn n j) *
        (sylPermTotal n (bq, eq))⁻¹ = evalSylZn n (s_L :: ([v₁, v₂, v₃, v₄, v₅] ++ [s_R])) := by
      have hmul := sylPermTotal_mul_same_bool n bq hq hv0_val
      rw [if_neg hsum_ne0] at hmul
      rw [hv_eq, sylPermTotal_inv (by omega) (bq, eq), evalSylZn]
      simp only [evalSylZn, mul_one, evalSylZn_append]
      calc sylPermTotal n (bq, eq) *
            (sylPermTotal n (bq, ev₀) * (sylPermTotal n v₁ * (sylPermTotal n v₂ *
              (sylPermTotal n v₃ * (sylPermTotal n v₄ * sylPermTotal n v₅))))) *
            sylPermTotal n s_R
          = (sylPermTotal n (bq, eq) * sylPermTotal n (bq, ev₀)) *
              (sylPermTotal n v₁ * (sylPermTotal n v₂ *
                (sylPermTotal n v₃ * (sylPermTotal n v₄ * (sylPermTotal n v₅ * sylPermTotal n s_R))))) := by
                group
        _ = _ := by rw [hmul]; simp [s_L, mul_assoc]
    refine ⟨s_L, s_R, [v₁, v₂, v₃, v₄, v₅], by simp, hred_out, rfl, rfl, heval_out, ?_⟩
    intro hmid_q
    dsimp only at hv0_e hmid_q
    have hm_ge : 3 ≤ modLim n bq := by cases bq <;> (simp [modLim]; omega)
    refine ⟨?_, ?_⟩
    · dsimp [s_L]
      rcases hv0_e with h1 | hm1
      · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hm1]
        have hrew : eq + (modLim n bq - 1) = modLim n bq + (eq - 1) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    · dsimp [s_R, invSylZn]; omega
  · have hqv5 : q.1 = v₅.1 := by
      cases hq1 : q.1 <;> cases hv0_b : v₀.1 <;> cases hv5_b : v₅.1 <;>
        first | rfl | exact absurd (hv0_b.trans hv5_b.symm) hv05 | exact absurd (hq1.trans hv0_b.symm) hqv0
    rcases q with ⟨bq, eq⟩
    rcases v₅ with ⟨bv₅, ev₅⟩
    dsimp only at hqv5; subst hqv5
    have hdiff_ne0 : (ev₅ + (modLim n bq - eq)) % modLim n bq ≠ 0 := by
      intro h0
      apply hnot_v5
      have hvq : 1 ≤ eq ∧ eq < modLim n bq := of_decide_eq_true hq
      have hvv : 1 ≤ ev₅ ∧ ev₅ < modLim n bq := of_decide_eq_true hv5_val
      have hadd : ev₅ + (modLim n bq - eq) = modLim n bq := by
        have hlt : ev₅ + (modLim n bq - eq) < 2 * modLim n bq := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        rcases k with _ | _ | k' <;> nlinarith
      ext <;> [rfl; omega]
    let s_L : SylZn := (bq, eq)
    let s_R : SylZn := (bq, (ev₅ + (modLim n bq - eq)) % modLim n bq)
    have hsR_val : validSyl n s_R = true := by
      have hvv : 1 ≤ ev₅ ∧ ev₅ < modLim n bq := of_decide_eq_true hv5_val
      have hlt : (ev₅ + (modLim n bq - eq)) % modLim n bq < modLim n bq := Nat.mod_lt _ (by omega)
      simp only [s_R, validSyl, decide_eq_true_eq]; omega
    have hred_out : isRedZn n (s_L :: ([v₀, v₁, v₂, v₃, v₄] ++ [s_R])) = true := by
      have ht : isRedZn n ([v₀, v₁, v₂, v₃, v₄] ++ [s_R]) = true := by
        rw [isRedZn_append_iff]
        have hlast_v : [v₀, v₁, v₂, v₃, v₄].getLast? = some v₄ := rfl
        rw [hlast_v, List.head?_singleton, hv04_red, isRedZn_singleton_iff, hsR_val]
        simp [s_R, bne_iff_ne, hv45]
      change isRedZn n (s_L :: v₀ :: ([v₁, v₂, v₃, v₄] ++ [s_R])) = true
      rw [isRedZn]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hq, bne_iff_ne.mpr hv05.symm⟩, ht⟩
    have heval_out : sylPermTotal n (bq, eq) * evalSylZn n (rotRZn n j) *
        (sylPermTotal n (bq, eq))⁻¹ = evalSylZn n (s_L :: ([v₀, v₁, v₂, v₃, v₄] ++ [s_R])) := by
      have hmul := sylPermTotal_mul_same_bool n bq hv5_val hq_inv
      dsimp [invSylZn] at hmul
      rw [if_neg hdiff_ne0] at hmul
      rw [hv_eq, sylPermTotal_inv (by omega) (bq, eq), evalSylZn]
      simp only [evalSylZn, mul_one, invSylZn, evalSylZn_append]
      calc sylPermTotal n (bq, eq) *
            (sylPermTotal n v₀ * (sylPermTotal n v₁ * (sylPermTotal n v₂ *
              (sylPermTotal n v₃ * (sylPermTotal n v₄ * sylPermTotal n (bq, ev₅)))))) *
            sylPermTotal n (bq, modLim n bq - eq)
          = sylPermTotal n (bq, eq) *
              (sylPermTotal n v₀ * (sylPermTotal n v₁ * (sylPermTotal n v₂ *
                (sylPermTotal n v₃ * (sylPermTotal n v₄ *
                  (sylPermTotal n (bq, ev₅) * sylPermTotal n (bq, modLim n bq - eq))))))) := by group
        _ = _ := by rw [hmul]; simp [s_L, s_R, mul_assoc]
    refine ⟨s_L, s_R, [v₀, v₁, v₂, v₃, v₄], by simp, hred_out, rfl, rfl, heval_out, ?_⟩
    intro hmid_q
    dsimp only at hv5_e hmid_q
    have hm_ge : 3 ≤ modLim n bq := by cases bq <;> (simp [modLim]; omega)
    refine ⟨?_, ?_⟩
    · dsimp [s_L]; omega
    · dsimp [s_R]
      rcases hv5_e with h1 | hm1
      · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [hm1]
        have hrew : (modLim n bq - 1) + (modLim n bq - eq) =
            modLim n bq + (modLim n bq - 1 - eq) := by omega
        rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega

private theorem isRedZn_revInvZn {n : ℕ} (hn : 1 ≤ n) :
    ∀ {L : List SylZn}, isRedZn n L = true → isRedZn n (revInvZn n L) = true
  | [], _ => rfl
  | [s], hs => by
      simp only [revInvZn, List.map_cons, List.map_nil, List.reverse_singleton, isRedZn]
      rw [validSyl_invSylZn_iff hn]; exact hs
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedZn, Bool.and_eq_true] at h
      have ih := isRedZn_revInvZn hn h.2
      unfold revInvZn at ih ⊢
      have hcons_m : (s₁ :: s₂ :: tl).map (invSylZn n) =
          invSylZn n s₁ :: ((s₂ :: tl).map (invSylZn n)) := rfl
      rw [hcons_m, List.reverse_cons, isRedZn_append_iff]
      have hlast_rev : ((s₂ :: tl).map (invSylZn n)).reverse.getLast? =
          some (invSylZn n s₂) := by
        rw [List.getLast?_reverse]; rfl
      have hv1 : validSyl n (invSylZn n s₁) = true := by
        rw [validSyl_invSylZn_iff hn]; exact h.1.1
      have hne_b : ((invSylZn n s₂).1 != (invSylZn n s₁).1) = true := by
        have h12 : s₁.1 ≠ s₂.1 := bne_iff_ne.mp h.1.2
        exact bne_iff_ne.mpr h12.symm
      rw [ih, isRedZn_singleton_iff, hv1, hlast_rev, List.head?_singleton]
      exact hne_b

private theorem two_R_zn_core {n : ℕ} (hn : 3 ≤ n) :
    ∀ (k : ℕ) (G : List SylZn),
      G.length = k → isRedZn n G = true →
      ∀ (i j : Fin 12),
        let P := evalSylZn n (rotRZn n i) * evalSylZn n G *
          evalSylZn n (rotRZn n j) * (evalSylZn n G)⁻¹
        cycRedZn n (evalWordZn P) = [] ∨ hasBadSyl n (cycRedZn n (evalWordZn P)) = true := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  intro k
  induction k with
  | zero =>
      intro G hlen _ i j
      rcases G with _ | ⟨p, G_tl⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hu_all, _, _, _, _, _, _, _, _⟩ := rotRZn_props hn i
        obtain ⟨_, _, _, _, _, _, _, _, hv_all, _, _, _, _, _, _, _, _⟩ := rotRZn_props hn j
        have hP_eq : evalSylZn n (rotRZn n i) * evalSylZn n [] *
            evalSylZn n (rotRZn n j) * (evalSylZn n [])⁻¹ =
            evalSylZn n (rotRZn n i ++ [] ++ rotRZn n j ++ revInvZn n []) := by
          simp [evalSylZn, revInvZn, evalSylZn_append]
        have hall : (rotRZn n i ++ [] ++ rotRZn n j ++ revInvZn n []).all (validSyl n) = true := by
          simp [List.all_append, hu_all, hv_all, revInvZn]
        dsimp only
        rw [hP_eq, evalWordZn_evalSylZn_eq_redListZn n hall]
        exact short_bridge_zn_check hn i j [] (by simp [shortBridgesZn])
      · cases hlen
  | succ k ih_k =>
      intro G hlen hG_red i j
      obtain ⟨_, _, _, _, _, _, _, _, hu_all, _, _, _, _, _, _, _, _⟩ := rotRZn_props hn i
      obtain ⟨v₀, v₁, v₂, v₃, v₄, v₅, hv_eq, _, hv_all, _, _, _, _, _, _, hv_next, hv_prev⟩ :=
        rotRZn_props hn j
      rcases G with _ | ⟨p, G_tl⟩
      · cases hlen
      · rcases G_tl with _ | ⟨g₂, g_rest⟩
        · -- `k + 1 = 1` (`k = 0`): `G = [p]`
          have hk0 : ([] : List SylZn).length = k := by
            simp only [List.length_cons, List.length_nil] at hlen ⊢; omega
          have hp_val : validSyl n p = true := hG_red
          by_cases hp_abs_v0 : p = invSylZn n v₀
          · have hv_conj : sylPermTotal n p * evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹ =
                evalSylZn n (rotRZn n (nextRotIdx j)) := by
              rw [hp_abs_v0, ← sylPermTotal_inv hn1 v₀]; simpa using hv_next
            have hP_red : evalSylZn n (rotRZn n i) * evalSylZn n [p] *
                evalSylZn n (rotRZn n j) * (evalSylZn n [p])⁻¹ =
                evalSylZn n (rotRZn n i) * evalSylZn n [] *
                  evalSylZn n (rotRZn n (nextRotIdx j)) * (evalSylZn n [])⁻¹ := by
              simp only [evalSylZn, mul_one, inv_one]
              calc evalSylZn n (rotRZn n i) * sylPermTotal n p *
                    evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹
                  = evalSylZn n (rotRZn n i) *
                      (sylPermTotal n p * evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹) := by group
                _ = _ := by rw [hv_conj]
            dsimp only; rw [hP_red]
            exact ih_k [] hk0 rfl i (nextRotIdx j)
          · by_cases hp_abs_v5 : p = v₅
            · have hv_conj : sylPermTotal n p * evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹ =
                  evalSylZn n (rotRZn n (prevRotIdx j)) := by
                rw [hp_abs_v5]; exact hv_prev
              have hP_red : evalSylZn n (rotRZn n i) * evalSylZn n [p] *
                  evalSylZn n (rotRZn n j) * (evalSylZn n [p])⁻¹ =
                  evalSylZn n (rotRZn n i) * evalSylZn n [] *
                    evalSylZn n (rotRZn n (prevRotIdx j)) * (evalSylZn n [])⁻¹ := by
                simp only [evalSylZn, mul_one, inv_one]
                calc evalSylZn n (rotRZn n i) * sylPermTotal n p *
                      evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹
                    = evalSylZn n (rotRZn n i) *
                        (sylPermTotal n p * evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹) := by group
                  _ = _ := by rw [hv_conj]
              dsimp only; rw [hP_red]
              exact ih_k [] hk0 rfl i (prevRotIdx j)
            · -- Non-absorbing `G = [p]`
              by_cases hp_short : p.2 ≤ 2 ∨ modLim n p.1 - 2 ≤ p.2
              · have hp_mem : [p] ∈ shortBridgesZn n := by
                  rcases p with ⟨bp, ep⟩
                  have hvp : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp_val
                  dsimp only at hp_short
                  cases bp
                  · dsimp [modLim] at hvp hp_short
                    have hcases : ep = 1 ∨ ep = 2 ∨ ep = n - 2 ∨ ep = n - 1 := by omega
                    rcases hcases with rfl | rfl | rfl | rfl <;> simp [shortBridgesZn]
                  · dsimp [modLim] at hvp hp_short
                    have hcases : ep = 1 ∨ ep = 2 ∨ ep = n - 1 ∨ ep = n := by omega
                    rcases hcases with rfl | rfl | rfl | rfl <;> simp [shortBridgesZn]
                have hP_eq : evalSylZn n (rotRZn n i) * evalSylZn n [p] *
                    evalSylZn n (rotRZn n j) * (evalSylZn n [p])⁻¹ =
                    evalSylZn n (rotRZn n i ++ [p] ++ rotRZn n j ++ revInvZn n [p]) := by
                  rw [← evalSylZn_revInvZn hn1 [p]]
                  simp only [evalSylZn_append, mul_assoc]
                have hall : (rotRZn n i ++ [p] ++ rotRZn n j ++ revInvZn n [p]).all (validSyl n) = true := by
                  have hpi : validSyl n (invSylZn n p) = true := validSyl_invSylZn n hp_val
                  simp [List.all_append, hu_all, hv_all, hp_val, revInvZn, hpi]
                dsimp only
                rw [hP_eq, evalWordZn_evalSylZn_eq_redListZn n hall]
                exact short_bridge_zn_check hn i j [p] hp_mem
              · -- `3 ≤ p.2 ∧ p.2 ≤ modLim n p.1 - 3`
                have hp_mid : 3 ≤ p.2 ∧ p.2 ≤ modLim n p.1 - 3 := by omega
                obtain ⟨s_L, s_R, mid_v, hmid_ne, hWv_red, hsL_b, hsR_b, hWv_eval, hbounds⟩ :=
                  conj_rotRZn_nonabsorbing hn j p hp_val
                    (by rw [hv_eq]; exact hp_abs_v0) (by rw [hv_eq]; exact hp_abs_v5)
                obtain ⟨hsL_bds, hsR_bds⟩ := hbounds hp_mid
                have hP_eq : evalSylZn n (rotRZn n i) * evalSylZn n [p] *
                    evalSylZn n (rotRZn n j) * (evalSylZn n [p])⁻¹ =
                    evalSylZn n (rotRZn n i) * evalSylZn n (s_L :: (mid_v ++ [s_R])) := by
                  have hp1 : evalSylZn n [p] = sylPermTotal n p := by simp [evalSylZn]
                  rw [hp1]
                  calc evalSylZn n (rotRZn n i) * sylPermTotal n p *
                        evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹
                      = evalSylZn n (rotRZn n i) *
                          (sylPermTotal n p * evalSylZn n (rotRZn n j) * (sylPermTotal n p)⁻¹) := by
                            group
                    _ = _ := by rw [hWv_eval]
                dsimp only; right; rw [hP_eq]
                have hm_ge : 3 ≤ modLim n p.1 := by cases p.1 <;> (simp [modLim]; omega)
                obtain ⟨u₀, u₁, u₂, u₃, u₄, u₅, hu_eq, _, _, _, _, _, hu0_c, hu5_c, _, _, _⟩ :=
                  rotRZn_props hn i
                refine untouched_u_interior_hasBadSyl hn i p.1 s_L s_R mid_v
                  hmid_ne hWv_red hsL_b hsR_b ?_ ?_
                · intro u₀' hu0_hd hu0_b
                  rw [hu_eq] at hu0_hd; dsimp [List.headD] at hu0_hd; subst hu0_hd
                  rw [hu0_b] at hu0_c
                  rcases hu0_c with h1 | hm1
                  · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [hm1]
                    have hrew : s_R.2 + (modLim n p.1 - 1) = modLim n p.1 + (s_R.2 - 1) := by omega
                    rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
                · intro u₅' hu5_lt hu5_b
                  rw [hu_eq] at hu5_lt; dsimp [List.getLastD] at hu5_lt; subst hu5_lt
                  rw [hu5_b] at hu5_c
                  rcases hu5_c with h1 | hm1
                  · rw [h1, Nat.mod_eq_of_lt (by omega)]; omega
                  · rw [hm1]
                    have hrew : (modLim n p.1 - 1) + s_L.2 = modLim n p.1 + (s_L.2 - 1) := by omega
                    rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
        · -- `G = p :: g₂ :: g_rest` (`k + 1 ≥ 2`)
          have hsp_G : g₂ :: g_rest = (g₂ :: g_rest).dropLast ++
              [(g₂ :: g_rest).getLast (List.cons_ne_nil g₂ g_rest)] :=
            (List.dropLast_append_getLast (List.cons_ne_nil g₂ g_rest)).symm
          let g_mid := (g₂ :: g_rest).dropLast
          let q := (g₂ :: g_rest).getLast (List.cons_ne_nil g₂ g_rest)
          let G_init := p :: g_mid
          have hG_split : p :: g₂ :: g_rest = G_init ++ [q] := by
            dsimp [G_init]; rw [← hsp_G]
          have hG_init_red : isRedZn n G_init = true := by
            rw [hG_split, isRedZn_append_iff] at hG_red
            simp only [Bool.and_eq_true] at hG_red; exact hG_red.1.1
          have hq_val : validSyl n q = true := by
            rw [hG_split, isRedZn_append_iff] at hG_red
            simp only [Bool.and_eq_true] at hG_red; exact hG_red.1.2
          have hG_init_len : G_init.length = k := by
            rw [hG_split, List.length_append, List.length_singleton] at hlen; omega
          by_cases hq_abs_v0 : q = invSylZn n v₀
          · have hv_conj : sylPermTotal n q * evalSylZn n (rotRZn n j) * (sylPermTotal n q)⁻¹ =
                evalSylZn n (rotRZn n (nextRotIdx j)) := by
              rw [hq_abs_v0, ← sylPermTotal_inv hn1 v₀]; simpa using hv_next
            have hP_red : evalSylZn n (rotRZn n i) * evalSylZn n (p :: g₂ :: g_rest) *
                evalSylZn n (rotRZn n j) * (evalSylZn n (p :: g₂ :: g_rest))⁻¹ =
                evalSylZn n (rotRZn n i) * evalSylZn n G_init *
                  evalSylZn n (rotRZn n (nextRotIdx j)) * (evalSylZn n G_init)⁻¹ := by
              rw [hG_split, evalSylZn_append]
              simp only [evalSylZn, mul_one]
              calc evalSylZn n (rotRZn n i) * (evalSylZn n G_init * sylPermTotal n q) *
                    evalSylZn n (rotRZn n j) * (evalSylZn n G_init * sylPermTotal n q)⁻¹
                  = evalSylZn n (rotRZn n i) * evalSylZn n G_init *
                      (sylPermTotal n q * evalSylZn n (rotRZn n j) * (sylPermTotal n q)⁻¹) *
                      (evalSylZn n G_init)⁻¹ := by group
                _ = _ := by rw [hv_conj]
            dsimp only; rw [hP_red]
            exact ih_k G_init hG_init_len hG_init_red i (nextRotIdx j)
          · by_cases hq_abs_v5 : q = v₅
            · have hv_conj : sylPermTotal n q * evalSylZn n (rotRZn n j) * (sylPermTotal n q)⁻¹ =
                  evalSylZn n (rotRZn n (prevRotIdx j)) := by
                rw [hq_abs_v5]; exact hv_prev
              have hP_red : evalSylZn n (rotRZn n i) * evalSylZn n (p :: g₂ :: g_rest) *
                  evalSylZn n (rotRZn n j) * (evalSylZn n (p :: g₂ :: g_rest))⁻¹ =
                  evalSylZn n (rotRZn n i) * evalSylZn n G_init *
                    evalSylZn n (rotRZn n (prevRotIdx j)) * (evalSylZn n G_init)⁻¹ := by
                rw [hG_split, evalSylZn_append]
                simp only [evalSylZn, mul_one]
                calc evalSylZn n (rotRZn n i) * (evalSylZn n G_init * sylPermTotal n q) *
                      evalSylZn n (rotRZn n j) * (evalSylZn n G_init * sylPermTotal n q)⁻¹
                    = evalSylZn n (rotRZn n i) * evalSylZn n G_init *
                        (sylPermTotal n q * evalSylZn n (rotRZn n j) * (sylPermTotal n q)⁻¹) *
                        (evalSylZn n G_init)⁻¹ := by group
                  _ = _ := by rw [hv_conj]
              dsimp only; rw [hP_red]
              exact ih_k G_init hG_init_len hG_init_red i (prevRotIdx j)
            · -- Check absorption on the left (`p` into `rotRZn n i`)
              obtain ⟨u₀, u₁, u₂, u₃, u₄, u₅, hu_eq, _, _, _, _, _, _, _, _, hu_nxt, hu_prv⟩ :=
                rotRZn_props hn i
              have hG_tl_red : isRedZn n (g₂ :: g_rest) = true := isRedZn_tail n hG_red
              have hG_tl_len : (g₂ :: g_rest).length = k := by simp at hlen; exact hlen
              by_cases hp_abs_u0 : p = u₀
              · let P_cur := evalSylZn n (rotRZn n i) * evalSylZn n (p :: g₂ :: g_rest) *
                  evalSylZn n (rotRZn n j) * (evalSylZn n (p :: g₂ :: g_rest))⁻¹
                let P_nxt := evalSylZn n (rotRZn n (nextRotIdx i)) * evalSylZn n (g₂ :: g_rest) *
                  evalSylZn n (rotRZn n j) * (evalSylZn n (g₂ :: g_rest))⁻¹
                have hconj_p : (sylPermTotal n p)⁻¹ * P_cur * sylPermTotal n p = P_nxt := by
                  dsimp [P_cur, P_nxt]
                  rw [evalSylZn]
                  calc (sylPermTotal n p)⁻¹ *
                        (evalSylZn n (rotRZn n i) * (sylPermTotal n p * evalSylZn n (g₂ :: g_rest)) *
                          evalSylZn n (rotRZn n j) *
                          (sylPermTotal n p * evalSylZn n (g₂ :: g_rest))⁻¹) *
                        sylPermTotal n p
                      = ((sylPermTotal n p)⁻¹ * evalSylZn n (rotRZn n i) * sylPermTotal n p) *
                          evalSylZn n (g₂ :: g_rest) * evalSylZn n (rotRZn n j) *
                          (evalSylZn n (g₂ :: g_rest))⁻¹ := by group
                    _ = _ := by rw [hp_abs_u0, hu_nxt]
                have hP_mem : P_cur ∈ HZn n :=
                  (HZn n).mul_mem ((HZn n).mul_mem ((HZn n).mul_mem (evalSylZn_mem_HZn n _)
                    (evalSylZn_mem_HZn n _)) (evalSylZn_mem_HZn n _))
                    ((HZn n).inv_mem (evalSylZn_mem_HZn n _))
                have hrot := isRotEqv_cycRedZn_conj_HZn hn2
                  ((HZn n).inv_mem (sylPermTotal_mem_HZn n p)) hP_mem
                rw [inv_inv, hconj_p] at hrot
                have ih := ih_k (g₂ :: g_rest) hG_tl_len hG_tl_red (nextRotIdx i) j
                dsimp only at ih ⊢
                change cycRedZn n (evalWordZn P_cur) = [] ∨ hasBadSyl n (cycRedZn n (evalWordZn P_cur)) = true
                rcases ih with hnil | hbad
                · left
                  have hlen0 := isRotEqv_length hrot
                  rw [hnil] at hlen0
                  exact List.eq_nil_of_length_eq_zero hlen0.symm
                · right
                  rw [← hasBadSyl_of_isRotEqv n hrot]; exact hbad
              · by_cases hp_abs_u5 : p = invSylZn n u₅
                · let P_cur := evalSylZn n (rotRZn n i) * evalSylZn n (p :: g₂ :: g_rest) *
                    evalSylZn n (rotRZn n j) * (evalSylZn n (p :: g₂ :: g_rest))⁻¹
                  let P_prv := evalSylZn n (rotRZn n (prevRotIdx i)) * evalSylZn n (g₂ :: g_rest) *
                    evalSylZn n (rotRZn n j) * (evalSylZn n (g₂ :: g_rest))⁻¹
                  have hu5_val : validSyl n u₅ = true := by
                    rw [hu_eq] at hu_all
                    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hu_all
                    exact hu_all.2.2.2.2.2
                  have hp_inv_u5 : (sylPermTotal n p)⁻¹ = sylPermTotal n u₅ := by
                    rw [hp_abs_u5, sylPermTotal_inv hn1, invSylZn_involutive n hu5_val]
                  have hconj_p : (sylPermTotal n p)⁻¹ * P_cur * sylPermTotal n p = P_prv := by
                    dsimp [P_cur, P_prv]
                    rw [evalSylZn]
                    calc (sylPermTotal n p)⁻¹ *
                          (evalSylZn n (rotRZn n i) * (sylPermTotal n p * evalSylZn n (g₂ :: g_rest)) *
                            evalSylZn n (rotRZn n j) *
                            (sylPermTotal n p * evalSylZn n (g₂ :: g_rest))⁻¹) *
                          sylPermTotal n p
                        = ((sylPermTotal n p)⁻¹ * evalSylZn n (rotRZn n i) *
                            ((sylPermTotal n p)⁻¹)⁻¹) *
                            evalSylZn n (g₂ :: g_rest) * evalSylZn n (rotRZn n j) *
                            (evalSylZn n (g₂ :: g_rest))⁻¹ := by group
                      _ = _ := by rw [hp_inv_u5, hu_prv]
                  have hP_mem : P_cur ∈ HZn n :=
                    (HZn n).mul_mem ((HZn n).mul_mem ((HZn n).mul_mem (evalSylZn_mem_HZn n _)
                      (evalSylZn_mem_HZn n _)) (evalSylZn_mem_HZn n _))
                      ((HZn n).inv_mem (evalSylZn_mem_HZn n _))
                  have hrot := isRotEqv_cycRedZn_conj_HZn hn2
                    ((HZn n).inv_mem (sylPermTotal_mem_HZn n p)) hP_mem
                  rw [inv_inv, hconj_p] at hrot
                  have ih := ih_k (g₂ :: g_rest) hG_tl_len hG_tl_red (prevRotIdx i) j
                  dsimp only at ih ⊢
                  change cycRedZn n (evalWordZn P_cur) = [] ∨ hasBadSyl n (cycRedZn n (evalWordZn P_cur)) = true
                  rcases ih with hnil | hbad
                  · left
                    have hlen0 := isRotEqv_length hrot
                    rw [hnil] at hlen0
                    exact List.eq_nil_of_length_eq_zero hlen0.symm
                  · right
                    rw [← hasBadSyl_of_isRotEqv n hrot]; exact hbad
                · -- Neither `p` nor `q` absorbs, and `G = G_init ++ [q]` with `G_init = p :: g_mid`!
                  obtain ⟨s_vL, s_vR, mid_v, _, hWq_red, hsvL_b, hsvR_b, hWq_eval, _⟩ :=
                    conj_rotRZn_nonabsorbing hn j q hq_val
                      (by rw [hv_eq]; exact hq_abs_v0) (by rw [hv_eq]; exact hq_abs_v5)
                  let W_q := s_vL :: (mid_v ++ [s_vR])
                  have hG_init_ne : G_init ≠ [] := List.cons_ne_nil p g_mid
                  have hG_last_ne_q : (G_init.getLast hG_init_ne).1 ≠ q.1 := by
                    rw [hG_split, isRedZn_append_iff] at hG_red
                    simp only [Bool.and_eq_true] at hG_red
                    have hget : G_init.getLast? = some (G_init.getLast hG_init_ne) :=
                      List.getLast?_eq_some_getLast hG_init_ne
                    rw [hget, List.head?_singleton] at hG_red
                    dsimp only at hG_red
                    exact bne_iff_ne.mp hG_red.2
                  have hrev_red : isRedZn n (revInvZn n G_init) = true :=
                    isRedZn_revInvZn hn1 hG_init_red
                  have hrev_head : (revInvZn n G_init).head? =
                      some (invSylZn n (G_init.getLast hG_init_ne)) := by
                    unfold revInvZn
                    have hne_m : (G_init.map (invSylZn n)).reverse ≠ [] := by simp [G_init]
                    rw [List.head?_eq_some_head hne_m, List.head_reverse]
                    have hgl : (G_init.map (invSylZn n)).getLast (by simp [G_init]) =
                        invSylZn n (G_init.getLast hG_init_ne) := by
                      simp [List.getLast_map]
                    exact congrArg some hgl
                  let mid_big := g_mid ++ W_q ++ (revInvZn n g_mid)
                  have hW_tot_eq : G_init ++ W_q ++ revInvZn n G_init =
                      p :: (mid_big ++ [invSylZn n p]) := by
                    dsimp [G_init, mid_big, revInvZn]
                    simp only [List.reverse_cons, List.append_assoc]
                  have hW_tot_red : isRedZn n (p :: (mid_big ++ [invSylZn n p])) = true := by
                    rw [← hW_tot_eq, isRedZn_append_iff, isRedZn_append_iff]
                    have hget_G : G_init.getLast? = some (G_init.getLast hG_init_ne) :=
                      List.getLast?_eq_some_getLast hG_init_ne
                    have hhead_Wq : W_q.head? = some s_vL := rfl
                    have hget_GW : (G_init ++ W_q).getLast? = some s_vR := by
                      rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s_vL _)]
                      have h1 : s_vL :: (mid_v ++ [s_vR]) = (s_vL :: mid_v) ++ [s_vR] := rfl
                      rw [h1, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil s_vR [])]
                      rfl
                    have hb1 : ((G_init.getLast hG_init_ne).1 != s_vL.1) = true := by
                      rw [hsvL_b]; exact bne_iff_ne.mpr hG_last_ne_q
                    have hb2 : (s_vR.1 != (invSylZn n (G_init.getLast hG_init_ne)).1) = true := by
                      rw [hsvR_b]; exact bne_iff_ne.mpr hG_last_ne_q.symm
                    rw [hget_G, hhead_Wq, hget_GW, hrev_head, hG_init_red, hWq_red, hrev_red]
                    dsimp only
                    simp [hb1, hb2]
                  have hW_tot_eval : evalSylZn n (p :: g₂ :: g_rest) *
                      evalSylZn n (rotRZn n j) * (evalSylZn n (p :: g₂ :: g_rest))⁻¹ =
                      evalSylZn n (p :: (mid_big ++ [invSylZn n p])) := by
                    rw [← hW_tot_eq, evalSylZn_append, evalSylZn_append, evalSylZn_revInvZn hn1,
                      hG_split, evalSylZn_append]
                    simp only [evalSylZn, mul_one]
                    calc (evalSylZn n G_init * sylPermTotal n q) *
                          evalSylZn n (rotRZn n j) * (evalSylZn n G_init * sylPermTotal n q)⁻¹
                        = evalSylZn n G_init *
                            (sylPermTotal n q * evalSylZn n (rotRZn n j) * (sylPermTotal n q)⁻¹) *
                            (evalSylZn n G_init)⁻¹ := by group
                      _ = _ := by rw [hWq_eval]
                  have hP_eq : evalSylZn n (rotRZn n i) * evalSylZn n (p :: g₂ :: g_rest) *
                      evalSylZn n (rotRZn n j) * (evalSylZn n (p :: g₂ :: g_rest))⁻¹ =
                      evalSylZn n (rotRZn n i) * evalSylZn n (p :: (mid_big ++ [invSylZn n p])) := by
                    calc evalSylZn n (rotRZn n i) * evalSylZn n (p :: g₂ :: g_rest) *
                          evalSylZn n (rotRZn n j) * (evalSylZn n (p :: g₂ :: g_rest))⁻¹
                        = evalSylZn n (rotRZn n i) *
                            (evalSylZn n (p :: g₂ :: g_rest) * evalSylZn n (rotRZn n j) *
                              (evalSylZn n (p :: g₂ :: g_rest))⁻¹) := by group
                      _ = _ := by rw [hW_tot_eval]
                  have hp_val : validSyl n p = true := isRedZn_head_valid n hG_init_red
                  have hm_ge : 3 ≤ modLim n p.1 := by cases p.1 <;> (simp [modLim]; omega)
                  dsimp only; right; rw [hP_eq]
                  refine untouched_u_interior_hasBadSyl hn i p.1 p (invSylZn n p) mid_big
                    (by dsimp [mid_big, W_q]; simp) hW_tot_red rfl rfl ?_ ?_
                  · intro u₀' hu0_hd hu0_b
                    rw [hu_eq] at hu0_hd; dsimp [List.headD] at hu0_hd; rcases hu0_hd with rfl
                    intro h0
                    apply hp_abs_u0
                    have hvp : 1 ≤ p.2 ∧ p.2 < modLim n p.1 := of_decide_eq_true hp_val
                    have hu0_v : validSyl n u₀ = true := by
                      rw [hu_eq] at hu_all; simp only [List.all_cons, Bool.and_eq_true] at hu_all
                      exact hu_all.1
                    have hvu : 1 ≤ u₀.2 ∧ u₀.2 < modLim n p.1 := by
                      rw [← hu0_b]; exact of_decide_eq_true hu0_v
                    dsimp [invSylZn] at h0
                    have hadd : (modLim n p.1 - p.2) + u₀.2 = modLim n p.1 := by
                      have hlt : (modLim n p.1 - p.2) + u₀.2 < 2 * modLim n p.1 := by omega
                      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
                      rcases m with _ | _ | m' <;> nlinarith
                    rcases p with ⟨bp, ep⟩; rcases u₀ with ⟨bu, eu⟩
                    dsimp only at hu0_b hadd hm_ge hvp hvu; subst hu0_b
                    ext <;> [rfl; (dsimp only; omega)]
                  · intro u₅' hu5_lt hu5_b
                    rw [hu_eq] at hu5_lt; dsimp [List.getLastD] at hu5_lt; rcases hu5_lt with rfl
                    intro h0
                    apply hp_abs_u5
                    have hvp : 1 ≤ p.2 ∧ p.2 < modLim n p.1 := of_decide_eq_true hp_val
                    have hu5_v : validSyl n u₅ = true := by
                      rw [hu_eq] at hu_all
                      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hu_all
                      exact hu_all.2.2.2.2.2
                    have hvu : 1 ≤ u₅.2 ∧ u₅.2 < modLim n p.1 := by
                      rw [← hu5_b]; exact of_decide_eq_true hu5_v
                    have hadd : u₅.2 + p.2 = modLim n p.1 := by
                      have hlt : u₅.2 + p.2 < 2 * modLim n p.1 := by omega
                      obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero h0
                      rcases m with _ | _ | m' <;> nlinarith
                    rcases p with ⟨bp, ep⟩; rcases u₅ with ⟨bu, eu⟩
                    dsimp only at hu5_b hadd hm_ge hvp hvu; subst hu5_b
                    unfold invSylZn; ext <;> [rfl; (dsimp only; omega)]

/-- **Universal Two-`R` Obstruction in `ℤ_n * ℤ_{n+1}` (`∀ n ≥ 3`):**
For any `pos₁ pos₂ : Bool` and any `g ∈ HZn n`, let
`W = rhoZn n _ (zpowBool relAK pos₁) * g * rhoZn n _ (zpowBool relAK pos₂) * g⁻¹`.
Then either `cycRedZn n (evalWordZn W) = []` or `hasBadSyl n (cycRedZn n (evalWordZn W)) = true`. -/
theorem two_R_zn_obstruction {n : ℕ} (hn : 3 ≤ n) (pos₁ pos₂ : Bool)
    {g : Equiv.Perm (RedZn n)} (hg : g ∈ HZn n) :
    let W := rhoZn n (by omega) (zpowBool relAK pos₁) * g *
      rhoZn n (by omega) (zpowBool relAK pos₂) * g⁻¹
    cycRedZn n (evalWordZn W) = [] ∨ hasBadSyl n (cycRedZn n (evalWordZn W)) = true := by
  have hrel := rhoZn_relAK_rot0 hn
  let i : Fin 12 := if pos₁ then 0 else 6
  let j : Fin 12 := if pos₂ then 0 else 6
  have hi : rhoZn n (by omega) (zpowBool relAK pos₁) = evalSylZn n (rotRZn n i) := by
    cases pos₁ <;> [exact hrel.2; exact hrel.1]
  have hj : rhoZn n (by omega) (zpowBool relAK pos₂) = evalSylZn n (rotRZn n j) := by
    cases pos₂ <;> [exact hrel.2; exact hrel.1]
  have hg_eq : g = evalSylZn n (evalWordZn g) := (evalSylZn_evalWordZn n hg).symm
  dsimp only
  rw [hi, hj, hg_eq]
  exact two_R_zn_core hn (evalWordZn g).length (evalWordZn g) rfl (evalWordZn_isRedZn g) i j

end AKnZnBridgeObstruction
