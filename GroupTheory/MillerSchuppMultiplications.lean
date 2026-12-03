import CommutatorBound
import MillerSchupp
import Bluepug.FastWords
import Mathlib.Data.ZMod.Basic

/-! Every reduction of MS(n) with n positive has an odd number of multiplications, at least three. -/
namespace MillerSchuppMultiplications

open AC Bluepug Function MillerSchupp CommutatorBound

@[simp] theorem expSum_one {n : ℕ} (k : Fin n) : expSum k (1 : Word n) = 0 := by
  simp [expSum]

theorem expSum_pow {n : ℕ} (k : Fin n) (w : Word n) (m : ℕ) :
    expSum k (w ^ m) = (m : ℤ) * expSum k w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, expSum_mul, ih]
    push_cast
    ring
abbrev Q2 := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

def toQ2 (q : Q) : Q2 := (q.1, q.2.1, q.2.2.1, q.2.2.2)

def detQ2 (z : Q2) : ZMod 2 := z.1 * z.2.2.2 - z.2.1 * z.2.2.1

/-- `false` on the 3-element alternating subgroup `A₃ ≤ GL₂(𝔽₂)`, `true` on the 3 transpositions. -/
def oddPermQ2 (z : Q2) : Bool :=
  decide (z = (0, 1, 1, 0) ∨ z = (1, 1, 0, 1) ∨ z = (1, 0, 1, 1))

def opQ2 (m : ℕ) (z : Q2) : Q2 :=
  if m = 0 then (-z.1, -z.2.1, z.2.2.1, z.2.2.2)
  else if m = 1 then (z.1, z.2.1, -z.2.2.1, -z.2.2.2)
  else if m = 2 then (z.1 + z.2.2.1, z.2.1 + z.2.2.2, z.2.2.1, z.2.2.2)
  else if m = 3 then (z.1 - z.2.2.1, z.2.1 - z.2.2.2, z.2.2.1, z.2.2.2)
  else if m = 4 then (z.1, z.2.1, z.2.2.1 + z.1, z.2.2.2 + z.2.1)
  else if m = 5 then (z.1, z.2.1, z.2.2.1 - z.1, z.2.2.2 - z.2.1)
  else z

theorem toQ2_opQ (m : ℕ) (q : Q) : toQ2 (opQ m q) = opQ2 m (toQ2 q) := by
  obtain ⟨a, b, c, d⟩ := q
  unfold opQ opQ2 toQ2
  split_ifs <;> simp

theorem detQ2_toQ2 (q : Q) : detQ2 (toQ2 q) = (detQ q : ZMod 2) := by
  obtain ⟨a, b, c, d⟩ := q
  simp [detQ2, toQ2, detQ]

theorem detQ2_opQ2 (m : ℕ) (z : Q2) : detQ2 (opQ2 m z) = detQ2 z := by
  by_cases hm : m < 6
  · have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> (revert z; decide)
  · have hop : opQ2 m z = z := by unfold opQ2; split_ifs <;> first | rfl | omega
    rw [hop]

theorem oddPermQ2_inv0 : ∀ z : Q2, detQ2 z = 1 → oddPermQ2 (opQ2 0 z) = oddPermQ2 z := by decide
theorem oddPermQ2_inv1 : ∀ z : Q2, detQ2 z = 1 → oddPermQ2 (opQ2 1 z) = oddPermQ2 z := by decide
theorem oddPermQ2_mul2 : ∀ z : Q2, detQ2 z = 1 → oddPermQ2 (opQ2 2 z) = !oddPermQ2 z := by decide
theorem oddPermQ2_mul3 : ∀ z : Q2, detQ2 z = 1 → oddPermQ2 (opQ2 3 z) = !oddPermQ2 z := by decide
theorem oddPermQ2_mul4 : ∀ z : Q2, detQ2 z = 1 → oddPermQ2 (opQ2 4 z) = !oddPermQ2 z := by decide
theorem oddPermQ2_mul5 : ∀ z : Q2, detQ2 z = 1 → oddPermQ2 (opQ2 5 z) = !oddPermQ2 z := by decide

theorem oddPermQ2_step (m : ℕ) (z : Q2) (hz : detQ2 z = 1) :
    oddPermQ2 (opQ2 m z) = (if 2 ≤ m ∧ m < 6 then !oddPermQ2 z else oddPermQ2 z) := by
  by_cases hm2 : 2 ≤ m ∧ m < 6
  · have hcases : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · simp [oddPermQ2_mul2 z hz]
    · simp [oddPermQ2_mul3 z hz]
    · simp [oddPermQ2_mul4 z hz]
    · simp [oddPermQ2_mul5 z hz]
  · by_cases hm01 : m = 0 ∨ m = 1
    · rcases hm01 with rfl | rfl
      · simp [oddPermQ2_inv0 z hz]
      · simp [oddPermQ2_inv1 z hz]
    · have hop : opQ2 m z = z := by unfold opQ2; split_ifs <;> first | rfl | omega
      simp [hm2, hop]

theorem detQ_opQ_sign (m : ℕ) (q : Q) :
    detQ (opQ m q) = if m < 2 then -detQ q else detQ q := by
  obtain ⟨a, b, c, d⟩ := q
  unfold opQ detQ
  split_ifs <;> first | omega | ring

/-- Combined Nielsen parity bit `chiQ q`: `true` iff `(det = -1) xor oddPermQ2(q mod 2)`.
Flips on every matrix move `0..5` whenever `(detQ q : ZMod 2) = 1`. -/
theorem detQ_pm_one_of_applyQ {q : Q} {ms : List ℕ} (h : applyQ q ms = Qone) :
    detQ q = 1 ∨ detQ q = -1 := by
  induction ms generalizing q with
  | nil => simp only [applyQ] at h; subst h; left; decide
  | cons m ms ih =>
    rcases ih h with h1 | h1 <;> rw [detQ_opQ_sign] at h1 <;> split_ifs at h1 <;> omega

def isMultMove (m : ℕ) : Bool := decide (2 ≤ m ∧ m < 6)

/-- **`A6` (Multiplication-Count Parity Theorem along AC Routes):**
Along any `ac-r2-v1` route from `R` to `standard 2`, the parity of multiplications (`2..5`)
equals `oddPermQ2 (toQ2 (expQ R))`. -/
theorem route_mult_parity {R : Relators 2} {ms : List ℕ}
    (h : applyRoute R ms = standard 2) :
    decide ((ms.filter isMultMove).length % 2 = 1) =
      oddPermQ2 (toQ2 (expQ R)) := by
  have hdet_pm : detQ (expQ R) = 1 ∨ detQ (expQ R) = -1 := by
    have := expQ_applyRoute R ms
    rw [h, expQ_standard] at this
    exact detQ_pm_one_of_applyQ this.symm
  have hz0 : detQ2 (toQ2 (expQ R)) = 1 := by
    rw [detQ2_toQ2]
    rcases hdet_pm with hd | hd <;> rw [hd] <;> decide
  have hgen : ∀ (S : Relators 2) (L : List ℕ),
      detQ2 (toQ2 (expQ S)) = 1 →
      applyRoute S L = standard 2 →
      decide ((L.filter isMultMove).length % 2 = 1) =
        oddPermQ2 (toQ2 (expQ S)) := by
    intro S L
    induction L generalizing S with
    | nil =>
      intro _ hS
      simp only [applyRoute] at hS
      rw [hS, expQ_standard]
      decide
    | cons m L ih =>
      intro hzS hSL
      have hexp : toQ2 (expQ (move m S)) = (if m < 6 then opQ2 m (toQ2 (expQ S)) else toQ2 (expQ S)) := by
        rw [expQ_move]; split_ifs <;> simp [toQ2_opQ]
      have hzNext : detQ2 (toQ2 (expQ (move m S))) = 1 := by
        rw [hexp]; split_ifs <;> simp [detQ2_opQ2, hzS]
      have ih' := ih (move m S) hzNext hSL
      rw [hexp] at ih'
      by_cases hm6 : m < 6
      · simp only [hm6, ↓reduceIte, oddPermQ2_step m _ hzS] at ih'
        by_cases hm2 : 2 ≤ m ∧ m < 6
        · rw [List.filter_cons_of_pos (by simp [isMultMove, hm2]), List.length_cons]
          simp only [hm2, and_self, ↓reduceIte] at ih'
          cases hodd : oddPermQ2 (toQ2 (expQ S))
          · rw [hodd, Bool.not_false, decide_eq_true_eq] at ih'
            rw [decide_eq_false_iff_not]; omega
          · rw [hodd, Bool.not_true, decide_eq_false_iff_not] at ih'
            rw [decide_eq_true_eq]; omega
        · rw [List.filter_cons_of_neg (by simp [isMultMove, hm2])]
          have hnot2' : ¬ 2 ≤ m := by omega
          simpa [hnot2'] using ih'
      · have hnot2 : ¬(2 ≤ m ∧ m < 6) := by omega
        rw [List.filter_cons_of_neg (by simp [isMultMove, hnot2])]
        simpa [hm6] using ih'
  exact hgen R ms hz0 h

def isRow0Mult (m : ℕ) : Bool := decide (m = 2 ∨ m = 3)
def isRow1Mult (m : ℕ) : Bool := decide (m = 4 ∨ m = 5)

theorem conjOrInvConj_row0_of_not_row0Mult {m : ℕ} (hm : isRow0Mult m = false) (R : Relators 2) :
    ConjOrInvConj (R 0) ((move m R) 0) := by
  simp only [isRow0Mult, decide_eq_false_iff_not, not_or] at hm
  have heta : R = ![R 0, R 1] := by funext i; fin_cases i <;> rfl
  by_cases h0 : m = 0
  · subst h0; rw [heta]; exact ⟨1, Or.inr (by simp [move])⟩
  · by_cases h6 : 6 ≤ m ∧ m < 10
    · have hc : m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by omega
      rw [heta]
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨gx, Or.inl (by simp [move, conjLetter])⟩
      · exact ⟨gx⁻¹, Or.inl (by simp [move, conjLetter])⟩
      · exact ⟨gy, Or.inl (by simp [move, conjLetter])⟩
      · exact ⟨gy⁻¹, Or.inl (by simp [move, conjLetter])⟩
    · have hsame : (move m R) 0 = R 0 := by
        unfold move; split_ifs <;> first | rfl | omega
      rw [hsame]; exact ConjOrInvConj.refl _

theorem conjOrInvConj_row1_of_not_row1Mult {m : ℕ} (hm : isRow1Mult m = false) (R : Relators 2) :
    ConjOrInvConj (R 1) ((move m R) 1) := by
  simp only [isRow1Mult, decide_eq_false_iff_not, not_or] at hm
  have heta : R = ![R 0, R 1] := by funext i; fin_cases i <;> rfl
  by_cases h1 : m = 1
  · subst h1; rw [heta]; exact ⟨1, Or.inr (by simp [move])⟩
  · by_cases h10 : 10 ≤ m ∧ m < 14
    · have hc : m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
      rw [heta]
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨gx, Or.inl (by simp [move, conjLetter])⟩
      · exact ⟨gx⁻¹, Or.inl (by simp [move, conjLetter])⟩
      · exact ⟨gy, Or.inl (by simp [move, conjLetter])⟩
      · exact ⟨gy⁻¹, Or.inl (by simp [move, conjLetter])⟩
    · have hsame : (move m R) 1 = R 1 := by
        unfold move; split_ifs <;> first | rfl | omega
      rw [hsame]; exact ConjOrInvConj.refl _

theorem core_length_eq_of_conjOrInvConj {u v : Word 2} (h : ConjOrInvConj u v) :
    (TwoEvent.core u).length = (TwoEvent.core v).length := by
  obtain ⟨g, hv | hv⟩ := h
  · have hc : IsConj (FreeGroup.mk (TwoEvent.core u)) (FreeGroup.mk (TwoEvent.core v)) :=
      (TwoEvent.core_conj u).trans ((isConj_iff.mpr ⟨g, hv.symm⟩).trans (TwoEvent.core_conj v).symm)
    exact (TwoEvent.rot_of_conj (TwoEvent.core_cr u) (TwoEvent.core_cr v) hc).symm.length_eq
  · have hcinv : IsConj (FreeGroup.mk (FreeGroup.invRev (TwoEvent.core u)))
        (FreeGroup.mk (TwoEvent.core v)) := by
      rw [FreeGroup.inv_mk.symm]
      have h1 : IsConj ((FreeGroup.mk (TwoEvent.core u))⁻¹) (u⁻¹) := by
        obtain ⟨k, hk⟩ := isConj_iff.mp (TwoEvent.core_conj u)
        refine isConj_iff.mpr ⟨k, ?_⟩
        conv_rhs => rw [← hk]
        group
      exact h1.trans ((isConj_iff.mpr ⟨g, hv.symm⟩).trans (TwoEvent.core_conj v).symm)
    have hrot := TwoEvent.rot_of_conj (TwoEvent.cr_invRev (TwoEvent.core_cr u))
      (TwoEvent.core_cr v) hcinv
    have hlen := hrot.length_eq
    simp only [FreeGroup.invRev, List.length_map, List.length_reverse] at hlen
    exact hlen.symm

theorem ms_row0_not_conj_gx (n : ℕ) : ¬ ConjOrInvConj (MS n 0) gx := by
  intro h
  have h0 : MS n 0 = MS 0 0 := rfl
  rw [h0] at h
  have hlen := core_length_eq_of_conjOrInvConj h
  have h6 : (TwoEvent.core (MS 0 0)).length = 6 := by decide +kernel
  have h1 : (TwoEvent.core gx).length = 1 := by decide +kernel
  omega

/-- Affine-transposition representation on `ℤ`: `x ↦ swap 0 1`, `y ↦ (+ 1)`. -/
def permIntHom : Word 2 →* Equiv.Perm ℤ :=
  FreeGroup.lift ![Equiv.swap (0 : ℤ) 1, Equiv.addRight (1 : ℤ)]

theorem permIntHom_pow_gy (m : ℕ) (z : ℤ) :
    (permIntHom (gy ^ m)) z = z + (m : ℤ) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih]
    change (z + (m : ℤ)) + 1 = z + ↑(m + 1)
    omega

theorem permIntHom_pow_gy_inv (m : ℕ) (z : ℤ) :
    (permIntHom ((gy⁻¹) ^ m)) z = z - (m : ℤ) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Equiv.Perm.mul_apply, ih]
    have hinv : permIntHom gy⁻¹ = (Equiv.addRight (1 : ℤ))⁻¹ := by simp [permIntHom, gy]
    rw [hinv]
    change (z - (m : ℤ)) + (-1) = z - ↑(m + 1)
    omega

theorem ms_row1_not_conj_gy {n : ℕ} (hn : 1 ≤ n) : ¬ ConjOrInvConj (MS n 1) gy := by
  have hfix0 : permIntHom (MS n 1) 0 = 0 := by
    have h1 : MS n 1 = ((gy⁻¹) ^ (n + 1)) * (gx⁻¹ * (gy ^ n * gx)) := by
      simp [MS, gx, gy, mul_assoc]
    rw [h1, map_mul, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply]
    have hgx0 : permIntHom gx 0 = 1 := by simp [permIntHom, gx]
    rw [hgx0, permIntHom_pow_gy]
    have hgx_inv : permIntHom gx⁻¹ (1 + (n : ℤ)) = 1 + (n : ℤ) := by
      have : permIntHom gx⁻¹ = Equiv.swap (0 : ℤ) 1 := by
        simp [permIntHom, gx, Equiv.swap_inv]
      rw [this, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    rw [hgx_inv, permIntHom_pow_gy_inv]
    omega
  rintro ⟨g, hg | hg⟩
  · have hdirect : permIntHom gy ((permIntHom g) 0) = (permIntHom g) 0 := by
      rw [hg, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change (permIntHom g) ((permIntHom (MS n 1)) ((permIntHom g).symm ((permIntHom g) 0))) = _
      rw [Equiv.symm_apply_apply, hfix0]
    have hshift : permIntHom gy ((permIntHom g) 0) = (permIntHom g) 0 + 1 := rfl
    omega
  · have hfix0_inv : (permIntHom (MS n 1))⁻¹ 0 = 0 :=
      Equiv.Perm.inv_eq_iff_eq.mpr hfix0.symm
    have hdirect : permIntHom gy ((permIntHom g) 0) = (permIntHom g) 0 := by
      rw [hg, map_mul, map_mul, map_inv, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      change (permIntHom g) ((permIntHom (MS n 1))⁻¹ ((permIntHom g).symm ((permIntHom g) 0))) = _
      rw [Equiv.symm_apply_apply, hfix0_inv]
    have hshift : permIntHom gy ((permIntHom g) 0) = (permIntHom g) 0 + 1 := rfl
    omega

theorem expQ_MS (n : ℕ) : expQ (MS n) = (-1, 1, 0, -1) := by
  refine Prod.ext (by simp [expQ, MS])
    (Prod.ext (by simp [expQ, MS])
      (Prod.ext (by simp [expQ, MS, expSum_pow])
        (by simp [expQ, MS, expSum_pow])))

/-- General two-row non-preservation bound: if neither `R 0` is `ConjOrInvConj` to `S 0` nor `R 1`
is `ConjOrInvConj` to `S 1`, then every plain route `R → S` uses at least one row-0 multiplication
and at least one row-1 multiplication (hence `≥ 2` multiplications total). -/
theorem two_mults_of_both_rows_changed {R S : Relators 2} {ms : List ℕ}
    (hnot0 : ¬ ConjOrInvConj (R 0) (S 0))
    (hnot1 : ¬ ConjOrInvConj (R 1) (S 1))
    (hroute : applyRoute R ms = S) :
    1 ≤ (ms.filter isRow0Mult).length ∧
    1 ≤ (ms.filter isRow1Mult).length ∧
    2 ≤ (ms.filter isMultMove).length := by
  have hr0 : 1 ≤ (ms.filter isRow0Mult).length := by
    by_contra h0
    have hall0 : ∀ m ∈ ms, isRow0Mult m = false := by
      intro m hm
      by_contra ht
      have hmem : m ∈ ms.filter isRow0Mult :=
        List.mem_filter.mpr ⟨hm, Bool.eq_true_of_not_eq_false ht⟩
      cases hf : ms.filter isRow0Mult with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => apply h0; rw [hf, List.length_cons]; omega
    have hpres : ∀ (A : Relators 2) (L : List ℕ), (∀ m ∈ L, isRow0Mult m = false) →
        ConjOrInvConj (A 0) ((applyRoute A L) 0) := by
      intro A L hL
      induction L generalizing A with
      | nil => exact ConjOrInvConj.refl _
      | cons m L ih =>
        exact (conjOrInvConj_row0_of_not_row0Mult (hL m (by simp)) A).trans
          (ih (move m A) (fun x hx => hL x (by simp [hx])))
    have hc := hpres R ms hall0
    rw [hroute] at hc
    exact hnot0 hc
  have hr1 : 1 ≤ (ms.filter isRow1Mult).length := by
    by_contra h1
    have hall1 : ∀ m ∈ ms, isRow1Mult m = false := by
      intro m hm
      by_contra ht
      have hmem : m ∈ ms.filter isRow1Mult :=
        List.mem_filter.mpr ⟨hm, Bool.eq_true_of_not_eq_false ht⟩
      cases hf : ms.filter isRow1Mult with
      | nil => rw [hf] at hmem; cases hmem
      | cons _ _ => apply h1; rw [hf, List.length_cons]; omega
    have hpres : ∀ (A : Relators 2) (L : List ℕ), (∀ m ∈ L, isRow1Mult m = false) →
        ConjOrInvConj (A 1) ((applyRoute A L) 1) := by
      intro A L hL
      induction L generalizing A with
      | nil => exact ConjOrInvConj.refl _
      | cons m L ih =>
        exact (conjOrInvConj_row1_of_not_row1Mult (hL m (by simp)) A).trans
          (ih (move m A) (fun x hx => hL x (by simp [hx])))
    have hc := hpres R ms hall1
    rw [hroute] at hc
    exact hnot1 hc
  have hsum : (ms.filter isRow0Mult).length + (ms.filter isRow1Mult).length =
      (ms.filter isMultMove).length := by
    clear hroute hr0 hr1
    induction ms with
    | nil => simp
    | cons m ms ih =>
      by_cases h0 : isRow0Mult m = true
      · have h1 : isRow1Mult m = false := by simp [isRow0Mult, isRow1Mult] at h0 ⊢; omega
        have hm : isMultMove m = true := by simp [isRow0Mult, isMultMove] at h0 ⊢; omega
        simp [h0, h1, hm]; omega
      · by_cases h1 : isRow1Mult m = true
        · have hm : isMultMove m = true := by simp [isRow1Mult, isMultMove] at h1 ⊢; omega
          simp [h0, h1, hm]; omega
        · have hm : isMultMove m = false := by
            simp [isRow0Mult, isRow1Mult, isMultMove] at h0 h1 ⊢; omega
          simp [h0, h1, hm]; omega
  exact ⟨hr0, hr1, by omega⟩
theorem MS41b_at_least_three_multiplications {n : ℕ} (hn : 1 ≤ n) {ms : List ℕ}
    (hroute : applyRoute (MS n) ms = standard 2) :
    (ms.filter isMultMove).length % 2 = 1 ∧
    3 ≤ (ms.filter isMultMove).length := by
  have h2 := (two_mults_of_both_rows_changed (ms_row0_not_conj_gx n) (ms_row1_not_conj_gy hn) hroute).2.2
  have hpar := route_mult_parity hroute
  rw [expQ_MS] at hpar
  have htrue : oddPermQ2 (toQ2 (-1, 1, 0, -1)) = true := by decide
  rw [htrue, decide_eq_true_eq] at hpar
  exact ⟨hpar, by omega⟩

def ms0Red : LW × LW :=
  ([(1, false), (0, false), (1, true), (0, false), (1, true), (0, true)],
   [(1, false)])

theorem toRel_ms0Red : toRel ms0Red = MS 0 := by
  funext i
  fin_cases i
  · rfl
  · simp only [toRel, ms0Red, MS, Matrix.cons_val_one, Fin.mk_one, Fin.isValue]
    have hY : FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.of (1 : Fin 2))⁻¹ := rfl
    change FreeGroup.mk [((1 : Fin 2), false)] =
      ((FreeGroup.of (1 : Fin 2))⁻¹) ^ 1 * (FreeGroup.of (0 : Fin 2))⁻¹ * (FreeGroup.of (1 : Fin 2)) ^ 0 * FreeGroup.of (0 : Fin 2)
    rw [hY]
    group

def ms0RouteOneMult : List ℕ := [6, 2, 7, 8, 0, 1]
def ms0RouteThreeMult : List ℕ := [6, 2, 7, 8, 0, 1, 2, 3]

theorem ms0_solved_in_one_and_three_mults :
    applyRoute (MS 0) ms0RouteOneMult = standard 2 ∧
    (ms0RouteOneMult.filter isMultMove).length = 1 ∧
    applyRoute (MS 0) ms0RouteThreeMult = standard 2 ∧
    (ms0RouteThreeMult.filter isMultMove).length = 3 := by
  have h1 : toRel (applyT ms0Red ms0RouteOneMult) = toRel targetW := by
    have : applyT ms0Red ms0RouteOneMult = targetW := of_decide_eq_true rfl
    rw [this]
  rw [toRel_applyT, toRel_ms0Red, toRel_targetW] at h1
  have h3 : toRel (applyT ms0Red ms0RouteThreeMult) = toRel targetW := by
    have : applyT ms0Red ms0RouteThreeMult = targetW := of_decide_eq_true rfl
    rw [this]
  rw [toRel_applyT, toRel_ms0Red, toRel_targetW] at h3
  exact ⟨h1, of_decide_eq_true rfl, h3, of_decide_eq_true rfl⟩

end MillerSchuppMultiplications
