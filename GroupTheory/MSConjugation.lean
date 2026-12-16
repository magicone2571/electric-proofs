import MillerSchupp

/-! A conjugation by x or its inverse is necessary for MS(n), n ≥ 2.
Check from the public Electric proofs checkout with `lake env lean MSConjugation.lean`.
Source: the MS-42 argument from FiniteQuotientGems. -/
namespace MSConjugation
open AC Bluepug Function Matrix
open MillerSchupp (MS)

def isXConjMove (m : ℕ) : Prop := m = 6 ∨ m = 7 ∨ m = 10 ∨ m = 11

/-- Subgroup-preservation lemma for `ac-r2-v1`: if `ρ gy ∈ H` for a subgroup `H ≤ G`, then every
plain move `m` with `¬ isXConjMove m` preserves `ρ (R 0) ∈ H ∧ ρ (R 1) ∈ H`! -/
theorem subgroup_preserved_without_xConj {G : Type*} [Group G] (ρ : Word 2 →* G) (H : Subgroup G)
    (hy : ρ gy ∈ H) {R : Relators 2} (hR : ρ (R 0) ∈ H ∧ ρ (R 1) ∈ H)
    {ms : List ℕ} (hnoX : ∀ m ∈ ms, ¬ isXConjMove m) :
    ρ (applyRoute R ms 0) ∈ H ∧ ρ (applyRoute R ms 1) ∈ H := by
  induction ms generalizing R with
  | nil => exact hR
  | cons m ms ih =>
    have hm : ¬ isXConjMove m := hnoX m (by simp)
    have hrest : ∀ x ∈ ms, ¬ isXConjMove x := fun x hx => hnoX x (by simp [hx])
    apply ih _ hrest
    rcases hR with ⟨h0, h1⟩
    unfold isXConjMove at hm
    by_cases hlt14 : m < 14
    · have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 8 ∨ m = 9 ∨ m = 12 ∨ m = 13 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp [move, inv_mem h0, h1]
      · simp [move, h0, inv_mem h1]
      · simp [move, mul_mem h0 h1, h1]
      · simp [move, mul_mem h0 (inv_mem h1), h1]
      · simp [move, h0, mul_mem h1 h0]
      · simp [move, h0, mul_mem h1 (inv_mem h0)]
      · simp [move, conjLetter, gy, mul_mem (mul_mem hy h0) (inv_mem hy), h1]
      · simp [move, conjLetter, gy, mul_mem (mul_mem (inv_mem hy) h0) hy, h1]
      · simp [move, conjLetter, gy, h0, mul_mem (mul_mem hy h1) (inv_mem hy)]
      · simp [move, conjLetter, gy, h0, mul_mem (mul_mem (inv_mem hy) h1) hy]
    · have hm_noop : move m R = R := by
        unfold move
        simp [show m ≠ 0 by omega, show m ≠ 1 by omega, show m ≠ 2 by omega,
          show m ≠ 3 by omega, show m ≠ 4 by omega, show m ≠ 5 by omega,
          show ¬(m < 10) by omega, hlt14]
      rw [hm_noop]; exact ⟨h0, h1⟩

private def pyFun (m : ℕ) (i : Fin (m + 3)) : Fin (m + 3) :=
  if i.val = 0 then 0
  else if h : i.val < m + 2 then ⟨i.val + 1, by omega⟩
  else ⟨1, by omega⟩

private def pyInvFun (m : ℕ) (i : Fin (m + 3)) : Fin (m + 3) :=
  if i.val = 0 then 0
  else if i.val = 1 then ⟨m + 2, by omega⟩
  else ⟨i.val - 1, by omega⟩

private def pyPerm (m : ℕ) : Equiv.Perm (Fin (m + 3)) where
  toFun := pyFun m
  invFun := pyInvFun m
  left_inv i := by
    rcases i with ⟨v, hv⟩
    by_cases hv0 : v = 0
    · subst hv0; rfl
    · by_cases hlt : v < m + 2
      · simp [pyFun, pyInvFun, hv0, hlt]
      · have hvm : v = m + 2 := by omega
        subst hvm
        simp [pyFun, pyInvFun]
  right_inv i := by
    rcases i with ⟨v, hv⟩
    by_cases hv0 : v = 0
    · subst hv0; rfl
    · by_cases hv1 : v = 1
      · subst hv1
        simp [pyFun, pyInvFun]
      · have hlt : v - 1 < m + 2 := by omega
        have hne0 : v - 1 ≠ 0 := by omega
        simp [pyFun, pyInvFun, hv0, hv1, hne0, hlt]
        omega

private def pxFun (m : ℕ) (i : Fin (m + 3)) : Fin (m + 3) :=
  if i.val = 0 then ⟨1, by omega⟩
  else if i.val = 1 then 0
  else if m = 0 then i
  else if i.val = 2 then ⟨m + 2, by omega⟩
  else if i.val = m + 2 then ⟨2, by omega⟩
  else i

private def pxPerm (m : ℕ) : Equiv.Perm (Fin (m + 3)) where
  toFun := pxFun m
  invFun := pxFun m
  left_inv i := by
    rcases i with ⟨v, hv⟩
    dsimp [pxFun]
    split_ifs <;> ext <;> simp_all
  right_inv i := by
    rcases i with ⟨v, hv⟩
    dsimp [pxFun]
    split_ifs <;> ext <;> simp_all

private def msPermHom (m : ℕ) : Word 2 →* Equiv.Perm (Fin (m + 3)) :=
  FreeGroup.lift ![pxPerm m, pyPerm m]

@[simp] private theorem msPermHom_of0 (m : ℕ) : msPermHom m (FreeGroup.of 0) = pxPerm m := by
  simp [msPermHom]
@[simp] private theorem msPermHom_of1 (m : ℕ) : msPermHom m (FreeGroup.of 1) = pyPerm m := by
  simp [msPermHom]

private def stabZeroSubgroup (k : ℕ) : Subgroup (Equiv.Perm (Fin (k + 1))) where
  carrier := {σ | σ 0 = 0}
  mul_mem' {a b} ha hb := by change a (b 0) = 0; rw [hb, ha]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change (a⁻¹ : Equiv.Perm (Fin (k + 1))) 0 = 0
    have h := congrArg (fun j => (a⁻¹ : Equiv.Perm (Fin (k + 1))) j) ha
    simpa using h.symm

private theorem pyPerm_pow_one_step (m : ℕ) :
    ∀ k ≤ m + 1, ((pyPerm m ^ k) ⟨1, by omega⟩).val = 1 + k
  | 0, _ => rfl
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply]
    have ih := pyPerm_pow_one_step m k (by omega)
    rcases h : (pyPerm m ^ k) ⟨1, by omega⟩ with ⟨v, hv⟩
    rw [h] at ih
    dsimp only at ih
    subst ih
    have hlt : 1 + k < m + 2 := by omega
    simp [pyPerm, pyFun, hlt]
    omega

private theorem pyPerm_pow_order (m : ℕ) :
    (pyPerm m ^ (m + 2)) ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
  have h1 : m + 2 = 1 + (m + 1) := by omega
  rw [h1, pow_add, pow_one, Equiv.Perm.mul_apply]
  have ih := pyPerm_pow_one_step m (m + 1) (le_refl _)
  have heq : (pyPerm m ^ (m + 1)) ⟨1, by omega⟩ = ⟨m + 2, by omega⟩ := by
    ext; simp only [ih]; omega
  rw [heq]
  simp [pyPerm, pyFun]

private theorem pxPerm_inv_eq (m : ℕ) : (pxPerm m)⁻¹ = pxPerm m := by
  ext i; rfl

/-- **`MS-42` Generalized Theorem (`∀ n ≥ 2`):**
For **every `n ≥ 2`**, every `ac-r2-v1` route `ms` from `MS n` to `standard 2` (`(x, y)`) uses
**at least one conjugation by `x^±1`** (`m ∈ {6, 7, 10, 11}`)! -/
theorem MS42_all_n_ge_2 {n : ℕ} (hn : 2 ≤ n) {ms : List ℕ}
    (hroute : applyRoute (MS n) ms = standard 2) :
    ∃ m ∈ ms, isXConjMove m := by
  by_contra hno
  have hno' : ∀ m ∈ ms, ¬ isXConjMove m := fun m hm hx => hno ⟨m, hm, hx⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  set ρ := msPermHom m
  set H := stabZeroSubgroup (m + 2)
  have hy : ρ gy ∈ H := by
    change pyPerm m 0 = 0
    rfl
  have hy_inv_zero : (pyPerm m)⁻¹ 0 = 0 := (stabZeroSubgroup (m + 2)).inv_mem hy
  have hy_inv_pow_zero : ∀ k : ℕ, ((pyPerm m)⁻¹ ^ k) 0 = 0 := by
    intro k
    exact (stabZeroSubgroup (m + 2)).pow_mem hy_inv_zero k
  have hx0 : pxPerm m 0 = ⟨1, by omega⟩ := by dsimp [pxPerm, pxFun]
  have hx1 : pxPerm m ⟨1, by omega⟩ = 0 := by dsimp [pxPerm, pxFun]
  have hMS0 : ρ (MS (m + 2) 0) ∈ H := by
    change (msPermHom m (MS (m + 2) 0)) 0 = 0
    simp only [MS, Matrix.cons_val_zero, map_mul, map_inv, msPermHom_of0, msPermHom_of1,
      pxPerm_inv_eq, Equiv.Perm.mul_apply]
    have hy1 : pyPerm m ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
      simp [pyPerm, pyFun, show (1 : ℕ) < m + 2 by omega]
    have hx2 : pxPerm m ⟨2, by omega⟩ = ⟨m + 2, by omega⟩ := by
      by_cases hm0 : m = 0 <;> simp [pxPerm, pxFun, hm0]
    have hym2 : pyPerm m ⟨m + 2, by omega⟩ = ⟨1, by omega⟩ := by
      simp [pyPerm, pyFun]
    rw [hx0, hy1, hx2, hym2, hx1, hy_inv_zero]
  have hMS1 : ρ (MS (m + 2) 1) ∈ H := by
    change (msPermHom m (MS (m + 2) 1)) 0 = 0
    simp only [MS, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_inv, map_pow,
      msPermHom_of0, msPermHom_of1, pxPerm_inv_eq, Equiv.Perm.mul_apply]
    rw [hx0, pyPerm_pow_order m, hx1, hy_inv_pow_zero (m + 3)]
  have hgoal := (subgroup_preserved_without_xConj ρ H hy ⟨hMS0, hMS1⟩ hno').1
  rw [hroute] at hgoal
  have hx_zero : pxPerm m 0 = 0 := hgoal
  rw [hx_zero] at hx0
  exact absurd (congrArg Fin.val hx0) (by simp)

end MSConjugation
