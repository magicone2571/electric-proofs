import AC
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Proper powers in balanced presentations. The exponent matrix and its fixed-rank
invariants are from Magic’s public SAIR proof. The stable extension is from the
December formalization. See the project README for the source and credits. -/
namespace StablePowers

open AC Function Matrix

/-- Exponent sum of generator `k`, as an additive homomorphism `Word n → ℤ`. -/
def expSum {n : ℕ} (k : Fin n) (w : Word n) : ℤ :=
  Multiplicative.toAdd (FreeGroup.lift (fun g : Fin n => Multiplicative.ofAdd
    (if g = k then (1 : ℤ) else 0)) w)

@[simp] theorem expSum_mul {n : ℕ} (k : Fin n) (a b : Word n) :
    expSum k (a * b) = expSum k a + expSum k b := by
  simp [expSum]

@[simp] theorem expSum_inv {n : ℕ} (k : Fin n) (a : Word n) :
    expSum k a⁻¹ = - expSum k a := by
  simp [expSum]

@[simp] theorem expSum_of {n : ℕ} (k g : Fin n) :
    expSum k (FreeGroup.of g) = if g = k then 1 else 0 := by
  simp [expSum]

/-- The exponent-sum (abelianization) matrix: rows = relators, columns = generators. -/
def expMatrix {n : ℕ} (R : Relators n) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i k => expSum k (R i)

theorem expMatrix_update {n : ℕ} (R : Relators n) (i : Fin n) (v : Word n) :
    expMatrix (update R i v) = updateRow (expMatrix R) i (fun k => expSum k v) := by
  ext a k
  by_cases h : a = i
  · subst h; simp [expMatrix]
  · simp [expMatrix, update_of_ne h, updateRow_ne h]

/-- Inversion negates one row. -/
theorem expMatrix_inv {n : ℕ} (R : Relators n) (i : Fin n) :
    expMatrix (update R i (R i)⁻¹) = updateRow (expMatrix R) i (- expMatrix R i) := by
  rw [expMatrix_update]; congr 1; ext k; simp [expMatrix]

/-- Right multiplication adds row j to row i. -/
theorem expMatrix_mulRight {n : ℕ} (R : Relators n) (i j : Fin n) :
    expMatrix (update R i (R i * R j)) =
      updateRow (expMatrix R) i (expMatrix R i + expMatrix R j) := by
  rw [expMatrix_update]; congr 1; ext k; simp [expMatrix]

/-- Conjugation leaves the matrix unchanged. -/
theorem expMatrix_conj {n : ℕ} (R : Relators n) (i : Fin n) (w : Word n) :
    expMatrix (update R i (w * R i * w⁻¹)) = expMatrix R := by
  rw [expMatrix_update]
  ext a k
  by_cases h : a = i
  · subst h; simp [expMatrix]
  · simp [updateRow_ne h]

/-- **Step 4 (one move).** The determinant changes at most by sign. -/
theorem det_expMatrix_of_step {n : ℕ} {R S : Relators n} (h : Step R S) :
    (expMatrix S).det = (expMatrix R).det ∨ (expMatrix S).det = - (expMatrix R).det := by
  cases h with
  | inv i =>
    right
    rw [expMatrix_inv, show -expMatrix R i = (-1 : ℤ) • expMatrix R i by simp,
      det_updateRow_smul, updateRow_eq_self]
    ring
  | mulRight i j hij =>
    left
    rw [expMatrix_mulRight, det_updateRow_add_self _ hij]
  | conj i w =>
    left
    rw [expMatrix_conj]

/-- **Step 4 (any route).** -/
theorem det_expMatrix_of_reachable {n : ℕ} {R S : Relators n} (h : Reachable R S) :
    (expMatrix S).det = (expMatrix R).det ∨ (expMatrix S).det = - (expMatrix R).det := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih =>
    rcases det_expMatrix_of_step hs with h1 | h1 <;> rcases ih with h2 | h2 <;>
      simp [h1, h2]

theorem expMatrix_standard (n : ℕ) : expMatrix (standard n) = 1 := by
  ext i k
  simp [expMatrix, standard, Matrix.one_apply]

@[simp] theorem expSum_one {n : ℕ} (k : Fin n) : expSum k (1 : Word n) = 0 := by
  simp [expSum]

theorem expSum_pow {n : ℕ} (k : Fin n) (w : Word n) (m : ℕ) :
    expSum k (w ^ m) = (m : ℤ) * expSum k w := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, expSum_mul, ih]; push_cast; ring

theorem expSum_zpow {n : ℕ} (k : Fin n) (w : Word n) (z : ℤ) :
    expSum k (w ^ z) = z * expSum k w := by
  cases z with
  | ofNat m => simpa using expSum_pow k w m
  | negSucc m => rw [zpow_negSucc, expSum_inv, expSum_pow, Int.negSucc_eq]; push_cast; ring

theorem expSum_map_succAbove_self {n : ℕ} (g : Fin (n + 1)) (w : Word n) :
    expSum g (FreeGroup.map g.succAbove w) = 0 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro x; simp [Fin.succAbove_ne]
  · intro x _; simp [Fin.succAbove_ne]
  · intro x y ihx ihy; simp [ihx, ihy]

theorem expSum_map_succAbove_other {n : ℕ} (g : Fin (n + 1)) (c : Fin n) (w : Word n) :
    expSum (g.succAbove c) (FreeGroup.map g.succAbove w) = expSum c w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro x; simp [(Fin.succAbove_right_injective).eq_iff]
  · intro x _; simp [(Fin.succAbove_right_injective).eq_iff]
  · intro x y ihx ihy; simp [ihx, ihy]

theorem expMatrix_stabilize_col_self {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
    expMatrix (AC.stabilize R g i) i g = 1 ∧
    ∀ r : Fin n, expMatrix (AC.stabilize R g i) (i.succAbove r) g = 0 := by
  constructor
  · simp [expMatrix, AC.stabilize]
  · intro r
    simp [expMatrix, AC.stabilize, expSum_map_succAbove_self]

theorem expMatrix_stabilize_submatrix {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
    (expMatrix (AC.stabilize R g i)).submatrix i.succAbove g.succAbove = expMatrix R := by
  ext r c
  simp [expMatrix, AC.stabilize, expSum_map_succAbove_other]

theorem det_expMatrix_stabilize {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
    (expMatrix (AC.stabilize R g i)).det =
      (-1 : ℤ) ^ ((i : ℕ) + (g : ℕ)) * (expMatrix R).det := by
  rw [Matrix.det_succ_column (expMatrix (AC.stabilize R g i)) g]
  rw [Fin.sum_univ_succAbove _ i]
  obtain ⟨hself, hother⟩ := expMatrix_stabilize_col_self R g i
  rw [hself, expMatrix_stabilize_submatrix]
  have hsum0 : (∑ r : Fin n, (-1 : ℤ) ^ ((i.succAbove r : ℕ) + (g : ℕ)) *
      expMatrix (AC.stabilize R g i) (i.succAbove r) g *
      ((expMatrix (AC.stabilize R g i)).submatrix (i.succAbove r).succAbove g.succAbove).det) = 0 := by
    apply Finset.sum_eq_zero
    intro r _
    rw [hother r]
    ring
  rw [hsum0]
  ring

theorem natAbs_det_stabilize {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
    (expMatrix (AC.stabilize R g i)).det.natAbs = (expMatrix R).det.natAbs := by
  rw [det_expMatrix_stabilize, Int.natAbs_mul, Int.natAbs_pow]
  simp

theorem natAbs_det_of_stableStep {P Q : Presentation} (h : StableStep P Q) :
    (expMatrix Q.2).det.natAbs = (expMatrix P.2).det.natAbs := by
  cases h with
  | ac hs =>
    rcases det_expMatrix_of_step hs with h1 | h1 <;> simp [h1]
  | stabilize R g i =>
    exact natAbs_det_stabilize R g i
  | destabilize R g i =>
    exact (natAbs_det_stabilize R g i).symm

theorem natAbs_det_of_stableReachable {P Q : Presentation} (h : StableReachable P Q) :
    (expMatrix Q.2).det.natAbs = (expMatrix P.2).det.natAbs := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (natAbs_det_of_stableStep hs).trans ih

theorem no_proper_power_of_unit_det {n : ℕ} {S : Relators n}
    (hdet : (expMatrix S).det.natAbs = 1) (i : Fin n) (w : Word n) (q : ℤ)
    (hq : 1 < q.natAbs) : S i ≠ w ^ q := by
  intro hpow
  let v : Fin n → ℤ := fun k => expSum k w
  have hrow : expMatrix S = updateRow (updateRow (expMatrix S) i v) i (q • v) := by
    ext a k
    by_cases ha : a = i
    · subst ha
      simp [expMatrix, hpow, expSum_zpow, v]
    · simp [updateRow_ne ha]
  have hdet_mul : (expMatrix S).det = q * (updateRow (expMatrix S) i v).det := by
    conv_lhs => rw [hrow]
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_idem]
  have habs := congrArg Int.natAbs hdet_mul
  rw [hdet, Int.natAbs_mul] at habs
  set d := (updateRow (expMatrix S) i v).det.natAbs
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · rw [hd0, Nat.mul_zero] at habs
    omega
  · have hmul : q.natAbs * 1 ≤ q.natAbs * d := Nat.mul_le_mul_left q.natAbs hdpos
    omega

theorem T3_no_proper_power_stable {P Q : Presentation}
    (hdet : (expMatrix P.2).det.natAbs = 1)
    (hreach : StableReachable P Q)
    (i : Fin Q.1) (w : Word Q.1) (q : ℤ) (hq : 1 < q.natAbs) :
    Q.2 i ≠ w ^ q :=
  no_proper_power_of_unit_det ((natAbs_det_of_stableReachable hreach).trans hdet) i w q hq

theorem T3_no_proper_power_from_standard {n₀ : ℕ} {Q : Presentation}
    (hreach : StableReachable ⟨n₀, standard n₀⟩ Q)
    (i : Fin Q.1) (w : Word Q.1) (q : ℤ) (hq : 1 < q.natAbs) :
    Q.2 i ≠ w ^ q := by
  apply T3_no_proper_power_stable _ hreach i w q hq
  simp [expMatrix_standard]

end StablePowers
