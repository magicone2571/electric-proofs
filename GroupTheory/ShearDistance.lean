import Bluepug.Euclid
import Mathlib.Tactic.Group

/-! The exact rank-two shear distance for every integer exponent. -/
namespace ShearDistance

open AC Bluepug Function

/-! ## Helper lemmas on `expSum`, powers, and concrete `move` steps -/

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

theorem expSum_zpow {n : ℕ} (k : Fin n) (w : Word n) (z : ℤ) :
    expSum k (w ^ z) = z * expSum k w := by
  cases z with
  | ofNat m => simpa using expSum_pow k w m
  | negSucc m =>
    rw [zpow_negSucc, expSum_inv, expSum_pow, Int.negSucc_eq]
    push_cast
    ring

theorem applyRoute_append (R : Relators 2) (a b : List ℕ) :
    applyRoute R (a ++ b) = applyRoute (applyRoute R a) b := by
  induction a generalizing R with
  | nil => rfl
  | cons m a ih => exact ih (move m R)

@[simp] theorem move_0_pair (a b : Word 2) : move 0 ![a, b] = ![a⁻¹, b] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem move_1_pair (a b : Word 2) : move 1 ![a, b] = ![a, b⁻¹] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem move_2_pair (a b : Word 2) : move 2 ![a, b] = ![a * b, b] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem move_3_pair (a b : Word 2) : move 3 ![a, b] = ![a * b⁻¹, b] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem move_4_pair (a b : Word 2) : move 4 ![a, b] = ![a, b * a] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem move_5_pair (a b : Word 2) : move 5 ![a, b] = ![a, b * a⁻¹] := by
  funext i; fin_cases i <;> rfl

theorem applyRoute_rep3 (u v : Word 2) (m : ℕ) :
    applyRoute ![u * v ^ m, v] (List.replicate m 3) = ![u, v] := by
  induction m generalizing u with
  | zero => simp [applyRoute]
  | succ m ih =>
    rw [List.replicate_succ', applyRoute_append]
    have hpow : u * v ^ (m + 1) = (u * v) * v ^ m := by rw [pow_succ', ← mul_assoc]
    rw [hpow, ih (u * v)]
    simp [applyRoute]

theorem applyRoute_rep5 (d u : Word 2) (m : ℕ) :
    applyRoute ![d, u * d ^ m] (List.replicate m 5) = ![d, u] := by
  induction m generalizing u with
  | zero => simp [applyRoute]
  | succ m ih =>
    rw [List.replicate_succ', applyRoute_append]
    have hpow : u * d ^ (m + 1) = (u * d) * d ^ m := by rw [pow_succ', ← mul_assoc]
    rw [hpow, ih (u * d)]
    simp [applyRoute]

theorem applyRoute_rep4_inv (d u : Word 2) (m : ℕ) :
    applyRoute ![d, u * (d⁻¹) ^ m] (List.replicate m 4) = ![d, u] := by
  induction m generalizing u with
  | zero => simp [applyRoute]
  | succ m ih =>
    rw [List.replicate_succ', applyRoute_append]
    have hpow : u * (d⁻¹) ^ (m + 1) = (u * d⁻¹) * (d⁻¹) ^ m := by rw [pow_succ', ← mul_assoc]
    rw [hpow, ih (u * d⁻¹)]
    simp [applyRoute]

theorem standard_two_eq : (standard 2 : Relators 2) = ![gx, gy] := by
  funext i; fin_cases i <;> rfl

/-- Fast Euclidean quotient reduction: `g p (p * k + r) = g p r + k` when `0 < p` and `0 < r`. -/
theorem g_add_mul {p r : ℕ} (hp : 0 < p) (hr : 0 < r) (k : ℕ) :
    g p (p * k + r) = g p r + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have heq : p * (k + 1) + r = (p * k + r) + p := by rw [Nat.mul_succ]; omega
    rw [heq, g_lt hp (by omega) (by omega), Nat.add_sub_cancel, ih]
    omega

theorem g_mul_add_left {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (k : ℕ) :
    g (q * k + r) q = g r q + k := by
  rw [g_symm, g_add_mul hq hr k, g_symm]

def shearState (N : ℤ) : Relators 2 := ![gx, gy * gx ^ N]

def shearRoute (N : ℤ) : List ℕ :=
  if 0 ≤ N then List.replicate N.natAbs 5 else List.replicate N.natAbs 4

theorem shearRoute_length (N : ℤ) : (shearRoute N).length = N.natAbs := by
  unfold shearRoute; split_ifs <;> simp

theorem shearRoute_reaches_standard (N : ℤ) :
    applyRoute (shearState N) (shearRoute N) = standard 2 := by
  unfold shearState shearRoute
  split_ifs with hN
  · have hcast : gx ^ N = gx ^ N.natAbs := by
      conv_lhs => rw [← Int.ofNat_natAbs_of_nonneg hN]
      exact zpow_natCast gx N.natAbs
    rw [hcast, applyRoute_rep5, standard_two_eq]
  · have hneg : N = - (N.natAbs : ℤ) := by omega
    have hcast : gx ^ N = (gx⁻¹) ^ N.natAbs := by
      conv_lhs => rw [hneg]
      rw [zpow_neg, zpow_natCast, inv_pow]
    rw [hcast, applyRoute_rep4_inv, standard_two_eq]

theorem g_one_left (m : ℕ) : g 1 m = m := by
  induction m with
  | zero => simp [g_zero_right]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact g_self (by omega)
    · rw [g_lt (by omega) (by omega) (by omega), show m + 1 - 1 = m by omega, ih]

theorem expQ_shearState (N : ℤ) : expQ (shearState N) = (1, 0, N, 1) := by
  unfold expQ shearState
  simp [gx, gy, expSum_zpow]

theorem psi_shearState (N : ℤ) : psi (expQ (shearState N)) = N.natAbs := by
  rw [expQ_shearState]
  unfold psi G detQ
  dsimp only
  have h1 : g (1 : ℤ).natAbs N.natAbs = N.natAbs := g_one_left N.natAbs
  have h2 : g (0 : ℤ).natAbs (1 : ℤ).natAbs = 0 := by decide
  have hd : (1 : ℤ) * 1 - 0 * N = 1 := by ring
  rw [h1, h2, hd]
  simp

theorem T7_lower (N : ℤ) {ms : List ℕ} (h : applyRoute (shearState N) ms = standard 2) :
    N.natAbs ≤ ms.length := by
  have hb := tail_bound_psi h
  rw [psi_shearState] at hb
  omega

theorem T7_exact_distance (N : ℤ) :
    applyRoute (shearState N) (shearRoute N) = standard 2 ∧
    (shearRoute N).length = N.natAbs ∧
    ∀ ms : List ℕ, applyRoute (shearState N) ms = standard 2 → N.natAbs ≤ ms.length :=
  ⟨shearRoute_reaches_standard N, shearRoute_length N, fun _ h => T7_lower N h⟩

end ShearDistance
