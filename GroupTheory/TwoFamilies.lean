import MillerSchupp

/-! Two parametrized families admit ordinary reductions for every natural number. -/
namespace TwoFamilies

open AC Bluepug Function Matrix

theorem reachable_pair_conj0 (a b w : Word 2) :
    Reachable ![a, b] ![w * a * w⁻¹, b] := by
  have h := reachable_conj ![a, b] 0 w
  have heq : update ![a, b] 0 (w * (![a, b] 0) * w⁻¹) = ![w * a * w⁻¹, b] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem reachable_pair_conj1 (a b w : Word 2) :
    Reachable ![a, b] ![a, w * b * w⁻¹] := by
  have h := reachable_conj ![a, b] 1 w
  have heq : update ![a, b] 1 (w * (![a, b] 1) * w⁻¹) = ![a, w * b * w⁻¹] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem reachable_pair_inv0 (a b : Word 2) :
    Reachable ![a, b] ![a⁻¹, b] := by
  have h := reachable_inv ![a, b] 0
  have heq : update ![a, b] 0 (![a, b] 0)⁻¹ = ![a⁻¹, b] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem reachable_pair_inv1 (a b : Word 2) :
    Reachable ![a, b] ![a, b⁻¹] := by
  have h := reachable_inv ![a, b] 1
  have heq : update ![a, b] 1 (![a, b] 1)⁻¹ = ![a, b⁻¹] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem reachable_pair_mul01 (a b : Word 2) :
    Reachable ![a, b] ![a * b, b] := by
  have h := reachable_mulRight ![a, b] 0 1 (by decide)
  have heq : update ![a, b] 0 (![a, b] 0 * ![a, b] 1) = ![a * b, b] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem reachable_pair_mul10 (a b : Word 2) :
    Reachable ![a, b] ![a, b * a] := by
  have h := reachable_mulRight ![a, b] 1 0 (by decide)
  have heq : update ![a, b] 1 (![a, b] 1 * ![a, b] 0) = ![a, b * a] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem reachable_pair_mulInv01 (a b : Word 2) :
    Reachable ![a, b] ![a * b⁻¹, b] := by
  have h := reachable_mulRightInv ![a, b] 0 1 (by decide)
  have heq : update ![a, b] 0 (![a, b] 0 * (![a, b] 1)⁻¹) = ![a * b⁻¹, b] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem reachable_pair_mulInv10 (a b : Word 2) :
    Reachable ![a, b] ![a, b * a⁻¹] := by
  have h := reachable_mulRightInv ![a, b] 1 0 (by decide)
  have heq : update ![a, b] 1 (![a, b] 1 * (![a, b] 0)⁻¹) = ![a, b * a⁻¹] := by
    funext i; fin_cases i <;> rfl
  exact heq ▸ h

theorem pow_mul_inv_pow (w : Word 2) (k : ℕ) : w ^ k * w⁻¹ ^ k = 1 := by
  rw [inv_pow, mul_inv_cancel]

theorem inv_pow_mul_pow (w : Word 2) (k : ℕ) : w⁻¹ ^ k * w ^ k = 1 := by
  rw [inv_pow, inv_mul_cancel]

def GMS_BS (n : ℕ) : Relators 2 :=
  ![gy⁻¹ ^ n * gx * gy * (gx⁻¹ * gx⁻¹), gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n * gx]

theorem reachable_swap_gy_gx : Reachable ![gy, gx] (standard 2) := by
  apply reachable_of_applyRoute (ms := [2, 5, 0, 3, 0, 1])
  funext i; fin_cases i <;>
    simp [applyRoute, move, standard, gx, gy, mul_inv_rev, mul_assoc]

theorem reachable_strip_gy (n : ℕ) : Reachable ![gy, gx * gy ^ n] ![gy, gx] := by
  induction n with
  | zero =>
    simp; exact Relation.ReflTransGen.refl
  | succ n ih =>
    have s1 := reachable_pair_mulInv10 gy (gx * gy ^ (n + 1))
    have e1 : (gx * gy ^ (n + 1)) * gy⁻¹ = gx * gy ^ n := by
      rw [pow_succ]
      simp [mul_assoc]
    rw [e1] at s1
    exact s1.trans ih

theorem reachable_GMS_BS_all (n : ℕ) : Reachable (GMS_BS n) (standard 2) := by
  unfold GMS_BS
  let R0 := gy⁻¹ ^ n * gx * gy * (gx⁻¹ * gx⁻¹)

  have s1 := reachable_pair_conj1 R0 (gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n * gx) gx
  have e1 : gx * (gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n * gx) * gx⁻¹ =
      gx * gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n := by
    simp [mul_assoc]
  rw [e1] at s1

  have s2 := reachable_pair_mul10 R0 (gx * gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n)
  have e2 : (gx * gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n) * R0 =
      gx * gy⁻¹ ^ n * (gx⁻¹ * gx⁻¹) := by
    have hc1 : gy ^ n * gy⁻¹ ^ n = 1 := pow_mul_inv_pow gy n
    have hc2 : gy⁻¹ ^ (n + 1) * gy = gy⁻¹ ^ n := by
      rw [pow_succ, inv_mul_cancel_right]
    calc
      (gx * gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n) * (gy⁻¹ ^ n * gx * gy * (gx⁻¹ * gx⁻¹))
        = gx * gy⁻¹ ^ (n + 1) * gx⁻¹ * (gy ^ n * gy⁻¹ ^ n) * gx * gy * (gx⁻¹ * gx⁻¹) := by
          simp [mul_assoc]
      _ = gx * (gy⁻¹ ^ (n + 1) * gy) * (gx⁻¹ * gx⁻¹) := by
          rw [hc1]; simp [mul_assoc]
      _ = gx * gy⁻¹ ^ n * (gx⁻¹ * gx⁻¹) := by
          rw [hc2]
  rw [e2] at s2

  have s3 := reachable_pair_conj1 R0 (gx * gy⁻¹ ^ n * (gx⁻¹ * gx⁻¹)) gx⁻¹
  have e3 : gx⁻¹ * (gx * gy⁻¹ ^ n * (gx⁻¹ * gx⁻¹)) * (gx⁻¹)⁻¹ = gy⁻¹ ^ n * gx⁻¹ := by
    simp [mul_assoc, inv_mul_cancel_left]
  rw [e3] at s3

  have s4 := reachable_pair_inv0 R0 (gy⁻¹ ^ n * gx⁻¹)
  have e4 : R0⁻¹ = gx * gx * gy⁻¹ * gx⁻¹ * gy ^ n := by
    have hpow : (gy⁻¹ ^ n)⁻¹ = gy ^ n := by rw [inv_pow, inv_inv]
    calc
      (gy⁻¹ ^ n * gx * gy * (gx⁻¹ * gx⁻¹))⁻¹
        = gx * gx * gy⁻¹ * gx⁻¹ * (gy⁻¹ ^ n)⁻¹ := by simp [mul_inv_rev, mul_assoc]
      _ = gx * gx * gy⁻¹ * gx⁻¹ * gy ^ n := by rw [hpow]
  rw [e4] at s4

  have s5 := reachable_pair_mul01 (gx * gx * gy⁻¹ * gx⁻¹ * gy ^ n) (gy⁻¹ ^ n * gx⁻¹)
  have e5 : (gx * gx * gy⁻¹ * gx⁻¹ * gy ^ n) * (gy⁻¹ ^ n * gx⁻¹) =
      gx * gx * gy⁻¹ * gx⁻¹ * gx⁻¹ := by
    have hc1 : gy ^ n * gy⁻¹ ^ n = 1 := pow_mul_inv_pow gy n
    calc
      (gx * gx * gy⁻¹ * gx⁻¹ * gy ^ n) * (gy⁻¹ ^ n * gx⁻¹)
        = gx * gx * gy⁻¹ * gx⁻¹ * (gy ^ n * gy⁻¹ ^ n) * gx⁻¹ := by simp [mul_assoc]
      _ = gx * gx * gy⁻¹ * gx⁻¹ * gx⁻¹ := by rw [hc1]; simp [mul_assoc]
  rw [e5] at s5

  have s6 := reachable_pair_conj0 (gx * gx * gy⁻¹ * gx⁻¹ * gx⁻¹) (gy⁻¹ ^ n * gx⁻¹) (gx⁻¹ * gx⁻¹)
  have e6 : (gx⁻¹ * gx⁻¹) * (gx * gx * gy⁻¹ * gx⁻¹ * gx⁻¹) * (gx⁻¹ * gx⁻¹)⁻¹ = gy⁻¹ := by
    simp [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [e6] at s6

  have s7 := reachable_pair_inv0 gy⁻¹ (gy⁻¹ ^ n * gx⁻¹)
  rw [inv_inv] at s7

  have s8 := reachable_pair_inv1 gy (gy⁻¹ ^ n * gx⁻¹)
  have e8 : (gy⁻¹ ^ n * gx⁻¹)⁻¹ = gx * gy ^ n := by
    have hpow : (gy⁻¹ ^ n)⁻¹ = gy ^ n := by rw [inv_pow, inv_inv]
    calc
      (gy⁻¹ ^ n * gx⁻¹)⁻¹ = gx * (gy⁻¹ ^ n)⁻¹ := by simp [mul_inv_rev]
      _ = gx * gy ^ n := by rw [hpow]
  rw [e8] at s8

  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans
    (s7.trans (s8.trans ((reachable_strip_gy n).trans reachable_swap_gy_gx))))))))

theorem stableReachable_GMS_BS_all (n : ℕ) :
    StableReachable ⟨2, GMS_BS n⟩ ⟨2, standard 2⟩ :=
  (reachable_GMS_BS_all n).stable

theorem presentsTrivialGroup_GMS_BS_all (n : ℕ) :
    PresentsTrivialGroup (GMS_BS n) :=
  presentsTrivialGroup_of_reachable (reachable_GMS_BS_all n)

def D0 : Word 2 := gy⁻¹ * gx * gy * (gx⁻¹ * gx⁻¹)

def MS_Direct (n : ℕ) : Relators 2 :=
  ![D0, gy⁻¹ ^ (n + 1) * gx⁻¹ * gy ^ n * gx]

def MS_Direct_Stage (k m : ℕ) : Relators 2 :=
  ![D0, gy⁻¹ ^ (k + 1) * gx⁻¹ ^ m * gy ^ k * gx]

theorem reachable_D0_double_one (V : Word 2) :
    Reachable ![D0, gy⁻¹ * gx⁻¹ * gy * V] ![D0, (gx⁻¹ * gx⁻¹) * V] := by
  have s1 := reachable_pair_conj1 D0 (gy⁻¹ * gx⁻¹ * gy * V) (gy⁻¹ * gx * gy)
  have e1 : (gy⁻¹ * gx * gy) * (gy⁻¹ * gx⁻¹ * gy * V) * (gy⁻¹ * gx * gy)⁻¹ =
      V * gy⁻¹ * gx⁻¹ * gy := by
    simp [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  rw [e1] at s1
  have s2 := reachable_pair_mul10 D0 (V * gy⁻¹ * gx⁻¹ * gy)
  have e2 : (V * gy⁻¹ * gx⁻¹ * gy) * D0 = V * (gx⁻¹ * gx⁻¹) := by
    simp [D0, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  rw [e2] at s2
  have s3 := reachable_pair_conj1 D0 (V * (gx⁻¹ * gx⁻¹)) (gx⁻¹ * gx⁻¹)
  have e3 : (gx⁻¹ * gx⁻¹) * (V * (gx⁻¹ * gx⁻¹)) * (gx⁻¹ * gx⁻¹)⁻¹ = (gx⁻¹ * gx⁻¹) * V := by
    simp [mul_inv_rev, mul_assoc]
  rw [e3] at s3
  exact s1.trans (s2.trans s3)

theorem reachable_D0_double_pow (m : ℕ) : ∀ U : Word 2,
    Reachable ![D0, gy⁻¹ * gx⁻¹ ^ m * gy * U] ![D0, gx⁻¹ ^ (2 * m) * U] := by
  induction m with
  | zero =>
    intro U
    have heq : gy⁻¹ * gx⁻¹ ^ 0 * gy * U = gx⁻¹ ^ (2 * 0) * U := by simp
    rw [heq]; exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro U
    have hsplit : gy⁻¹ * gx⁻¹ ^ (m + 1) * gy * U =
        gy⁻¹ * gx⁻¹ * gy * (gy⁻¹ * gx⁻¹ ^ m * gy * U) := by
      rw [pow_succ']
      simp [mul_assoc, mul_inv_cancel_left]
    rw [hsplit]
    have s1 := reachable_D0_double_one (gy⁻¹ * gx⁻¹ ^ m * gy * U)
    have s2 := reachable_pair_conj1 D0 ((gx⁻¹ * gx⁻¹) * (gy⁻¹ * gx⁻¹ ^ m * gy * U)) (gx * gx)
    have e2 : (gx * gx) * ((gx⁻¹ * gx⁻¹) * (gy⁻¹ * gx⁻¹ ^ m * gy * U)) * (gx * gx)⁻¹ =
        gy⁻¹ * gx⁻¹ ^ m * gy * (U * (gx⁻¹ * gx⁻¹)) := by
      simp [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    rw [e2] at s2
    have s3 := ih (U * (gx⁻¹ * gx⁻¹))
    have s4 := reachable_pair_conj1 D0 (gx⁻¹ ^ (2 * m) * (U * (gx⁻¹ * gx⁻¹))) (gx⁻¹ * gx⁻¹)
    have e4 : (gx⁻¹ * gx⁻¹) * (gx⁻¹ ^ (2 * m) * (U * (gx⁻¹ * gx⁻¹))) * (gx⁻¹ * gx⁻¹)⁻¹ =
        gx⁻¹ ^ (2 * (m + 1)) * U := by
      have hcomm : gx⁻¹ * (gx⁻¹ * gx⁻¹ ^ (2 * m)) = gx⁻¹ ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ', pow_succ']
      calc
        (gx⁻¹ * gx⁻¹) * (gx⁻¹ ^ (2 * m) * (U * (gx⁻¹ * gx⁻¹))) * (gx⁻¹ * gx⁻¹)⁻¹
          = (gx⁻¹ * (gx⁻¹ * gx⁻¹ ^ (2 * m))) * U := by simp [mul_inv_rev, mul_assoc]
        _ = gx⁻¹ ^ (2 * (m + 1)) * U := by rw [hcomm]
    rw [e4] at s4
    exact s1.trans (s2.trans (s3.trans s4))

theorem reachable_MS_Direct_step (k m : ℕ) :
    Reachable (MS_Direct_Stage (k + 1) m) (MS_Direct_Stage k (2 * m)) := by
  unfold MS_Direct_Stage
  have s1 := reachable_pair_conj1 D0
    (gy⁻¹ ^ (k + 2) * gx⁻¹ ^ m * gy ^ (k + 1) * gx) (gy ^ (k + 1))
  have e1 : gy ^ (k + 1) * (gy⁻¹ ^ (k + 2) * gx⁻¹ ^ m * gy ^ (k + 1) * gx) * (gy ^ (k + 1))⁻¹ =
      gy⁻¹ * gx⁻¹ ^ m * gy * (gy ^ k * gx * gy⁻¹ ^ (k + 1)) := by
    have hc1 : gy ^ (k + 1) * gy⁻¹ ^ (k + 2) = gy⁻¹ := by
      rw [pow_succ gy⁻¹ (k + 1), ← mul_assoc, pow_mul_inv_pow, one_mul]
    have hc2 : (gy ^ (k + 1))⁻¹ = gy⁻¹ ^ (k + 1) := (inv_pow gy (k + 1)).symm
    have hc3 : gy ^ (k + 1) = gy * gy ^ k := pow_succ' gy k
    calc
      gy ^ (k + 1) * (gy⁻¹ ^ (k + 2) * gx⁻¹ ^ m * gy ^ (k + 1) * gx) * (gy ^ (k + 1))⁻¹
        = (gy ^ (k + 1) * gy⁻¹ ^ (k + 2)) * gx⁻¹ ^ m * gy ^ (k + 1) * gx * gy⁻¹ ^ (k + 1) := by
          rw [hc2]; simp [mul_assoc]
      _ = gy⁻¹ * gx⁻¹ ^ m * gy * (gy ^ k * gx * gy⁻¹ ^ (k + 1)) := by
          rw [hc1, hc3]; simp [mul_assoc]
  rw [e1] at s1
  have s2 := reachable_D0_double_pow m (gy ^ k * gx * gy⁻¹ ^ (k + 1))
  have s3 := reachable_pair_conj1 D0
    (gx⁻¹ ^ (2 * m) * (gy ^ k * gx * gy⁻¹ ^ (k + 1))) (gy⁻¹ ^ (k + 1))
  have e3 : gy⁻¹ ^ (k + 1) * (gx⁻¹ ^ (2 * m) * (gy ^ k * gx * gy⁻¹ ^ (k + 1))) *
      (gy⁻¹ ^ (k + 1))⁻¹ = gy⁻¹ ^ (k + 1) * gx⁻¹ ^ (2 * m) * gy ^ k * gx := by
    simp [mul_assoc]
  rw [e3] at s3
  exact s1.trans (s2.trans s3)

theorem reachable_MS_Direct_iter (k : ℕ) : ∀ m : ℕ,
    Reachable (MS_Direct_Stage k m) (MS_Direct_Stage 0 (2 ^ k * m)) := by
  induction k with
  | zero =>
    intro m; simp; exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro m
    have s1 := reachable_MS_Direct_step k m
    have s2 := ih (2 * m)
    have eqp : 2 ^ k * (2 * m) = 2 ^ (k + 1) * m := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [eqp] at s2
    exact s1.trans s2

theorem reachable_strip_gxInv_right (d : ℕ) : Reachable ![gx, gy⁻¹ * gx⁻¹ ^ d] (standard 2) := by
  have hloop : Reachable ![gx, gy⁻¹ * gx⁻¹ ^ d] ![gx, gy⁻¹] := by
    induction d with
    | zero =>
      simp; exact Relation.ReflTransGen.refl
    | succ d ih =>
      have s1 := reachable_pair_mul10 gx (gy⁻¹ * gx⁻¹ ^ (d + 1))
      have e1 : (gy⁻¹ * gx⁻¹ ^ (d + 1)) * gx = gy⁻¹ * gx⁻¹ ^ d := by
        rw [pow_succ]; simp [mul_assoc]
      rw [e1] at s1
      exact s1.trans ih
  have sinv := reachable_pair_inv1 gx gy⁻¹
  rw [inv_inv] at sinv
  have hstd : ![gx, gy] = standard 2 := by funext i; fin_cases i <;> rfl
  rw [hstd] at sinv
  exact hloop.trans sinv

theorem reachable_MS_Direct_zero_succ (d : ℕ) :
    Reachable (MS_Direct_Stage 0 (d + 1)) (standard 2) := by
  unfold MS_Direct_Stage
  have h0 : gy⁻¹ ^ 1 * gx⁻¹ ^ (d + 1) * gy ^ 0 * gx = gy⁻¹ * gx⁻¹ ^ d := by
    rw [pow_one, pow_zero, mul_one, pow_succ]
    simp [mul_assoc]
  rw [h0]

  have p1 := reachable_pair_conj0 D0 (gy⁻¹ * gx⁻¹ ^ d) gy
  have ep1 : gy * D0 * gy⁻¹ = gx * gy * (gx⁻¹ * gx⁻¹) * gy⁻¹ := by
    simp [D0, mul_assoc]
  rw [ep1] at p1

  have p2 := reachable_pair_conj1 (gx * gy * (gx⁻¹ * gx⁻¹) * gy⁻¹) (gy⁻¹ * gx⁻¹ ^ d) gy
  have ep2 : gy * (gy⁻¹ * gx⁻¹ ^ d) * gy⁻¹ = gx⁻¹ ^ d * gy⁻¹ := by
    simp
  rw [ep2] at p2

  have p3 := reachable_pair_mulInv01 (gx * gy * (gx⁻¹ * gx⁻¹) * gy⁻¹) (gx⁻¹ ^ d * gy⁻¹)
  have ep3 : (gx * gy * (gx⁻¹ * gx⁻¹) * gy⁻¹) * (gx⁻¹ ^ d * gy⁻¹)⁻¹ =
      gx * gy * (gx⁻¹ * gx⁻¹) * gx ^ d := by
    have hp : (gx⁻¹ ^ d)⁻¹ = gx ^ d := by rw [inv_pow, inv_inv]
    calc
      (gx * gy * (gx⁻¹ * gx⁻¹) * gy⁻¹) * (gx⁻¹ ^ d * gy⁻¹)⁻¹
        = gx * gy * (gx⁻¹ * gx⁻¹) * (gy⁻¹ * gy) * (gx⁻¹ ^ d)⁻¹ := by
          simp [mul_inv_rev, mul_assoc]
      _ = gx * gy * (gx⁻¹ * gx⁻¹) * gx ^ d := by rw [hp]; simp [mul_assoc]
  rw [ep3] at p3

  have p4 := reachable_pair_conj1 (gx * gy * (gx⁻¹ * gx⁻¹) * gx ^ d) (gx⁻¹ ^ d * gy⁻¹) gy⁻¹
  have ep4 : gy⁻¹ * (gx⁻¹ ^ d * gy⁻¹) * (gy⁻¹)⁻¹ = gy⁻¹ * gx⁻¹ ^ d := by
    simp [mul_assoc]
  rw [ep4] at p4

  have p5 := reachable_pair_conj0 (gx * gy * (gx⁻¹ * gx⁻¹) * gx ^ d) (gy⁻¹ * gx⁻¹ ^ d) (gy⁻¹ * gx⁻¹)
  have ep5 : (gy⁻¹ * gx⁻¹) * (gx * gy * (gx⁻¹ * gx⁻¹) * gx ^ d) * (gy⁻¹ * gx⁻¹)⁻¹ =
      gx⁻¹ * (gx⁻¹ * (gx ^ d * gx)) * gy := by
    simp [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [ep5] at p5

  have p6 := reachable_pair_mul01 (gx⁻¹ * (gx⁻¹ * (gx ^ d * gx)) * gy) (gy⁻¹ * gx⁻¹ ^ d)
  have ep6 : (gx⁻¹ * (gx⁻¹ * (gx ^ d * gx)) * gy) * (gy⁻¹ * gx⁻¹ ^ d) = gx⁻¹ := by
    have hc1 : gx ^ d * gx = gx * gx ^ d := by rw [← pow_succ, pow_succ']
    have hc2 : gx ^ d * gx⁻¹ ^ d = 1 := pow_mul_inv_pow gx d
    calc
      (gx⁻¹ * (gx⁻¹ * (gx ^ d * gx)) * gy) * (gy⁻¹ * gx⁻¹ ^ d)
        = gx⁻¹ * (gx⁻¹ * (gx * gx ^ d)) * gx⁻¹ ^ d := by rw [hc1]; simp [mul_assoc]
      _ = gx⁻¹ * (gx ^ d * gx⁻¹ ^ d) := by simp [mul_assoc]
      _ = gx⁻¹ := by rw [hc2, mul_one]
  rw [ep6] at p6

  have p7 := reachable_pair_inv0 gx⁻¹ (gy⁻¹ * gx⁻¹ ^ d)
  rw [inv_inv] at p7
  exact p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans
    (p7.trans (reachable_strip_gxInv_right d)))))))

theorem reachable_MS_Direct_all (n : ℕ) : Reachable (MS_Direct n) (standard 2) := by
  have hstart : MS_Direct n = MS_Direct_Stage n 1 := by
    unfold MS_Direct MS_Direct_Stage; rw [pow_one]
  rw [hstart]
  have s1 := reachable_MS_Direct_iter n 1
  rw [Nat.mul_one] at s1
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have heq : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [heq] at s1
  exact s1.trans (reachable_MS_Direct_zero_succ (2 ^ n - 1))

theorem stableReachable_MS_Direct_all (n : ℕ) :
    StableReachable ⟨2, MS_Direct n⟩ ⟨2, standard 2⟩ :=
  (reachable_MS_Direct_all n).stable

theorem presentsTrivialGroup_MS_Direct_all (n : ℕ) :
    PresentsTrivialGroup (MS_Direct n) :=
  presentsTrivialGroup_of_reachable (reachable_MS_Direct_all n)

end TwoFamilies
