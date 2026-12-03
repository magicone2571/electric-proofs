import Bluepug.Moves
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Bluepug.Group

/-! A uniform AC proof for the Miller–Schupp family. -/
namespace MillerSchupp

open AC Bluepug Function

/-- MS(n) on the official `AC.Relators 2`: r0 = y⁻¹x⁻¹yx⁻¹yx, r1 = y⁻¹^(n+1) x⁻¹ yⁿ x. -/
def MS (n : ℕ) : Relators 2 :=
  ![(FreeGroup.of 1)⁻¹ * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ *
      FreeGroup.of 1 * FreeGroup.of 0,
    ((FreeGroup.of 1)⁻¹) ^ (n + 1) * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1) ^ n * FreeGroup.of 0]

theorem comp_update_apply {n : ℕ} (f : Word n → Word n) (R : Relators n) (i : Fin n) (v : Word n) :
    f ∘ update R i v = update (f ∘ R) i (f v) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [update_of_ne hk]

theorem step_comp_equiv {n : ℕ} (φ : Word n ≃* Word n) {R S : Relators n} (h : Step R S) :
    Step (φ ∘ R) (φ ∘ S) := by
  cases h with
  | inv i =>
    rw [comp_update_apply, map_inv]
    exact Step.inv (φ ∘ R) i
  | mulRight i j hij =>
    rw [comp_update_apply, map_mul]
    exact Step.mulRight (φ ∘ R) i j hij
  | conj i w =>
    rw [comp_update_apply, map_mul, map_mul, map_inv]
    exact Step.conj (φ ∘ R) i (φ w)

theorem reachable_comp_equiv {n : ℕ} (φ : Word n ≃* Word n) {R S : Relators n}
    (h : Reachable R S) : Reachable (φ ∘ R) (φ ∘ S) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (step_comp_equiv φ hs)

-- ============================================================================
-- Section 2: Elementary Whitehead Automorphisms `whEquiv (op : ℕ)` (`op = 0..7`)
-- ============================================================================

def whGen (op : ℕ) : Fin 2 → Word 2 :=
  match op with
  | 0 => ![gx * gy, gy]
  | 1 => ![gx * gy⁻¹, gy]
  | 2 => ![gy * gx, gy]
  | 3 => ![gy⁻¹ * gx, gy]
  | 4 => ![gx, gy * gx]
  | 5 => ![gx, gy * gx⁻¹]
  | 6 => ![gx, gx * gy]
  | 7 => ![gx, gx⁻¹ * gy]
  | _ => FreeGroup.of

def whHom (op : ℕ) : Word 2 →* Word 2 := FreeGroup.lift (whGen op)

def whInvOp (op : ℕ) : ℕ :=
  match op with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | 7 => 6
  | k => k

@[simp] theorem whHom_of (op : ℕ) (i : Fin 2) :
    whHom op (FreeGroup.of i) = whGen op i := by
  simp [whHom]

theorem whHom_comp_inv (op : ℕ) :
    (whHom op).comp (whHom (whInvOp op)) = MonoidHom.id (Word 2) := by
  apply FreeGroup.ext_hom
  intro i
  match op with
  | 0 | 2 | 4 | 6 =>
    fin_cases i <;>
      simp [whInvOp, whGen, gx, gy, map_mul, map_inv]
  | 1 | 3 | 5 | 7 =>
    fin_cases i <;>
      simp [whInvOp, whGen, gx, gy, map_mul]
  | _ + 8 =>
    fin_cases i <;> rfl

theorem whInvOp_involutive (op : ℕ) : whInvOp (whInvOp op) = op := by
  match op with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 8 => rfl

def whEquiv (op : ℕ) : Word 2 ≃* Word 2 where
  toFun := whHom op
  invFun := whHom (whInvOp op)
  left_inv w := by
    have h := whHom_comp_inv (whInvOp op)
    rw [whInvOp_involutive] at h
    exact DFunLike.congr_fun h w
  right_inv w := DFunLike.congr_fun (whHom_comp_inv op) w
  map_mul' := map_mul (whHom op)

@[simp] theorem whEquiv_apply (op : ℕ) (w : Word 2) : whEquiv op w = whHom op w := rfl
@[simp] theorem whEquiv_symm_apply (op : ℕ) (w : Word 2) :
    (whEquiv op).symm w = whHom (whInvOp op) w := rfl

def whInvRoute (op : ℕ) : List ℕ :=
  match op with
  | 0 => [2]
  | 1 => [3]
  | 2 => [0, 3, 0]
  | 3 => [0, 2, 0]
  | 4 => [4]
  | 5 => [5]
  | 6 => [1, 5, 1]
  | 7 => [1, 4, 1]
  | _ => []

theorem reachable_whInv_standard (op : ℕ) :
    Reachable ((whEquiv op).symm ∘ standard 2) (standard 2) := by
  apply reachable_of_applyRoute (ms := whInvRoute op)
  have hstart : (whEquiv op).symm ∘ standard 2 = whGen (whInvOp op) := by
    funext i; simp [standard]
  rw [hstart]
  match op with
  | 0 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, inv_mul_cancel_right]
  | 1 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, mul_inv_cancel_right]
  | 2 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, mul_inv_rev,
        inv_inv, mul_assoc]
  | 3 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, mul_inv_rev,
        inv_inv, inv_mul_cancel_right]
  | 4 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, inv_mul_cancel_right]
  | 5 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, mul_inv_cancel_right]
  | 6 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, mul_inv_rev,
        inv_inv, mul_assoc]
  | 7 =>
    funext i; fin_cases i <;>
      simp [whInvOp, whInvRoute, applyRoute, move, whGen, standard, gx, gy, mul_inv_rev,
        inv_inv, inv_mul_cancel_right]
  | _ + 8 =>
    funext i; fin_cases i <;> rfl

/-- **Master `Q*` Pullback Theorem**: if `whEquiv op ∘ R` reaches `standard 2`, so does `R`. -/
theorem reachable_of_whEquiv (op : ℕ) {R : Relators 2}
    (h : Reachable (whEquiv op ∘ R) (standard 2)) : Reachable R (standard 2) := by
  have h1 := reachable_comp_equiv (whEquiv op).symm h
  have h2 : (whEquiv op).symm ∘ (whEquiv op ∘ R) = R := by
    funext i; exact (whEquiv op).symm_apply_apply (R i)
  rw [h2] at h1
  exact h1.trans (reachable_whInv_standard op)

def B0 : Word 2 := gy⁻¹ * (gx⁻¹ * gx⁻¹) * gy * gx

/-- Parametric `BS(1, 2)` doubling state: `Q k m = ![y⁻¹ x⁻² y x, y^k x^m (y⁻¹)^(k+1) x⁻¹]`. -/
def Q (k m : ℕ) : Relators 2 :=
  ![B0, gy ^ k * gx ^ m * gy⁻¹ ^ (k + 1) * gx⁻¹]

theorem pow_mul_inv_pow (w : Word 2) (k : ℕ) : w ^ k * w⁻¹ ^ k = 1 := by
  rw [inv_pow, mul_inv_cancel]

theorem inv_pow_mul_pow (w : Word 2) (k : ℕ) : w⁻¹ ^ k * w ^ k = 1 := by
  rw [inv_pow, inv_mul_cancel]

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

/-- Under `whEquiv 0` (`x ↦ x * y`), `MS n` transforms into `Q n 1` in two conjugations! -/
theorem reachable_wh0_MS_to_Q (n : ℕ) :
    Reachable (whEquiv 0 ∘ MS n) (Q n 1) := by
  have hstart : whEquiv 0 ∘ MS n =
      ![gy⁻¹ * B0 * gy, gy⁻¹ ^ (n + 1) * (gy⁻¹ * gx⁻¹) * gy ^ n * (gx * gy)] := by
    funext i
    fin_cases i
    · simp [MS, B0, whGen, gx, gy, map_mul, map_inv, mul_inv_rev, mul_assoc,
        mul_inv_cancel_left]
    · simp [MS, whGen, gx, gy, map_mul, map_inv, map_pow, mul_inv_rev, mul_assoc]
  rw [hstart]
  have h1 := reachable_pair_conj0 (gy⁻¹ * B0 * gy)
    (gy⁻¹ ^ (n + 1) * (gy⁻¹ * gx⁻¹) * gy ^ n * (gx * gy)) gy
  have eq1 : gy * (gy⁻¹ * B0 * gy) * gy⁻¹ = B0 := by
    simp [mul_assoc, mul_inv_cancel_left]
  rw [eq1] at h1
  have h2 := reachable_pair_conj1 B0
    (gy⁻¹ ^ (n + 1) * (gy⁻¹ * gx⁻¹) * gy ^ n * (gx * gy))
    (gx * gy * gy ^ (n + 1))
  have eq2 : (gx * gy * gy ^ (n + 1)) *
      (gy⁻¹ ^ (n + 1) * (gy⁻¹ * gx⁻¹) * gy ^ n * (gx * gy)) *
      (gx * gy * gy ^ (n + 1))⁻¹ = gy ^ n * gx ^ 1 * gy⁻¹ ^ (n + 1) * gx⁻¹ := by
    have hc1 : gy ^ (n + 1) * gy⁻¹ ^ (n + 1) = 1 := pow_mul_inv_pow gy (n + 1)
    have hc2 : (gy ^ (n + 1))⁻¹ = gy⁻¹ ^ (n + 1) := (inv_pow gy (n + 1)).symm
    have hc3 : gy * gy⁻¹ ^ (n + 1) = gy⁻¹ ^ n := by
      rw [pow_succ', mul_inv_cancel_left]
    calc
      (gx * gy * gy ^ (n + 1)) * (gy⁻¹ ^ (n + 1) * (gy⁻¹ * gx⁻¹) * gy ^ n * (gx * gy)) *
          (gx * gy * gy ^ (n + 1))⁻¹
        = gx * gy * (gy ^ (n + 1) * gy⁻¹ ^ (n + 1)) * gy⁻¹ * gx⁻¹ * gy ^ n * gx * gy *
            ((gy ^ (n + 1))⁻¹ * gy⁻¹ * gx⁻¹) := by
          simp [mul_inv_rev, mul_assoc]
      _ = gy ^ n * gx * (gy * gy⁻¹ ^ (n + 1)) * gy⁻¹ * gx⁻¹ := by
          rw [hc1, hc2]
          simp [mul_assoc]
      _ = gy ^ n * gx ^ 1 * gy⁻¹ ^ (n + 1) * gx⁻¹ := by
          rw [hc3, pow_one, pow_succ]
          simp [mul_assoc]
  rw [eq2] at h2
  exact h1.trans h2

/-- Single `BS(1, 2)` doubling rewrite: `![B0, y x y⁻¹ V]` reaches `![B0, x² V]`. -/
theorem reachable_double_one (V : Word 2) :
    Reachable ![B0, gy * gx * gy⁻¹ * V] ![B0, gx * gx * V] := by
  have s1 := reachable_pair_conj1 B0 (gy * gx * gy⁻¹ * V) (gy * gx⁻¹ * gy⁻¹)
  have e1 : (gy * gx⁻¹ * gy⁻¹) * (gy * gx * gy⁻¹ * V) * (gy * gx⁻¹ * gy⁻¹)⁻¹ =
      V * gy * gx * gy⁻¹ := by
    simp [mul_inv_rev, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  rw [e1] at s1
  have s2 := reachable_pair_inv0 B0 (V * gy * gx * gy⁻¹)
  have e2 : B0⁻¹ = gx⁻¹ * gy⁻¹ * (gx * gx) * gy := by
    simp [B0, mul_inv_rev, mul_assoc]
  rw [e2] at s2
  have s3 := reachable_pair_conj0 (gx⁻¹ * gy⁻¹ * (gx * gx) * gy) (V * gy * gx * gy⁻¹) gy
  have e3 : gy * (gx⁻¹ * gy⁻¹ * (gx * gx) * gy) * gy⁻¹ = gy * gx⁻¹ * gy⁻¹ * (gx * gx) := by
    simp [mul_assoc]
  rw [e3] at s3
  have s4 := reachable_pair_mul10 (gy * gx⁻¹ * gy⁻¹ * (gx * gx)) (V * gy * gx * gy⁻¹)
  have e4 : (V * gy * gx * gy⁻¹) * (gy * gx⁻¹ * gy⁻¹ * (gx * gx)) = V * (gx * gx) := by
    simp [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]
  rw [e4] at s4
  have s5 := reachable_pair_conj0 (gy * gx⁻¹ * gy⁻¹ * (gx * gx)) (V * (gx * gx)) gy⁻¹
  have e5 : gy⁻¹ * (gy * gx⁻¹ * gy⁻¹ * (gx * gx)) * (gy⁻¹)⁻¹ = B0⁻¹ := by
    simp [B0, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [e5] at s5
  have s6 := reachable_pair_inv0 B0⁻¹ (V * (gx * gx))
  rw [inv_inv] at s6
  have s7 := reachable_pair_conj1 B0 (V * (gx * gx)) (gx * gx)
  have e7 : (gx * gx) * (V * (gx * gx)) * (gx * gx)⁻¹ = gx * gx * V := by
    simp [mul_inv_rev, mul_assoc]
  rw [e7] at s7
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

/-- Arbitrary-exponent `BS(1, 2)` doubling: `![B0, y x^m y⁻¹ U]` reaches `![B0, x^(2*m) U]`. -/
theorem reachable_double_pow (m : ℕ) : ∀ U : Word 2,
    Reachable ![B0, gy * gx ^ m * gy⁻¹ * U] ![B0, gx ^ (2 * m) * U] := by
  induction m with
  | zero =>
    intro U
    have heq : gy * gx ^ 0 * gy⁻¹ * U = gx ^ (2 * 0) * U := by simp
    rw [heq]
    exact Relation.ReflTransGen.refl
  | succ m ih =>
    intro U
    have hsplit : gy * gx ^ (m + 1) * gy⁻¹ * U =
        gy * gx * gy⁻¹ * (gy * gx ^ m * gy⁻¹ * U) := by
      rw [pow_succ']
      simp [mul_assoc, inv_mul_cancel_left]
    rw [hsplit]
    have s1 := reachable_double_one (gy * gx ^ m * gy⁻¹ * U)
    have s2 := reachable_pair_conj1 B0 (gx * gx * (gy * gx ^ m * gy⁻¹ * U)) (gx⁻¹ * gx⁻¹)
    have e2 : (gx⁻¹ * gx⁻¹) * (gx * gx * (gy * gx ^ m * gy⁻¹ * U)) * (gx⁻¹ * gx⁻¹)⁻¹ =
        gy * gx ^ m * gy⁻¹ * (U * (gx * gx)) := by
      simp [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [e2] at s2
    have s3 := ih (U * (gx * gx))
    have s4 := reachable_pair_conj1 B0 (gx ^ (2 * m) * (U * (gx * gx))) (gx * gx)
    have e4 : (gx * gx) * (gx ^ (2 * m) * (U * (gx * gx))) * (gx * gx)⁻¹ =
        gx ^ (2 * (m + 1)) * U := by
      have hcomm : gx * (gx * gx ^ (2 * m)) = gx ^ (2 * (m + 1)) := by
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, pow_succ', pow_succ']
      calc
        (gx * gx) * (gx ^ (2 * m) * (U * (gx * gx))) * (gx * gx)⁻¹
          = (gx * (gx * gx ^ (2 * m))) * U := by simp [mul_inv_rev, mul_assoc]
        _ = gx ^ (2 * (m + 1)) * U := by rw [hcomm]
    rw [e4] at s4
    exact s1.trans (s2.trans (s3.trans s4))

/-- One outer Miller–Schupp peel: `Q (k + 1) m` reaches `Q k (2 * m)`. -/
theorem reachable_Q_step (k m : ℕ) : Reachable (Q (k + 1) m) (Q k (2 * m)) := by
  unfold Q
  have s1 := reachable_pair_conj1 B0
    (gy ^ (k + 1) * gx ^ m * gy⁻¹ ^ (k + 2) * gx⁻¹) (gy⁻¹ ^ k)
  have e1 : gy⁻¹ ^ k * (gy ^ (k + 1) * gx ^ m * gy⁻¹ ^ (k + 2) * gx⁻¹) * (gy⁻¹ ^ k)⁻¹ =
      gy * gx ^ m * gy⁻¹ * (gy⁻¹ ^ (k + 1) * gx⁻¹ * gy ^ k) := by
    have hc1 : gy⁻¹ ^ k * gy ^ (k + 1) = gy := by
      rw [pow_succ, ← mul_assoc, inv_pow_mul_pow, one_mul]
    have hc2 : (gy⁻¹ ^ k)⁻¹ = gy ^ k := by rw [inv_pow, inv_inv]
    have hc3 : gy⁻¹ ^ (k + 2) = gy⁻¹ * gy⁻¹ ^ (k + 1) := pow_succ' gy⁻¹ (k + 1)
    calc
      gy⁻¹ ^ k * (gy ^ (k + 1) * gx ^ m * gy⁻¹ ^ (k + 2) * gx⁻¹) * (gy⁻¹ ^ k)⁻¹
        = (gy⁻¹ ^ k * gy ^ (k + 1)) * gx ^ m * gy⁻¹ ^ (k + 2) * gx⁻¹ * gy ^ k := by
          rw [hc2]; simp [mul_assoc]
      _ = gy * gx ^ m * gy⁻¹ * (gy⁻¹ ^ (k + 1) * gx⁻¹ * gy ^ k) := by
          rw [hc1, hc3]; simp [mul_assoc]
  rw [e1] at s1
  have s2 := reachable_double_pow m (gy⁻¹ ^ (k + 1) * gx⁻¹ * gy ^ k)
  have s3 := reachable_pair_conj1 B0
    (gx ^ (2 * m) * (gy⁻¹ ^ (k + 1) * gx⁻¹ * gy ^ k)) (gy ^ k)
  have e3 : gy ^ k * (gx ^ (2 * m) * (gy⁻¹ ^ (k + 1) * gx⁻¹ * gy ^ k)) * (gy ^ k)⁻¹ =
      gy ^ k * gx ^ (2 * m) * gy⁻¹ ^ (k + 1) * gx⁻¹ := by
    simp [mul_assoc]
  rw [e3] at s3
  exact s1.trans (s2.trans s3)

theorem reachable_Q_iter (k : ℕ) : ∀ m : ℕ, Reachable (Q k m) (Q 0 (2 ^ k * m)) := by
  induction k with
  | zero =>
    intro m; simp
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro m
    have s1 := reachable_Q_step k m
    have s2 := ih (2 * m)
    have eqp : 2 ^ k * (2 * m) = 2 ^ (k + 1) * m := by
      rw [Nat.pow_succ, Nat.mul_assoc]
    rw [eqp] at s2
    exact s1.trans s2

theorem reachable_strip_gx (d : ℕ) : Reachable ![gx, gx ^ d * gy⁻¹] (standard 2) := by
  have hloop : Reachable ![gx, gx ^ d * gy⁻¹] ![gx, gy⁻¹] := by
    induction d with
    | zero =>
      simp; exact Relation.ReflTransGen.refl
    | succ d ih =>
      have s1 := reachable_pair_conj1 gx (gx ^ (d + 1) * gy⁻¹) gx⁻¹
      have e1 : gx⁻¹ * (gx ^ (d + 1) * gy⁻¹) * (gx⁻¹)⁻¹ = gx ^ d * gy⁻¹ * gx := by
        rw [pow_succ']
        simp [mul_assoc, inv_mul_cancel_left]
      rw [e1] at s1
      have s2 := reachable_pair_mulInv10 gx (gx ^ d * gy⁻¹ * gx)
      have e2 : (gx ^ d * gy⁻¹ * gx) * gx⁻¹ = gx ^ d * gy⁻¹ := by simp [mul_assoc]
      rw [e2] at s2
      exact s1.trans (s2.trans ih)
  have s_inv := reachable_pair_inv1 gx gy⁻¹
  rw [inv_inv] at s_inv
  have hstd : ![gx, gy] = standard 2 := by funext i; fin_cases i <;> rfl
  rw [hstd] at s_inv
  exact hloop.trans s_inv

/-- **6-Move Exact Phase-2 Collapse** from `Q 0 (d + 1)` to `AC.standard 2`. -/
theorem reachable_Q_zero_succ (d : ℕ) : Reachable (Q 0 (d + 1)) (standard 2) := by
  unfold Q
  have h0 : gy ^ 0 * gx ^ (d + 1) * gy⁻¹ ^ 1 * gx⁻¹ = gx * gx ^ d * gy⁻¹ * gx⁻¹ := by
    rw [pow_zero, one_mul, pow_one, pow_succ']
  rw [h0]
  have s0 := reachable_pair_conj1 B0 (gx * gx ^ d * gy⁻¹ * gx⁻¹) gx⁻¹
  have e0 : gx⁻¹ * (gx * gx ^ d * gy⁻¹ * gx⁻¹) * (gx⁻¹)⁻¹ = gx ^ d * gy⁻¹ := by
    simp [mul_assoc, inv_mul_cancel_left]
  rw [e0] at s0
  -- Now at `![B0, gx ^ d * gy⁻¹]`: apply our 5-step Phase-2 collapse on row 0 -> `![gx, gx ^ d * gy⁻¹]`!
  have p1 := reachable_pair_conj0 B0 (gx ^ d * gy⁻¹) gy
  have ep1 : gy * B0 * gy⁻¹ = gx⁻¹ * gx⁻¹ * gy * gx * gy⁻¹ := by
    simp [B0, mul_assoc, mul_inv_cancel_left]
  rw [ep1] at p1
  have p2 := reachable_pair_mulInv01 (gx⁻¹ * gx⁻¹ * gy * gx * gy⁻¹) (gx ^ d * gy⁻¹)
  have ep2 : (gx⁻¹ * gx⁻¹ * gy * gx * gy⁻¹) * (gx ^ d * gy⁻¹)⁻¹ =
      gx⁻¹ * gx⁻¹ * gy * gx * (gx ^ d)⁻¹ := by
    simp [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [ep2] at p2
  have p3 := reachable_pair_conj0 (gx⁻¹ * gx⁻¹ * gy * gx * (gx ^ d)⁻¹) (gx ^ d * gy⁻¹) (gx * gx)
  have ep3 : (gx * gx) * (gx⁻¹ * gx⁻¹ * gy * gx * (gx ^ d)⁻¹) * (gx * gx)⁻¹ =
      gy * gx * (gx ^ d)⁻¹ * gx⁻¹ * gx⁻¹ := by
    simp [mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  rw [ep3] at p3
  have p4 := reachable_pair_inv0 (gy * gx * (gx ^ d)⁻¹ * gx⁻¹ * gx⁻¹) (gx ^ d * gy⁻¹)
  have ep4 : (gy * gx * (gx ^ d)⁻¹ * gx⁻¹ * gx⁻¹)⁻¹ = gx * gx ^ d * gy⁻¹ := by
    have hcomm : gx * (gx ^ d * (gx⁻¹ * gy⁻¹)) = gx ^ d * gy⁻¹ := by
      calc
        gx * (gx ^ d * (gx⁻¹ * gy⁻¹))
          = (gx * gx ^ d) * (gx⁻¹ * gy⁻¹) := by simp [mul_assoc]
        _ = (gx ^ d * gx) * (gx⁻¹ * gy⁻¹) := by rw [← pow_succ', pow_succ]
        _ = gx ^ d * gy⁻¹ := by simp [mul_assoc]
    calc
      (gy * gx * (gx ^ d)⁻¹ * gx⁻¹ * gx⁻¹)⁻¹
        = gx * (gx * (gx ^ d * (gx⁻¹ * gy⁻¹))) := by simp [mul_inv_rev, mul_assoc]
      _ = gx * gx ^ d * gy⁻¹ := by rw [hcomm, ← mul_assoc]
  rw [ep4] at p4
  have p5 := reachable_pair_mulInv01 (gx * gx ^ d * gy⁻¹) (gx ^ d * gy⁻¹)
  have ep5 : (gx * gx ^ d * gy⁻¹) * (gx ^ d * gy⁻¹)⁻¹ = gx := by
    simp [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  rw [ep5] at p5
  exact s0.trans (p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (reachable_strip_gx d))))))

/-- **Main Theorem (All-`n` Miller–Schupp Andrews–Curtis Trivializability)**:
    Every presentation `MS n` (`n : ℕ`) reaches `AC.standard 2` via finite official AC steps! -/
theorem reachable_MS_all (n : ℕ) : Reachable (MS n) (standard 2) := by
  apply reachable_of_whEquiv 0
  have s1 := reachable_wh0_MS_to_Q n
  have s2 := reachable_Q_iter n 1
  rw [Nat.mul_one] at s2
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have heq : 2 ^ n = (2 ^ n - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [heq] at s2
  exact s1.trans (s2.trans (reachable_Q_zero_succ (2 ^ n - 1)))

/-- Every `MS n` (`n : ℕ`) is stably AC-trivializable in the official `AC.StableReachable` sense. -/
theorem stableReachable_MS_all (n : ℕ) :
    StableReachable ⟨2, MS n⟩ ⟨2, standard 2⟩ :=
  (reachable_MS_all n).stable

/-- Every `MS n` (`n : ℕ`) presents the trivial group (`AC.PresentsTrivialGroup`). -/
theorem presentsTrivialGroup_MS_all (n : ℕ) :
    PresentsTrivialGroup (MS n) :=
  presentsTrivialGroup_of_reachable (reachable_MS_all n)

end MillerSchupp
