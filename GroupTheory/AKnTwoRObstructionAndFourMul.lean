import AKnThreeTDualObstruction

/-! Two braid factors, four-multiplication first primitives and a free-product sawtooth bound. -/

namespace AKnTwoRObstructionAndFourMul

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj)
open TheoremBAllN
open AKnTwoTAllN
open AKnThreeTAnalysis
open AKnZnQuotient
open AKnZnBridgeObstruction
open AKnThreeTDualObstruction

-- ============================================================================
-- Section 1: All-`tCount` Christoffel Primitives for `|r| ≤ 2` & `rCount ≤ 2` Impossibility
-- ============================================================================

private def autXYInvHom : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * gy⁻¹, gy]

private def autXYHom : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * gy, gy]

private def autXYInv : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv autXYInvHom autXYHom
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXYInvHom, autXYHom, gx, gy]
      · simp [autXYInvHom, autXYHom, gx, gy])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXYInvHom, autXYHom, gx, gy]
      · simp [autXYInvHom, autXYHom, gx, gy])

private def autYXInvPowHom (k : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx, gy * (gx ^ k)⁻¹]

private def autYXPowHom (k : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx, gy * gx ^ k]

private def autYXInvPow (k : ℕ) : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv (autYXInvPowHom k) (autYXPowHom k)
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autYXInvPowHom, autYXPowHom, gx, gy]
      · simp [autYXInvPowHom, autYXPowHom, gx, gy])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autYXInvPowHom, autYXPowHom, gx, gy]
      · simp [autYXInvPowHom, autYXPowHom, gx, gy])

private def autXMulYInvPowHom (m : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * (gy⁻¹) ^ m, gy]

private def autXMulYPowHom (m : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * gy ^ m, gy]

private def autXMulYInvPow (m : ℕ) : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv (autXMulYInvPowHom m) (autXMulYPowHom m)
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXMulYInvPowHom, autXMulYPowHom, gx, gy]
      · simp [autXMulYInvPowHom, autXMulYPowHom, gx, gy])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXMulYInvPowHom, autXMulYPowHom, gx, gy]
      · simp [autXMulYInvPowHom, autXMulYPowHom, gx, gy])

private def psiBlock (k : ℕ) : Word 2 ≃* Word 2 :=
  (autYXInvPow k).trans autXYInv

private theorem isPrimitive_aut_local (φ : Word 2 ≃* Word 2) {w : Word 2} (hw : IsPrimitive w) :
    IsPrimitive (φ w) := by
  obtain ⟨ψ, hψ⟩ := hw
  exact ⟨ψ.trans φ, by simp [MulEquiv.trans_apply, hψ]⟩

private theorem psiBlock_gx (k : ℕ) : psiBlock k gx = gx * gy⁻¹ := by
  simp [psiBlock, autYXInvPow, autXYInv, autYXInvPowHom, autXYInvHom, gx, gy]

private theorem psiBlock_gy_inv (k : ℕ) : psiBlock k gy⁻¹ = wSlope1 k := by
  unfold psiBlock wSlope1
  simp [autYXInvPow, autXYInv, autYXInvPowHom, autXYInvHom, gx, gy]

private theorem psiBlock_gx_gy_inv_succ (k : ℕ) :
    psiBlock k (gx * gy⁻¹) = wSlope1 (k + 1) := by
  rw [map_mul, psiBlock_gx, psiBlock_gy_inv]
  unfold wSlope1
  rw [pow_succ' (gx * gy⁻¹) k]
  group

private theorem expSum_pow_int (i : Fin 2) (w : Word 2) (k : ℕ) :
    expSum i (w ^ k) = (k : ℤ) * expSum i w := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, expSum_mul, ih]; push_cast; ring

theorem goodPosWord_pow_succ {u : Word 2} (hu : GoodPosWord u) :
    ∀ m : ℕ, GoodPosWord (u ^ (m + 1))
  | 0 => by simpa using hu
  | m + 1 => by
      rw [pow_succ u (m + 1)]
      exact .mul (goodPosWord_pow_succ hu m) hu

/-- Christoffel primitive family for `r = +1, t = m + 1` (`((m + 1)n + 1, -((m + 1)(n + 1) + 1))`). -/
def wR1Pos (n m : ℕ) : Word 2 :=
  (gx * gy⁻¹) * (wSlope1 n) ^ (m + 1)

theorem isPrimitive_wR1Pos (n m : ℕ) : IsPrimitive (wR1Pos n m) := by
  have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
  have h1 : IsPrimitive (psiBlock n (autXMulYInvPow (m + 1) gx)) :=
    isPrimitive_aut_local (psiBlock n) (isPrimitive_aut_local (autXMulYInvPow (m + 1)) hgx)
  have heval : psiBlock n (autXMulYInvPow (m + 1) gx) = wR1Pos n m := by
    have hs1 : autXMulYInvPow (m + 1) gx = gx * (gy⁻¹) ^ (m + 1) := by
      simp [autXMulYInvPow, autXMulYInvPowHom, gx, gy]
    rw [hs1, map_mul, map_pow, psiBlock_gx, psiBlock_gy_inv]
    rfl
  rwa [heval] at h1

theorem goodPosWord_wR1Pos {n : ℕ} (hn : 3 ≤ n) (m : ℕ) : GoodPosWord (wR1Pos n m) := by
  have hn_eq : n = (n - 1) + 1 := by omega
  unfold wR1Pos
  rw [hn_eq]
  exact .prependB1 (goodPosWord_pow_succ (goodPosWord_wSlope1_succ (n - 1)) m)

theorem expSum_wR1Pos (n m : ℕ) :
    expSum 0 (wR1Pos n m) = 1 + ((m : ℤ) + 1) * (n : ℤ) ∧
    expSum 1 (wR1Pos n m) = -(1 + ((m : ℤ) + 1) * ((n : ℤ) + 1)) := by
  have hx0 : expSum 0 gx = 1 := by simp [gx, expSum_of]
  have hx1 : expSum 1 gx = 0 := by simp [gx, expSum_of]
  have hy0 : expSum 0 gy = 0 := by simp [gy, expSum_of]
  have hy1 : expSum 1 gy = 1 := by simp [gy, expSum_of]
  unfold wR1Pos
  simp only [expSum_mul, expSum_pow_int, expSum_inv, hx0, hx1, hy0, hy1,
    (expSum_wSlope1 n).1, (expSum_wSlope1 n).2]
  push_cast
  constructor <;> ring

/-- Christoffel primitive family for `r = -1, t = m + 1` (`((m + 1)n - 1, -((m + 1)(n + 1) - 1))`). -/
def wR1Neg (n m : ℕ) : Word 2 :=
  (wSlope1 n) ^ m * wSlope1 (n - 1)

theorem isPrimitive_wR1Neg {n : ℕ} (hn : 1 ≤ n) (m : ℕ) : IsPrimitive (wR1Neg n m) := by
  have h1 : IsPrimitive (psiBlock (n - 1) (wSlope1 m)) :=
    isPrimitive_aut_local (psiBlock (n - 1)) (isPrimitive_wSlope1 m)
  have heval : psiBlock (n - 1) (wSlope1 m) = wR1Neg n m := by
    unfold wSlope1 wR1Neg
    rw [map_mul, map_pow, psiBlock_gx_gy_inv_succ (n - 1), psiBlock_gy_inv (n - 1)]
    have hn_eq : (n - 1) + 1 = n := by omega
    rw [hn_eq]
  rwa [heval] at h1

theorem goodPosWord_wR1Neg {n : ℕ} (hn : 3 ≤ n) (m : ℕ) : GoodPosWord (wR1Neg n m) := by
  have hnm1 : wSlope1 (n - 1) = wSlope1 ((n - 2) + 1) := by congr 1; omega
  have hg_nm1 : GoodPosWord (wSlope1 (n - 1)) := by
    rw [hnm1]; exact goodPosWord_wSlope1_succ (n - 2)
  have hg_n : GoodPosWord (wSlope1 n) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]; exact goodPosWord_wSlope1_succ (n - 1)
  unfold wR1Neg
  cases m with
  | zero => simpa using hg_nm1
  | succ j => exact .mul (goodPosWord_pow_succ hg_n j) hg_nm1

theorem expSum_wR1Neg {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    expSum 0 (wR1Neg n m) = -1 + ((m : ℤ) + 1) * (n : ℤ) ∧
    expSum 1 (wR1Neg n m) = 1 - ((m : ℤ) + 1) * ((n : ℤ) + 1) := by
  unfold wR1Neg
  simp only [expSum_mul, expSum_pow_int, (expSum_wSlope1 n).1, (expSum_wSlope1 n).2,
    (expSum_wSlope1 (n - 1)).1, (expSum_wSlope1 (n - 1)).2]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast]
  constructor <;> ring

/-- Christoffel primitive family for `r = +2, t = 2q + 1` (`((2q + 1)n + 2, -((2q + 1)(n + 1) + 2))`). -/
def wR2Pos (n q : ℕ) : Word 2 :=
  ((gx * gy⁻¹) * (wSlope1 n) ^ q) * ((gx * gy⁻¹) * (wSlope1 n) ^ (q + 1))

theorem isPrimitive_wR2Pos (n q : ℕ) : IsPrimitive (wR2Pos n q) := by
  have hgyInv : IsPrimitive gy⁻¹ := isPrimitive_inv ⟨autSwapXY, by simp [autSwapXY_gx]⟩
  have h1 : IsPrimitive (psiBlock n (autXMulYInvPow q (autYXInvPow 2 gy⁻¹))) :=
    isPrimitive_aut_local (psiBlock n)
      (isPrimitive_aut_local (autXMulYInvPow q) (isPrimitive_aut_local (autYXInvPow 2) hgyInv))
  have heval : psiBlock n (autXMulYInvPow q (autYXInvPow 2 gy⁻¹)) = wR2Pos n q := by
    have hs1 : autYXInvPow 2 gy⁻¹ = gx ^ 2 * gy⁻¹ := by
      simp [autYXInvPow, autYXInvPowHom, gx, gy]
    have hs2 : autXMulYInvPow q (gx ^ 2 * gy⁻¹) =
        (gx * (gy⁻¹) ^ q) * (gx * (gy⁻¹) ^ (q + 1)) := by
      rw [pow_two, pow_succ (gy⁻¹) q]
      simp [autXMulYInvPow, autXMulYInvPowHom, gx, gy, mul_assoc]
    rw [hs1, hs2, map_mul, map_mul, map_mul, map_pow, map_pow, psiBlock_gx, psiBlock_gy_inv]
    rfl
  rwa [heval] at h1

theorem goodPosWord_wR2Pos {n : ℕ} (hn : 3 ≤ n) (q : ℕ) : GoodPosWord (wR2Pos n q) := by
  have hg_n : GoodPosWord (wSlope1 n) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]; exact goodPosWord_wSlope1_succ (n - 1)
  unfold wR2Pos
  cases q with
  | zero =>
      simp only [pow_zero, Nat.zero_add, pow_one, mul_one]
      exact .prependB1 (.prependB1 hg_n)
  | succ j =>
      exact .mul (.prependB1 (goodPosWord_pow_succ hg_n j))
        (.prependB1 (goodPosWord_pow_succ hg_n (j + 1)))

theorem expSum_wR2Pos (n q : ℕ) :
    expSum 0 (wR2Pos n q) = 2 + (2 * (q : ℤ) + 1) * (n : ℤ) ∧
    expSum 1 (wR2Pos n q) = -(2 + (2 * (q : ℤ) + 1) * ((n : ℤ) + 1)) := by
  have hx0 : expSum 0 gx = 1 := by simp [gx, expSum_of]
  have hx1 : expSum 1 gx = 0 := by simp [gx, expSum_of]
  have hy0 : expSum 0 gy = 0 := by simp [gy, expSum_of]
  have hy1 : expSum 1 gy = 1 := by simp [gy, expSum_of]
  unfold wR2Pos
  simp only [expSum_mul, expSum_pow_int, expSum_inv, hx0, hx1, hy0, hy1,
    (expSum_wSlope1 n).1, (expSum_wSlope1 n).2]
  push_cast
  constructor <;> ring

/-- Christoffel primitive family for `r = -2, t = 2j + 3` (`((2j + 3)n - 2, -((2j + 3)(n + 1) - 2))`). -/
def wR2NegSucc (n j : ℕ) : Word 2 :=
  (wSlope1 n) ^ (j + 1) * wSlope1 (n - 1) * (wSlope1 n) ^ j * wSlope1 (n - 1)

theorem isPrimitive_wR2NegSucc {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    IsPrimitive (wR2NegSucc n j) := by
  have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
  have h1 : IsPrimitive
      (psiBlock (n - 1) (autXYInv (autYXInvPow j (autXMulYInvPow 2 gx)))) :=
    isPrimitive_aut_local (psiBlock (n - 1))
      (isPrimitive_aut_local autXYInv
        (isPrimitive_aut_local (autYXInvPow j) (isPrimitive_aut_local (autXMulYInvPow 2) hgx)))
  have heval :
      psiBlock (n - 1) (autXYInv (autYXInvPow j (autXMulYInvPow 2 gx))) = wR2NegSucc n j := by
    have hs1 : autXMulYInvPow 2 gx = gx * (gy⁻¹) ^ 2 := by
      simp [autXMulYInvPow, autXMulYInvPowHom, gx, gy]
    have hs2 : autYXInvPow j (gx * (gy⁻¹) ^ 2) = gx * (gx ^ j * gy⁻¹) ^ 2 := by
      rw [pow_two, pow_two]
      simp [autYXInvPow, autYXInvPowHom, gx, gy]
    have hs3 : autXYInv (gx * (gx ^ j * gy⁻¹) ^ 2) =
        (gx * gy⁻¹) * ((gx * gy⁻¹) ^ j * gy⁻¹) ^ 2 := by
      simp [autXYInv, autXYInvHom, gx, gy]
    rw [hs1, hs2, hs3, map_mul, psiBlock_gx_gy_inv_succ (n - 1),
      map_pow, map_mul, map_pow, psiBlock_gx_gy_inv_succ (n - 1), psiBlock_gy_inv (n - 1)]
    have hn_eq : (n - 1) + 1 = n := by omega
    rw [hn_eq]
    unfold wR2NegSucc
    rw [pow_succ' (wSlope1 n) j, pow_two]
    group
  rwa [heval] at h1

theorem goodPosWord_wR2NegSucc {n : ℕ} (hn : 3 ≤ n) (j : ℕ) :
    GoodPosWord (wR2NegSucc n j) := by
  have hg_nm1 : GoodPosWord (wSlope1 (n - 1)) := by
    have hnm1 : wSlope1 (n - 1) = wSlope1 ((n - 2) + 1) := by congr 1; omega
    rw [hnm1]; exact goodPosWord_wSlope1_succ (n - 2)
  have hg_n : GoodPosWord (wSlope1 n) := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [hn_eq]; exact goodPosWord_wSlope1_succ (n - 1)
  unfold wR2NegSucc
  cases j with
  | zero =>
      simp only [pow_zero, Nat.zero_add, pow_one, mul_one]
      exact .mul (.mul hg_n hg_nm1) hg_nm1
  | succ m =>
      exact .mul (.mul (.mul (goodPosWord_pow_succ hg_n (m + 1)) hg_nm1)
        (goodPosWord_pow_succ hg_n m)) hg_nm1

theorem expSum_wR2NegSucc {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    expSum 0 (wR2NegSucc n j) = -2 + (2 * (j : ℤ) + 3) * (n : ℤ) ∧
    expSum 1 (wR2NegSucc n j) = 2 - (2 * (j : ℤ) + 3) * ((n : ℤ) + 1) := by
  unfold wR2NegSucc
  simp only [expSum_mul, expSum_pow_int, (expSum_wSlope1 n).1, (expSum_wSlope1 n).2,
    (expSum_wSlope1 (n - 1)).1, (expSum_wSlope1 (n - 1)).2]
  have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  rw [hcast]
  push_cast
  constructor <;> ring

/-- Every homomorphism `φ : Word 2 →* Word 2` acts linearly on `expSum 0`. -/
private theorem expSum_zero_hom_linear (φ : Word 2 →* Word 2) (u : Word 2) :
    expSum 0 (φ u) = expSum 0 u * expSum 0 (φ gx) + expSum 1 u * expSum 0 (φ gy) := by
  refine @Quot.ind _ _
    (fun z => expSum 0 (φ z) = expSum 0 z * expSum 0 (φ gx) + expSum 1 z * expSum 0 (φ gy))
    (fun L => ?_) u
  change expSum 0 (φ (FreeGroup.mk L)) =
    expSum 0 (FreeGroup.mk L) * expSum 0 (φ gx) + expSum 1 (FreeGroup.mk L) * expSum 0 (φ gy)
  induction L with
  | nil =>
      have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
      rw [h1, map_one]; simp
  | cons a as ih =>
      have hcons : FreeGroup.mk (a :: as) = FreeGroup.mk [a] * FreeGroup.mk as := by
        rw [FreeGroup.mul_mk]; rfl
      rw [hcons, map_mul, expSum_mul, expSum_mul, expSum_mul, ih]
      have hatom :
          expSum 0 (φ (FreeGroup.mk [a])) =
            expSum 0 (FreeGroup.mk [a]) * expSum 0 (φ gx) +
            expSum 1 (FreeGroup.mk [a]) * expSum 0 (φ gy) := by
        rcases a with ⟨j, pos⟩
        fin_cases j <;> cases pos
        · change expSum 0 (φ gx⁻¹) = expSum 0 gx⁻¹ * expSum 0 (φ gx) + expSum 1 gx⁻¹ * expSum 0 (φ gy)
          simp [gx, expSum_of, map_inv, expSum_inv]
        · change expSum 0 (φ gx) = expSum 0 gx * expSum 0 (φ gx) + expSum 1 gx * expSum 0 (φ gy)
          simp [gx, expSum_of]
        · change expSum 0 (φ gy⁻¹) = expSum 0 gy⁻¹ * expSum 0 (φ gx) + expSum 1 gy⁻¹ * expSum 0 (φ gy)
          simp [gy, expSum_of, map_inv, expSum_inv]
        · change expSum 0 (φ gy) = expSum 0 gy * expSum 0 (φ gx) + expSum 1 gy * expSum 0 (φ gy)
          simp [gy, expSum_of]
      rw [hatom]; ring

/-- **Bézout Coprimality of Exponent Sums for Primitive Words in `Word 2`:**
Every primitive word `w : Word 2` has coprime abelianization `(expSum 0 w, expSum 1 w)`. -/
theorem bezout_expSum_of_isPrimitive {w : Word 2} (hw : IsPrimitive w) :
    ∃ a b : ℤ, a * expSum 0 w + b * expSum 1 w = 1 := by
  obtain ⟨ψ, hψ⟩ := hw
  refine ⟨expSum 0 (ψ.symm gx), expSum 0 (ψ.symm gy), ?_⟩
  have hlin := expSum_zero_hom_linear ψ.symm.toMonoidHom w
  have hlhs : expSum 0 (ψ.symm w) = 1 := by
    rw [← hψ, ψ.symm_apply_apply]
    simp [expSum_of]
  change expSum 0 (ψ.symm w) = expSum 0 w * expSum 0 (ψ.symm gx) + expSum 1 w * expSum 0 (ψ.symm gy) at hlin
  rw [hlhs] at hlin
  linarith

private theorem int_mul_eq_one_right {c z : ℤ} (h : c * z = 1) : z = 1 ∨ z = -1 := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · right
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · nlinarith
    · simp at h
    · nlinarith
  · simp at h
  · left
    rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
    · nlinarith
    · simp at h
    · nlinarith

/-- Direct evaluation of `gx * gy⁻¹` (`(r, t) = (1, 0)`) in `ℤ_n * ℤ_{n+1}` (`n ≥ 3`):
non-empty cyclically reduced syllable list `[(false, 1), (true, n)]` with `hasBadSyl n = false`. -/
private theorem zn_good_of_conj_gx_mul_gy_inv {n : ℕ} (hn : 3 ≤ n)
    {u : Word 2} (hconj : IsConj u (gx * gy⁻¹)) :
    let g_u := rhoZn n (by omega) u
    cycRedZn n (evalWordZn g_u) ≠ [] ∧
    hasBadSyl n (cycRedZn n (evalWordZn g_u)) = false := by
  have hn2 : 2 ≤ n := by omega
  let L : List SylZn := [(false, 1), (true, n)]
  have hL_red : isRedZn n L = true := by
    simp only [L, isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
      decide_eq_true_eq, Bool.and_eq_true]
    exact ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
  have hL_rho : rhoZn n hn2 (gx * gy⁻¹) = evalSylZn n L := by
    have hx : rhoZn n hn2 gx = sylPermTotal n (false, 1) := by
      rw [rhoZn_gx, permXZn, sylPermTotal_valid n (validSyl_unit_x hn2)]
    have hY : rhoZn n hn2 gy⁻¹ = sylPermTotal n (true, n) := by
      rw [map_inv, rhoZn_gy, permYZn, ← sylPermTotal_valid n (validSyl_unit_y (by omega)),
        sylPermTotal_inv (by omega)]
      rfl
    rw [map_mul, hx, hY]
    simp [L, evalSylZn]
  have hL_cyc : cycRedZn n (evalWordZn (rhoZn n hn2 (gx * gy⁻¹))) = L := by
    rw [hL_rho, evalWordZn_evalSylZn n hL_red]
    apply cycRedZn_step_none
    change cycStepZn n ((false, 1) :: ([] ++ [(true, n)])) = none
    rw [cycStepZn_snoc, if_neg (by simp)]
  have hL_nobad : hasBadSyl n L = false := by
    simp [L, hasBadSyl, badSylPred]
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hmap : rhoZn n hn2 c * rhoZn n hn2 u * (rhoZn n hn2 c)⁻¹ = rhoZn n hn2 (gx * gy⁻¹) := by
    rw [← hc, map_mul, map_mul, map_inv]
  have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c) (rhoZn_mem_HZn hn2 u)
  rw [hmap, hL_cyc] at hrot
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hnil
    have hlen := isRotEqv_length hrot
    rw [hnil, List.length_nil] at hlen
    have hL_len : L.length = 2 := rfl
    omega
  · rw [← hasBadSyl_of_isRotEqv n hrot]
    exact hL_nobad

private theorem zn_good_of_conj_goodPosWord_local {n : ℕ} (hn : 3 ≤ n)
    {u v : Word 2} (hv : GoodPosWord v) (hconj : IsConj u v) :
    let g_u := rhoZn n (by omega) u
    cycRedZn n (evalWordZn g_u) ≠ [] ∧
    hasBadSyl n (cycRedZn n (evalWordZn g_u)) = false := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨L_v, hLv_ne, _, _, _, hLv_nobad, _, hLv_cyc⟩ := goodPosWord_zn_invariant hn hv
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hmap : rhoZn n hn2 c * rhoZn n hn2 u * (rhoZn n hn2 c)⁻¹ = rhoZn n hn2 v := by
    rw [← hc, map_mul, map_mul, map_inv]
  have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c) (rhoZn_mem_HZn hn2 u)
  rw [hmap, hLv_cyc] at hrot
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hnil
    have hlen := isRotEqv_length hrot
    rw [hnil, List.length_nil] at hlen
    exact hLv_ne (List.eq_nil_of_length_eq_zero hlen)
  · rw [← hasBadSyl_of_isRotEqv n hrot]
    exact hLv_nobad

/-- **Complete `ℤ_n * ℤ_{n+1}` Good-Syllable Theorem for All Primitive Words With `|r| ≤ 2` (`∀ n ≥ 3`):**
For any primitive word `w : Word 2` (`n ≥ 3`) satisfying
`expSum 0 w = r + n * t` and `expSum 1 w = -r - (n + 1) * t` with `|r| ≤ 2` (and arbitrary `t : ℤ`),
either `w` or `w⁻¹` maps under `rhoZn n` to a non-empty cyclically reduced syllable list with
`hasBadSyl n = false`. -/
theorem zn_good_of_primitive_abs_r_le_two {n : ℕ} (hn : 3 ≤ n)
    {w : Word 2} (hw : IsPrimitive w) {r t : ℤ}
    (he0 : expSum 0 w = r + (n : ℤ) * t)
    (he1 : expSum 1 w = -r - ((n : ℤ) + 1) * t)
    (hr : |r| ≤ 2) :
    (cycRedZn n (evalWordZn (rhoZn n (by omega) w)) ≠ [] ∧
      hasBadSyl n (cycRedZn n (evalWordZn (rhoZn n (by omega) w))) = false) ∨
    (cycRedZn n (evalWordZn (rhoZn n (by omega) w⁻¹)) ≠ [] ∧
      hasBadSyl n (cycRedZn n (evalWordZn (rhoZn n (by omega) w⁻¹))) = false) := by
  have pos_t_case :
      ∀ (u : Word 2) (r' t' : ℤ),
        IsPrimitive u →
        expSum 0 u = r' + (n : ℤ) * t' →
        expSum 1 u = -r' - ((n : ℤ) + 1) * t' →
        |r'| ≤ 2 →
        1 ≤ t' →
        cycRedZn n (evalWordZn (rhoZn n (by omega) u)) ≠ [] ∧
        hasBadSyl n (cycRedZn n (evalWordZn (rhoZn n (by omega) u))) = false := by
    intro u r' t' hu hu0 hu1 hr' ht'
    obtain ⟨a, b, hab⟩ := bezout_expSum_of_isPrimitive hu
    have hbez : (a - b) * r' + ((n : ℤ) * (a - b) - b) * t' = 1 := by
      rw [hu0, hu1] at hab; linarith
    have hr'_bds := abs_le.mp hr'
    have hr'_cases : r' = -2 ∨ r' = -1 ∨ r' = 0 ∨ r' = 1 ∨ r' = 2 := by omega
    rcases hr'_cases with rfl | rfl | rfl | rfl | rfl
    · -- `r' = -2`: `t'` is odd and `≥ 1`
      have ht_odd : t' % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one t' with h0 | h1
        · exfalso
          obtain ⟨q0, hq0⟩ : ∃ q0 : ℤ, t' = 2 * q0 := ⟨t' / 2, by omega⟩
          rw [hq0] at hbez
          have h2 : 2 * (-(a - b) + ((n : ℤ) * (a - b) - b) * q0) = 1 := by linarith
          omega
        · exact h1
      obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 2 * (q : ℤ) + 1 :=
        ⟨((t' - 1) / 2).toNat, by omega⟩
      cases q with
      | zero =>
          have ht1 : t' = 1 := by omega
          have hconj : IsConj u (wSlope1 (n - 2)) := by
            apply primitive_conj_of_expSum u (wSlope1 (n - 2)) hu (isPrimitive_wSlope1 (n - 2))
            · rw [hu0, ht1, (expSum_wSlope1 (n - 2)).1]; omega
            · rw [hu1, ht1, (expSum_wSlope1 (n - 2)).2]; omega
          have hg : GoodPosWord (wSlope1 (n - 2)) := by
            have hrew : wSlope1 (n - 2) = wSlope1 ((n - 3) + 1) := by congr 1; omega
            rw [hrew]; exact goodPosWord_wSlope1_succ (n - 3)
          exact zn_good_of_conj_goodPosWord_local hn hg hconj
      | succ j =>
          have hconj : IsConj u (wR2NegSucc n j) := by
            apply primitive_conj_of_expSum u (wR2NegSucc n j) hu
              (isPrimitive_wR2NegSucc (by omega) j)
            · rw [hu0, hq, (expSum_wR2NegSucc (by omega) j).1]; push_cast; ring
            · rw [hu1, hq, (expSum_wR2NegSucc (by omega) j).2]; push_cast; ring
          exact zn_good_of_conj_goodPosWord_local hn (goodPosWord_wR2NegSucc hn j) hconj
    · -- `r' = -1`: `t' = m + 1`
      obtain ⟨m, hm⟩ : ∃ m : ℕ, t' = (m : ℤ) + 1 := ⟨(t' - 1).toNat, by omega⟩
      have hconj : IsConj u (wR1Neg n m) := by
        apply primitive_conj_of_expSum u (wR1Neg n m) hu (isPrimitive_wR1Neg (by omega) m)
        · rw [hu0, hm, (expSum_wR1Neg (by omega) m).1]; ring
        · rw [hu1, hm, (expSum_wR1Neg (by omega) m).2]; ring
      exact zn_good_of_conj_goodPosWord_local hn (goodPosWord_wR1Neg hn m) hconj
    · -- `r' = 0`: Bézout forces `t' = 1`
      have ht1_or : t' = 1 ∨ t' = -1 :=
        int_mul_eq_one_right (by linarith : ((n : ℤ) * (a - b) - b) * t' = 1)
      have ht1 : t' = 1 := by omega
      have hconj : IsConj u (wSlope1 n) := by
        apply primitive_conj_of_expSum u (wSlope1 n) hu (isPrimitive_wSlope1 n)
        · rw [hu0, ht1, (expSum_wSlope1 n).1]; ring
        · rw [hu1, ht1, (expSum_wSlope1 n).2]; ring
      have hg : GoodPosWord (wSlope1 n) := by
        have hrew : wSlope1 n = wSlope1 ((n - 1) + 1) := by congr 1; omega
        rw [hrew]; exact goodPosWord_wSlope1_succ (n - 1)
      exact zn_good_of_conj_goodPosWord_local hn hg hconj
    · -- `r' = 1`: `t' = m + 1`
      obtain ⟨m, hm⟩ : ∃ m : ℕ, t' = (m : ℤ) + 1 := ⟨(t' - 1).toNat, by omega⟩
      have hconj : IsConj u (wR1Pos n m) := by
        apply primitive_conj_of_expSum u (wR1Pos n m) hu (isPrimitive_wR1Pos n m)
        · rw [hu0, hm, (expSum_wR1Pos n m).1]; ring
        · rw [hu1, hm, (expSum_wR1Pos n m).2]; ring
      exact zn_good_of_conj_goodPosWord_local hn (goodPosWord_wR1Pos hn m) hconj
    · -- `r' = 2`: `t'` is odd and `≥ 1`
      have ht_odd : t' % 2 = 1 := by
        rcases Int.emod_two_eq_zero_or_one t' with h0 | h1
        · exfalso
          obtain ⟨q0, hq0⟩ : ∃ q0 : ℤ, t' = 2 * q0 := ⟨t' / 2, by omega⟩
          rw [hq0] at hbez
          have h2 : 2 * ((a - b) + ((n : ℤ) * (a - b) - b) * q0) = 1 := by linarith
          omega
        · exact h1
      obtain ⟨q, hq⟩ : ∃ q : ℕ, t' = 2 * (q : ℤ) + 1 :=
        ⟨((t' - 1) / 2).toNat, by omega⟩
      have hconj : IsConj u (wR2Pos n q) := by
        apply primitive_conj_of_expSum u (wR2Pos n q) hu (isPrimitive_wR2Pos n q)
        · rw [hu0, hq, (expSum_wR2Pos n q).1]; ring
        · rw [hu1, hq, (expSum_wR2Pos n q).2]; ring
      exact zn_good_of_conj_goodPosWord_local hn (goodPosWord_wR2Pos hn q) hconj
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · right
    refine pos_t_case w⁻¹ (-r) (-t) (isPrimitive_inv hw) ?_ ?_ (by rwa [abs_neg]) (by omega)
    · rw [expSum_inv, he0]; ring
    · rw [expSum_inv, he1]; ring
  · -- `t = 0`: Bézout forces `r = 1 ∨ r = -1`
    obtain ⟨a, b, hab⟩ := bezout_expSum_of_isPrimitive hw
    have hr_unit : r = 1 ∨ r = -1 := by
      apply int_mul_eq_one_right (c := a - b)
      rw [he0, he1] at hab
      linarith
    have hprim_b1 : IsPrimitive (gx * gy⁻¹) := by
      have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
      have h1 := isPrimitive_aut_local autXYInv hgx
      have heq : autXYInv gx = gx * gy⁻¹ := by simp [autXYInv, autXYInvHom, gx, gy]
      rwa [heq] at h1
    rcases hr_unit with rfl | rfl
    · left
      apply zn_good_of_conj_gx_mul_gy_inv hn
      apply primitive_conj_of_expSum w (gx * gy⁻¹) hw hprim_b1
      · rw [he0]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
      · rw [he1]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
    · right
      apply zn_good_of_conj_gx_mul_gy_inv hn
      apply primitive_conj_of_expSum w⁻¹ (gx * gy⁻¹) (isPrimitive_inv hw) hprim_b1
      · rw [expSum_inv, he0]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
      · rw [expSum_inv, he1]; simp [gx, gy, expSum_mul, expSum_inv, expSum_of]
  · left
    exact pos_t_case w r t hw he0 he1 hr (by omega)

/-- Splits off the leftmost `R^±1` conjugate factor of any `E : ColoredExpr` in `ℤ_n * ℤ_{n+1}`,
ignoring arbitrary interleaved `T_n^±1` conjugates (`rhoZn (TnWord n) = 1`). -/
theorem rhoZn_evalColored_split_first_R {n : ℕ} (hn : 2 ≤ n) :
    ∀ E : ColoredExpr, 1 ≤ rCount E →
      ∃ (bR : Bool) (c : Word 2) (E_rest : ColoredExpr),
        rCount E_rest = rCount E - 1 ∧
        rhoZn n hn (evalColored n E) =
          rhoZn n hn (rConj bR c) * rhoZn n hn (evalColored n E_rest)
  | [], hr => absurd hr (by simp [rCount])
  | f :: fs, hr => by
      rcases hT : f.isT
      · refine ⟨f.pos, f.conj, fs, ?_, ?_⟩
        · simp [rCount, hT]
        · rw [evalColored, map_mul]
          have hf_eq : evalFactor n f = rConj f.pos f.conj := by
            rcases f with ⟨isT, pos, c⟩
            dsimp only at hT; subst hT
            cases pos <;> simp [evalFactor, baseRelator, rConj, zpowBool]
          rw [hf_eq]
      · have hr_fs : 1 ≤ rCount fs := by simpa [rCount, hT] using hr
        obtain ⟨bR, c, E_rest, hrc, heval_fs⟩ := rhoZn_evalColored_split_first_R hn fs hr_fs
        have hf_one : rhoZn n hn (evalFactor n f) = 1 := by
          unfold evalFactor baseRelator
          rw [if_pos hT]
          cases f.pos <;> simp [map_mul, map_inv, rhoZn_TnWord hn]
        refine ⟨bR, c, E_rest, ?_, ?_⟩
        · simpa [rCount, hT] using hrc
        · rw [evalColored, map_mul, hf_one, one_mul, heval_fs]

/-- In `ℤ_n * ℤ_{n+1}` (`n ≥ 3`), every `E : ColoredExpr` with `rCount E ≤ 2` (and arbitrary
`tCount E`) reduces under `cycRedZn n` either to `[]` or to a list with `hasBadSyl n = true`. -/
theorem zn_bad_of_rCount_le_two {n : ℕ} (hn : 3 ≤ n) (E : ColoredExpr) (hr : rCount E ≤ 2) :
    let g_E := rhoZn n (by omega) (evalColored n E)
    cycRedZn n (evalWordZn g_E) = [] ∨
    hasBadSyl n (cycRedZn n (evalWordZn g_E)) = true := by
  have hn2 : 2 ≤ n := by omega
  have hcases : rCount E = 0 ∨ rCount E = 1 ∨ rCount E = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · left
    dsimp only
    rw [rhoZn_evalColored_rCount_zero hn2 E h0]
    rfl
  · obtain ⟨bR, c, E_rest, hrc, hsplit⟩ :=
      rhoZn_evalColored_split_first_R hn2 E (by omega)
    have hrest0 : rhoZn n hn2 (evalColored n E_rest) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E_rest (by omega)
    have hrho_eq : rhoZn n hn2 (evalColored n E) =
        rhoZn n hn2 c * rhoZn n hn2 (zpowBool relAK bR) * (rhoZn n hn2 c)⁻¹ := by
      rw [hsplit, hrest0, mul_one]; simp [rConj, map_mul, map_inv]
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c)
      (rhoZn_mem_HZn hn2 (zpowBool relAK bR))
    have hbad1 := (one_R_zn_obstruction hn bR).2
    dsimp only at hbad1 ⊢
    right
    rw [hrho_eq, hasBadSyl_of_isRotEqv n hrot]
    exact hbad1
  · obtain ⟨bR₁, c₁, E₁, hrc₁, hsplit₁⟩ :=
      rhoZn_evalColored_split_first_R hn2 E (by omega)
    obtain ⟨bR₂, c₂, E₂, hrc₂, hsplit₂⟩ :=
      rhoZn_evalColored_split_first_R hn2 E₁ (by omega)
    have hrest0 : rhoZn n hn2 (evalColored n E₂) = 1 :=
      rhoZn_evalColored_rCount_zero hn2 E₂ (by omega)
    let g_mid := rhoZn n hn2 (c₁⁻¹ * c₂)
    let W_core := rhoZn n hn2 (zpowBool relAK bR₁) * g_mid *
      rhoZn n hn2 (zpowBool relAK bR₂) * g_mid⁻¹
    have hrho_eq : rhoZn n hn2 (evalColored n E) =
        rhoZn n hn2 c₁ * W_core * (rhoZn n hn2 c₁)⁻¹ := by
      rw [hsplit₁, hsplit₂, hrest0, mul_one]
      dsimp [W_core, g_mid]
      simp only [rConj, map_mul, map_inv]
      group
    have hW_mem : W_core ∈ HZn n :=
      (HZn n).mul_mem
        ((HZn n).mul_mem ((HZn n).mul_mem (rhoZn_mem_HZn hn2 _) (rhoZn_mem_HZn hn2 _))
          (rhoZn_mem_HZn hn2 _))
        ((HZn n).inv_mem (rhoZn_mem_HZn hn2 _))
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c₁) hW_mem
    have htwo := two_R_zn_obstruction hn bR₁ bR₂ (rhoZn_mem_HZn hn2 (c₁⁻¹ * c₂))
    dsimp only at htwo ⊢
    rw [hrho_eq]
    rcases htwo with hnil | hbad
    · left
      have hlen := isRotEqv_length hrot
      change (cycRedZn n (evalWordZn _)).length = (cycRedZn n (evalWordZn W_core)).length at hlen
      rw [hnil, List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
    · right
      rw [hasBadSyl_of_isRotEqv n hrot]
      exact hbad

/-- **Unconditional All-`tCount` Normal-Closure Obstruction for `rCount ≤ 2` (`∀ n ≥ 3`):**
For every `n ≥ 3` and **every** colored expression `E : ColoredExpr` (with arbitrary unbounded
`tCount E`, arbitrary factor ordering, and **no** Andrews–Curtis route assumptions), if
`rCount E ≤ 2`, then `evalColored n E` is **never** primitive in the free group `Word 2`. -/
theorem rCount_le_two_never_primitive_all_n {n : ℕ} (hn : 3 ≤ n)
    (E : ColoredExpr) (hr : rCount E ≤ 2) :
    ¬ IsPrimitive (evalColored n E) := by
  intro hprim
  have hexp := expSum_evalColored n E
  have hr_abs : |rSignedSum E| ≤ 2 := by
    have hle := abs_rSignedSum_le_rCount E
    omega
  have hgood := zn_good_of_primitive_abs_r_le_two hn hprim
    (r := rSignedSum E) (t := tSignedSum E)
    hexp.1 (by linarith [hexp.2]) hr_abs
  rcases hgood with ⟨hne, hnobad⟩ | ⟨hne_inv, hnobad_inv⟩
  · rcases zn_bad_of_rCount_le_two hn E hr with hnil | hbad
    · exact hne hnil
    · rw [hnobad] at hbad; exact Bool.noConfusion hbad
  · rw [← evalColored_inv n E] at hne_inv hnobad_inv
    have hr_inv : rCount (invColored E) ≤ 2 := by rwa [rCount_inv]
    rcases zn_bad_of_rCount_le_two hn (invColored E) hr_inv with hnil | hbad
    · exact hne_inv hnil
    · rw [hnobad_inv] at hbad; exact Bool.noConfusion hbad

/-- Sharpness of both hypotheses `rCount E ≤ 2` and `3 ≤ n` in `rCount_le_two_never_primitive_all_n`:
1. At `n = 3` and `rCount = 3`, `certY 3` evaluates to `gy` (primitive).
2. At `n = 2` and `rCount = 2`, `certY 2` evaluates to `gy` (primitive). -/
theorem rCount_le_two_sharpness_witnesses :
    (∃ E : ColoredExpr, rCount E = 3 ∧ tCount E = 3 ∧
      evalColored 3 E = gy ∧ IsPrimitive (evalColored 3 E)) ∧
    (∃ E : ColoredExpr, rCount E = 2 ∧ tCount E = 3 ∧
      evalColored 2 E = gy ∧ IsPrimitive (evalColored 2 E)) := by
  have hgy : IsPrimitive gy := ⟨autSwapXY, by simp [autSwapXY_gx]⟩
  obtain ⟨he3, ht3, hr3⟩ := three_T_certY_exact_all_n (n := 3) (by decide)
  obtain ⟨he2, ht2, hr2⟩ := three_T_certY_exact_all_n (n := 2) (by decide)
  exact ⟨⟨certY 3, hr3, ht3, he3, he3.symm ▸ hgy⟩,
         ⟨certY 2, hr2, ht2, he2, he2.symm ▸ hgy⟩⟩

-- ============================================================================
-- Section 2: `SplitRS` Commutator Calculus, `≥ 7`-Factor Theorem & `m = 4` Classification
-- ============================================================================

/-- Product of a list of `relAK^±1` conjugates. -/
def prodR : List (Bool × Word 2) → Word 2
  | [] => 1
  | (bR, a) :: tl => rConj bR a * prodR tl

/-- Product of a list of `S₀^±1` conjugates. -/
def prodS (S₀ : Word 2) : List (Bool × Word 2) → Word 2
  | [] => 1
  | (bS, d) :: tl => sConj S₀ bS d * prodS S₀ tl

/-- Parameterized normal-closure template: `kR` conjugates of `relAK^±1` followed by `kS`
conjugates of `S₀^±1`. Unifies `OneR`, `OneS`, `OneR_OneS`, `OneR_TwoS`, `Type13`, `Type23`,
`Type14`, `Type25`, `Type34`, and `Type35`. -/
def SplitRS (S₀ : Word 2) (kR kS : ℕ) (w : Word 2) : Prop :=
  ∃ (rL : List (Bool × Word 2)) (sL : List (Bool × Word 2)),
    rL.length = kR ∧ sL.length = kS ∧ w = prodR rL * prodS S₀ sL

/-- Named `m = 4` (`k₀ = 0`) factor-count specializations of `SplitRS`. -/
abbrev Type14 (S₀ w : Word 2) : Prop := SplitRS S₀ 1 4 w
abbrev Type25 (S₀ w : Word 2) : Prop := SplitRS S₀ 2 5 w
abbrev Type34 (S₀ w : Word 2) : Prop := SplitRS S₀ 3 4 w
abbrev Type35 (S₀ w : Word 2) : Prop := SplitRS S₀ 3 5 w

private theorem prodR_append (A B : List (Bool × Word 2)) :
    prodR (A ++ B) = prodR A * prodR B := by
  induction A with
  | nil => simp [prodR]
  | cons p tl ih => simp [prodR, ih, mul_assoc]

private theorem prodS_append (S₀ : Word 2) (A B : List (Bool × Word 2)) :
    prodS S₀ (A ++ B) = prodS S₀ A * prodS S₀ B := by
  induction A with
  | nil => simp [prodS]
  | cons p tl ih => simp [prodS, ih, mul_assoc]

private theorem prodR_inv (L : List (Bool × Word 2)) :
    (prodR L)⁻¹ = prodR (L.reverse.map (fun p => (!p.1, p.2))) := by
  induction L with
  | nil => simp [prodR]
  | cons p tl ih =>
      rcases p with ⟨bR, a⟩
      simp only [prodR, mul_inv_rev, ih, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, prodR_append, mul_one, rConj_inv]

private theorem prodS_inv (S₀ : Word 2) (L : List (Bool × Word 2)) :
    (prodS S₀ L)⁻¹ = prodS S₀ (L.reverse.map (fun p => (!p.1, p.2))) := by
  induction L with
  | nil => simp [prodS]
  | cons p tl ih =>
      rcases p with ⟨bS, d⟩
      simp only [prodS, mul_inv_rev, ih, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, prodS_append, mul_one, sConj_inv]

private theorem conj_prodR (g : Word 2) (L : List (Bool × Word 2)) :
    g * prodR L * g⁻¹ = prodR (L.map (fun p => (p.1, g * p.2))) := by
  induction L with
  | nil => simp [prodR]
  | cons p tl ih =>
      rcases p with ⟨bR, a⟩
      calc g * (rConj bR a * prodR tl) * g⁻¹
          = (g * rConj bR a * g⁻¹) * (g * prodR tl * g⁻¹) := by group
        _ = rConj bR (g * a) * prodR (tl.map (fun q => (q.1, g * q.2))) := by
              rw [conj_rConj, ih]
        _ = _ := rfl

private theorem conj_prodS (g S₀ : Word 2) (L : List (Bool × Word 2)) :
    g * prodS S₀ L * g⁻¹ = prodS S₀ (L.map (fun p => (p.1, g * p.2))) := by
  induction L with
  | nil => simp [prodS]
  | cons p tl ih =>
      rcases p with ⟨bS, d⟩
      calc g * (sConj S₀ bS d * prodS S₀ tl) * g⁻¹
          = (g * sConj S₀ bS d * g⁻¹) * (g * prodS S₀ tl * g⁻¹) := by group
        _ = sConj S₀ bS (g * d) * prodS S₀ (tl.map (fun q => (q.1, g * q.2))) := by
              rw [conj_sConj, ih]
        _ = _ := rfl

private theorem prodS_mul_rConj (S₀ : Word 2) (sL : List (Bool × Word 2)) (bR : Bool) (a : Word 2) :
    ∃ a' : Word 2, prodS S₀ sL * rConj bR a = rConj bR a' * prodS S₀ sL := by
  induction sL generalizing a with
  | nil => exact ⟨a, by simp [prodS]⟩
  | cons p tl ih =>
      rcases p with ⟨bS, d⟩
      obtain ⟨a₁, ha₁⟩ := ih a
      refine ⟨sConj S₀ bS d * a₁, ?_⟩
      calc (sConj S₀ bS d * prodS S₀ tl) * rConj bR a
          = sConj S₀ bS d * (prodS S₀ tl * rConj bR a) := by group
        _ = sConj S₀ bS d * (rConj bR a₁ * prodS S₀ tl) := by rw [ha₁]
        _ = (sConj S₀ bS d * rConj bR a₁) * prodS S₀ tl := by group
        _ = rConj bR (sConj S₀ bS d * a₁) * (sConj S₀ bS d * prodS S₀ tl) := by
              rw [sConj_mul_rConj]; group

private theorem prodS_mul_prodR (S₀ : Word 2) (sL rL : List (Bool × Word 2)) :
    ∃ rL' : List (Bool × Word 2),
      rL'.length = rL.length ∧ prodS S₀ sL * prodR rL = prodR rL' * prodS S₀ sL := by
  induction rL with
  | nil => exact ⟨[], rfl, by simp [prodR]⟩
  | cons p tl ih =>
      rcases p with ⟨bR, a⟩
      obtain ⟨a', ha'⟩ := prodS_mul_rConj S₀ sL bR a
      obtain ⟨tl', hlen, htl'⟩ := ih
      refine ⟨(bR, a') :: tl', by simp [hlen], ?_⟩
      calc prodS S₀ sL * (rConj bR a * prodR tl)
          = (prodS S₀ sL * rConj bR a) * prodR tl := by group
        _ = rConj bR a' * (prodS S₀ sL * prodR tl) := by rw [ha']; group
        _ = rConj bR a' * prodR tl' * prodS S₀ sL := by rw [htl']; group
        _ = prodR ((bR, a') :: tl') * prodS S₀ sL := by simp [prodR, mul_assoc]

theorem SplitRS.mul {S₀ u v : Word 2} {kR₁ kS₁ kR₂ kS₂ : ℕ}
    (hu : SplitRS S₀ kR₁ kS₁ u) (hv : SplitRS S₀ kR₂ kS₂ v) :
    SplitRS S₀ (kR₁ + kR₂) (kS₁ + kS₂) (u * v) := by
  obtain ⟨rL₁, sL₁, hr₁, hs₁, rfl⟩ := hu
  obtain ⟨rL₂, sL₂, hr₂, hs₂, rfl⟩ := hv
  obtain ⟨rL₂', hr₂', hpush⟩ := prodS_mul_prodR S₀ sL₁ rL₂
  refine ⟨rL₁ ++ rL₂', sL₁ ++ sL₂, by simp [hr₁, hr₂, hr₂'], by simp [hs₁, hs₂], ?_⟩
  rw [prodR_append, prodS_append]
  calc (prodR rL₁ * prodS S₀ sL₁) * (prodR rL₂ * prodS S₀ sL₂)
      = prodR rL₁ * (prodS S₀ sL₁ * prodR rL₂) * prodS S₀ sL₂ := by group
    _ = (prodR rL₁ * prodR rL₂') * (prodS S₀ sL₁ * prodS S₀ sL₂) := by rw [hpush]; group

theorem SplitRS.inv {S₀ u : Word 2} {kR kS : ℕ} (hu : SplitRS S₀ kR kS u) :
    SplitRS S₀ kR kS u⁻¹ := by
  obtain ⟨rL, sL, hr, hs, rfl⟩ := hu
  let rInv := rL.reverse.map (fun p => (!p.1, p.2))
  let sInv := sL.reverse.map (fun p => (!p.1, p.2))
  obtain ⟨rL', hr', hpush⟩ := prodS_mul_prodR S₀ sInv rInv
  refine ⟨rL', sInv, by simp [rInv, hr', hr], by simp [sInv, hs], ?_⟩
  rw [mul_inv_rev, prodS_inv, prodR_inv]
  exact hpush

theorem SplitRS.conj (g : Word 2) {S₀ u : Word 2} {kR kS : ℕ} (hu : SplitRS S₀ kR kS u) :
    SplitRS S₀ kR kS (g * u * g⁻¹) := by
  obtain ⟨rL, sL, hr, hs, rfl⟩ := hu
  refine ⟨rL.map (fun p => (p.1, g * p.2)), sL.map (fun p => (p.1, g * p.2)),
    by simp [hr], by simp [hs], ?_⟩
  calc g * (prodR rL * prodS S₀ sL) * g⁻¹
      = (g * prodR rL * g⁻¹) * (g * prodS S₀ sL * g⁻¹) := by group
    _ = _ := by rw [conj_prodR, conj_prodS]

theorem SplitRS.zpow {S₀ u : Word 2} {kR kS : ℕ} (hu : SplitRS S₀ kR kS u) (pos : Bool) :
    SplitRS S₀ kR kS (zpowBool u pos) := by
  cases pos
  · exact hu.inv
  · exact hu

theorem splitRS_13_iff_type13 (S₀ w : Word 2) : SplitRS S₀ 1 3 w ↔ Type13 S₀ w := by
  constructor
  · rintro ⟨rL, sL, hr, hs, rfl⟩
    rcases rL with _ | ⟨⟨bR, a⟩, _ | _⟩ <;> try simp at hr
    rcases sL with _ | ⟨⟨b₁, d₁⟩, _ | ⟨⟨b₂, d₂⟩, _ | ⟨⟨b₃, d₃⟩, _ | _⟩⟩⟩ <;> try simp at hs
    exact ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, by simp [prodR, prodS, mul_assoc]⟩
  · rintro ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩
    exact ⟨[(bR, a)], [(b₁, d₁), (b₂, d₂), (b₃, d₃)], rfl, rfl,
      by simp [prodR, prodS, mul_assoc]⟩

theorem splitRS_23_iff_type23 (S₀ w : Word 2) : SplitRS S₀ 2 3 w ↔ Type23 S₀ w := by
  constructor
  · rintro ⟨rL, sL, hr, hs, rfl⟩
    rcases rL with _ | ⟨⟨bR₁, a₁⟩, _ | ⟨⟨bR₂, a₂⟩, _ | _⟩⟩ <;> try simp at hr
    rcases sL with _ | ⟨⟨b₁, d₁⟩, _ | ⟨⟨b₂, d₂⟩, _ | ⟨⟨b₃, d₃⟩, _ | _⟩⟩⟩ <;> try simp at hs
    exact ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, by simp [prodR, prodS, mul_assoc]⟩
  · rintro ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩
    exact ⟨[(bR₁, a₁), (bR₂, a₂)], [(b₁, d₁), (b₂, d₂), (b₃, d₃)], rfl, rfl,
      by simp [prodR, prodS, mul_assoc]⟩

/-- Substituting `S₀ ∈ SplitRS (TnWord n) 0 1` (`S₀ = sConj (TnWord n) b₀ c₀`) rewrites any
`SplitRS S₀ kR kS w` directly as `SplitRS (TnWord n) kR kS w`. -/
theorem SplitRS.subst_pure_Tn {n kR kS : ℕ} {S₀ w : Word 2}
    (hS0 : SplitRS (TnWord n) 0 1 S₀) (hw : SplitRS S₀ kR kS w) :
    SplitRS (TnWord n) kR kS w := by
  obtain ⟨r0, s0, hr0, hs0, hS0_eq⟩ := hS0
  rcases r0 with _ | _ <;> try simp at hr0
  rcases s0 with _ | ⟨⟨b₀, c₀⟩, _ | _⟩ <;> try simp at hs0
  simp only [prodR, prodS, one_mul, mul_one] at hS0_eq
  obtain ⟨rL, sL, hr, hs, rfl⟩ := hw
  have hs_rew : ∀ L : List (Bool × Word 2),
      ∃ L' : List (Bool × Word 2), L'.length = L.length ∧ prodS S₀ L = prodS (TnWord n) L' := by
    intro L
    induction L with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons p tl ih =>
        rcases p with ⟨bS, d⟩
        obtain ⟨tl', hlen, htl⟩ := ih
        let b' : Bool := if bS then b₀ else !b₀
        refine ⟨(b', d * c₀) :: tl', by simp [hlen], ?_⟩
        have h1 : sConj S₀ bS d = sConj (TnWord n) b' (d * c₀) := by
          rw [hS0_eq]
          cases bS <;> cases b₀ <;> simp [b', sConj, zpowBool] <;> group
        simp only [prodS, h1, htl]
  obtain ⟨sL', hs', hs_eq⟩ := hs_rew sL
  exact ⟨rL, sL', hr, by omega, by rw [hs_eq]⟩

private theorem prodR_exists_colored (n : ℕ) :
    ∀ rL : List (Bool × Word 2),
      ∃ E : ColoredExpr,
        evalColored n E = prodR rL ∧ tCount E = 0 ∧ rCount E = rL.length
  | [] => ⟨[], by simp [evalColored, prodR], rfl, rfl⟩
  | (bR, a) :: tl => by
      obtain ⟨E_tl, hev, ht, hr⟩ := prodR_exists_colored n tl
      refine ⟨⟨false, bR, a⟩ :: E_tl, ?_, ?_, ?_⟩
      · rw [evalColored, hev]
        cases bR <;> simp [prodR, evalFactor, baseRelator, rConj, zpowBool]
      · simpa [tCount, List.filter] using ht
      · simp only [rCount, List.filter, Bool.not_false, List.length_cons] at hr ⊢
        omega

private theorem prodS_exists_colored (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1) :
    ∀ sL : List (Bool × Word 2),
      ∃ E : ColoredExpr,
        evalColored n E = prodS S₀ sL ∧ tCount E = sL.length ∧ rCount E = sL.length * rCount E_S0
  | [] => ⟨[], by simp [evalColored, prodS], rfl, by simp [rCount]⟩
  | (bS, d) :: tl => by
      obtain ⟨E_tl, hev, ht, hr⟩ := prodS_exists_colored n hS0 ht1 tl
      let E_hd := conjColored d (exprSigned bS E_S0)
      have hhd_ev : evalColored n E_hd = sConj S₀ bS d := by
        simp [E_hd, evalColored_conj, evalColored_exprSigned, hS0, sConj]
      have hhd_t : tCount E_hd = 1 := by
        simp [E_hd, tCount_conj, tCount_exprSigned, ht1]
      have hhd_r : rCount E_hd = rCount E_S0 := by
        cases bS <;> simp [E_hd, exprSigned, rCount_conj, rCount_inv]
      refine ⟨E_hd ++ E_tl, ?_, ?_, ?_⟩
      · rw [evalColored_append, hhd_ev, hev]; rfl
      · rw [tCount_append, hhd_t, ht]; simp [Nat.add_comm]
      · rw [rCount_append, hhd_r, hr, List.length_cons]; ring

/-- Every `SplitRS S₀ kR kS w` over a `tCount E_S0 = 1` word `S₀` lifts to an explicit
`E_c : ColoredExpr` with `tCount E_c = kS` and `rCount E_c = kR + kS * rCount E_S0`. -/
theorem SplitRS.exists_colored (n : ℕ) {S₀ w : Word 2} {E_S0 : ColoredExpr} {kR kS : ℕ}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    (hw : SplitRS S₀ kR kS w) :
    ∃ E_c : ColoredExpr,
      evalColored n E_c = w ∧
      tCount E_c = kS ∧
      rCount E_c = kR + kS * rCount E_S0 := by
  obtain ⟨rL, sL, hr, hs, rfl⟩ := hw
  obtain ⟨E_r, hev_r, ht_r, hr_r⟩ := prodR_exists_colored n rL
  obtain ⟨E_s, hev_s, ht_s, hr_s⟩ := prodS_exists_colored n hS0 ht1 sL
  refine ⟨E_r ++ E_s, ?_, ?_, ?_⟩
  · rw [evalColored_append, hev_r, hev_s]
  · rw [tCount_append, ht_r, ht_s, hs, zero_add]
  · rw [rCount_append, hr_r, hr_s, hr, hs]

/-- **Universal `k₀ = 0, kR ≤ 2` Impossibility (`∀ n ≥ 3`, Arbitrary `kS : ℕ`):**
When `rCount E_S0 = 0` (`S₀ ~ T_n^±1`), **no** `SplitRS S₀ kR kS w` word with `kR ≤ 2` and
arbitrary `kS` is primitive in `Word 2` (simultaneously ruling out `Type13`, `Type23`, `Type14`,
`Type24`, `Type25`, and every higher-`kS` `≤ 2`-`R` template). -/
theorem splitRS_k0_zero_kR_le_two_impossible_all_n {n kR kS : ℕ} (hn : 3 ≤ n)
    {S₀ w : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hk0 : rCount E_S0 = 0)
    (hkr : kR ≤ 2) (hw : SplitRS S₀ kR kS w) :
    ¬ IsPrimitive w := by
  obtain ⟨E_c, hev, _, hrc⟩ := hw.exists_colored n hS0 ht1
  rw [← hev]
  apply rCount_le_two_never_primitive_all_n hn E_c
  rw [hrc, hk0]; omega

theorem type14_k0_zero_impossible_all_n {n : ℕ} (hn : 3 ≤ n)
    {S₀ w : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hk0 : rCount E_S0 = 0)
    (hw : Type14 S₀ w) : ¬ IsPrimitive w :=
  splitRS_k0_zero_kR_le_two_impossible_all_n hn hS0 ht1 hk0 (by decide) hw

theorem type25_k0_zero_impossible_all_n {n : ℕ} (hn : 3 ≤ n)
    {S₀ w : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hk0 : rCount E_S0 = 0)
    (hw : Type25 S₀ w) : ¬ IsPrimitive w :=
  splitRS_k0_zero_kR_le_two_impossible_all_n hn hS0 ht1 hk0 (by decide) hw

private theorem rCount_add_tCount_eq_length :
    ∀ E : ColoredExpr, rCount E + tCount E = E.length
  | [] => rfl
  | f :: fs => by
      have ih := rCount_add_tCount_eq_length fs
      rcases h : f.isT <;>
        simp only [rCount, tCount, List.filter, h, Bool.not_false, Bool.not_true,
          List.length_cons] at ih ⊢ <;>
        omega

private theorem rCount_exprSigned (pos : Bool) (E : ColoredExpr) :
    rCount (exprSigned pos E) = rCount E := by
  cases pos <;> simp [exprSigned, rCount_inv]

private theorem upd_self_local {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v i = v :=
  Function.update_self i v f

private theorem upd_other_local {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v (otherSlot i) = f (otherSlot i) :=
  Function.update_of_ne (otherSlot_ne i) v f

private theorem upd_other_hit_local {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f (otherSlot i) v i = f i :=
  Function.update_of_ne (otherSlot_ne i).symm v f

/-- Exact five-phase invariant tracking:
1. Exact Phase-`0` `R`-count `k₀ = rCount E_S0` (`k₀ + 3 ≤ muls` in Phase 3, `k₀ + 4 ≤ muls` in Phase 4),
2. Literal `rCount (E i)` formulas (`1 + 3 * k₀` or `2 + 3 * k₀` in Phase 3),
3. Exact `muls = 4` branch classification (`W_{34}, W_{35}, W_{43}, W_{53}`). -/
inductive PrePrimInv5 (n : ℕ) (muls : ℕ) (r : Relators 2) (E : Fin 2 → ColoredExpr) : Prop
  | phase0 (i : Fin 2)
      (hR : SplitRS (TnWord n) 1 0 (r i))
      (hr_i : rCount (E i) = 1)
      (ht0 : tCount (E i) = 0)
      (ht1 : tCount (E (otherSlot i)) = 1)
      (hm0 : rCount (E (otherSlot i)) ≤ muls)
      (hS0_0 : rCount (E (otherSlot i)) = 0 → SplitRS (TnWord n) 0 1 (r (otherSlot i)))
      (hS0_1 : rCount (E (otherSlot i)) = 1 → SplitRS (TnWord n) 1 1 (r (otherSlot i))) :
      PrePrimInv5 n muls r E
  | phase1 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : rCount E_S0 + 1 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (hS0_0 : rCount E_S0 = 0 → SplitRS (TnWord n) 0 1 S₀)
      (hS0_1 : rCount E_S0 = 1 → SplitRS (TnWord n) 1 1 S₀)
      (h_i : SplitRS S₀ 0 1 (r i))
      (ht_i : tCount (E i) = 1)
      (hr_i : rCount (E i) = rCount E_S0)
      (h_o : SplitRS S₀ 1 1 (r (otherSlot i)))
      (ht_o : tCount (E (otherSlot i)) = 1)
      (hr_o : rCount (E (otherSlot i)) = 1 + rCount E_S0) :
      PrePrimInv5 n muls r E
  | phase2 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : rCount E_S0 + 2 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (hS0_0 : rCount E_S0 = 0 → SplitRS (TnWord n) 0 1 S₀)
      (hS0_1 : rCount E_S0 = 1 → SplitRS (TnWord n) 1 1 S₀)
      (h_i : SplitRS S₀ 1 2 (r i))
      (ht_i : tCount (E i) = 2)
      (hr_i : rCount (E i) = 1 + 2 * rCount E_S0)
      (h_o : (SplitRS S₀ 0 1 (r (otherSlot i)) ∧ rCount (E (otherSlot i)) = rCount E_S0) ∨
             (SplitRS S₀ 1 1 (r (otherSlot i)) ∧ rCount (E (otherSlot i)) = 1 + rCount E_S0))
      (ht_o : tCount (E (otherSlot i)) = 1) :
      PrePrimInv5 n muls r E
  | phase3 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : rCount E_S0 + 3 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (hS0_0 : rCount E_S0 = 0 → SplitRS (TnWord n) 0 1 S₀)
      (hS0_1 : rCount E_S0 = 1 → SplitRS (TnWord n) 1 1 S₀)
      (h_pair :
        (SplitRS S₀ 1 3 (r i) ∧ rCount (E i) = 1 + 3 * rCount E_S0 ∧
          ((SplitRS S₀ 0 1 (r (otherSlot i)) ∧ tCount (E (otherSlot i)) = 1) ∨
           (SplitRS S₀ 1 2 (r (otherSlot i)) ∧ tCount (E (otherSlot i)) = 2))) ∨
        (SplitRS S₀ 2 3 (r i) ∧ rCount (E i) = 2 + 3 * rCount E_S0 ∧
          ((SplitRS S₀ 1 1 (r (otherSlot i)) ∧ tCount (E (otherSlot i)) = 1) ∨
           (SplitRS S₀ 1 2 (r (otherSlot i)) ∧ tCount (E (otherSlot i)) = 2))))
      (ht_i : tCount (E i) = 3)
      (hOther_not_prim : ¬ IsPrimitive (r (otherSlot i))) :
      PrePrimInv5 n muls r E
  | phase4 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : rCount E_S0 + 4 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (ht_i : 4 ≤ tCount (E i))
      (ht_o : 1 ≤ tCount (E (otherSlot i)))
      (hOther_guard : tCount (E (otherSlot i)) < 4 → ¬ IsPrimitive (r (otherSlot i)))
      (hm4 : muls = 4 →
        rCount E_S0 = 0 ∧
        SplitRS (TnWord n) 0 1 S₀ ∧
        ¬ IsPrimitive (r (otherSlot i)) ∧
        ((Type14 S₀ (r i) ∧ tCount (E i) = 4) ∨
         (Type25 S₀ (r i) ∧ tCount (E i) = 5) ∨
         (Type34 S₀ (r i) ∧ tCount (E i) = 4) ∨
         (Type35 S₀ (r i) ∧ tCount (E i) = 5))) :
      PrePrimInv5 n muls r E

theorem prePrimInv5_prim_consequences {n muls : ℕ} (hn : 3 ≤ n)
    {r : Relators 2} {E : Fin 2 → ColoredExpr}
    (heval : ∀ k, evalColored n (E k) = r k)
    (hinv : PrePrimInv5 n muls r E)
    {j : Fin 2} (hj : IsPrimitive (r j)) :
    3 ≤ rCount (E j) ∧
    3 ≤ tCount (E j) ∧
    7 ≤ rCount (E j) + tCount (E j) ∧
    4 ≤ muls ∧
    (tCount (E j) = 3 → 4 ≤ rCount (E j)) ∧
    (muls = 4 →
      ((tCount (E j) = 4 ∧ Type34 (TnWord n) (r j)) ∨
       (tCount (E j) = 5 ∧ Type35 (TnWord n) (r j)) ∨
       (tCount (E j) = 3 ∧
         ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
           evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧ rCount E_S0 = 1 ∧
           SplitRS (TnWord n) 1 1 S₀ ∧
           (Type13 S₀ (r j) ∨ Type23 S₀ (r j))))) := by
  have hn2 : 2 ≤ n := by omega
  have hr_ge3 : 3 ≤ rCount (E j) := by
    by_contra hlt
    exact rCount_le_two_never_primitive_all_n hn (E j) (by omega) (by rwa [heval j])
  cases hinv with
  | phase0 i _ hr_i _ ht1 _ _ _ =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · omega
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht1
  | phase1 i _ _ _ _ _ _ _ _ ht_i _ _ ht_o _ =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact theoremB1 hn2 _ (E j) hj (heval _) ht_i
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht_o
  | phase2 i S₀ E_S0 _ hS0_eval hS0_t1 _ _ h_i _ _ _ ht_o =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · obtain ⟨rL, sL, hr, hs, heq⟩ := h_i
        rcases rL with _ | ⟨⟨bR, a⟩, _ | _⟩ <;> try simp at hr
        rcases sL with _ | ⟨⟨b₁, d₁⟩, _ | ⟨⟨b₂, d₂⟩, _ | _⟩⟩ <;> try simp at hs
        have h12 : OneR_TwoS S₀ (r j) :=
          ⟨bR, b₁, b₂, a, d₁, d₂, by simpa [prodR, prodS, mul_assoc] using heq⟩
        exact oneR_twoS_not_primitive_all_n hn hS0_eval hS0_t1 h12 hj
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht_o
  | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 _ hS0_1 h_pair ht_i hOther_not_prim =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · have hk0_pos : 1 ≤ rCount E_S0 := by
          by_contra hk0_zero
          have hk0 : rCount E_S0 = 0 := by omega
          rcases h_pair with ⟨h13, _, _⟩ | ⟨h23, _, _⟩
          · exact splitRS_k0_zero_kR_le_two_impossible_all_n hn hS0_eval hS0_t1 hk0 (by decide) h13 hj
          · exact splitRS_k0_zero_kR_le_two_impossible_all_n hn hS0_eval hS0_t1 hk0 (by decide) h23 hj
        have hr_ge4 : 4 ≤ rCount (E j) := by
          rcases h_pair with ⟨_, hr_eq, _⟩ | ⟨_, hr_eq, _⟩ <;> omega
        refine ⟨hr_ge3, by omega, by omega, by omega, fun _ => hr_ge4, ?_⟩
        intro hm4_eq
        have hk0_one : rCount E_S0 = 1 := by omega
        right; right
        refine ⟨ht_i, S₀, E_S0, hS0_eval, hS0_t1, hk0_one, hS0_1 hk0_one, ?_⟩
        rcases h_pair with ⟨h13, _, _⟩ | ⟨h23, _, _⟩
        · exact Or.inl ((splitRS_13_iff_type13 S₀ (r j)).mp h13)
        · exact Or.inr ((splitRS_23_iff_type23 S₀ (r j)).mp h23)
      · exfalso
        rw [eq_otherSlot_of_ne hne.symm] at hj
        exact hOther_not_prim hj
  | phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ht_i _ hOther_guard hm4 =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · refine ⟨hr_ge3, by omega, by omega, by omega, fun h3 => by omega, ?_⟩
        intro hm4_eq
        obtain ⟨hk0_zero, hS0_pure, _, hcases⟩ := hm4 hm4_eq
        rcases hcases with ⟨h14, _⟩ | ⟨h25, _⟩ | ⟨h34, ht4⟩ | ⟨h35, ht5⟩
        · exact absurd hj (type14_k0_zero_impossible_all_n hn hS0_eval hS0_t1 hk0_zero h14)
        · exact absurd hj (type25_k0_zero_impossible_all_n hn hS0_eval hS0_t1 hk0_zero h25)
        · exact Or.inl ⟨ht4, SplitRS.subst_pure_Tn hS0_pure h34⟩
        · exact Or.inr (Or.inl ⟨ht5, SplitRS.subst_pure_Tn hS0_pure h35⟩)
      · have hge4 : 4 ≤ tCount (E j) := by
          rw [eq_otherSlot_of_ne hne.symm] at hj ⊢
          by_contra hlt
          exact hOther_guard (Nat.lt_of_not_le hlt) hj
        refine ⟨hr_ge3, by omega, by omega, by omega, fun h3 => by omega, ?_⟩
        intro hm4_eq
        obtain ⟨_, _, hnp_other, _⟩ := hm4 hm4_eq
        rw [eq_otherSlot_of_ne hne.symm] at hj
        exact absurd hj hnp_other

theorem prePrimInv5_step {n muls : ℕ}
    {r : Relators 2} {E : Fin 2 → ColoredExpr}
    (heval : ∀ k, evalColored n (E k) = r k)
    (hno_prim : ¬ HasPrimitiveRow r)
    (hinv : PrePrimInv5 n muls r E)
    (s : ColoredStep) :
    PrePrimInv5 n ((if s.isMul then 1 else 0) + muls)
      (applyWordStep s r) (applyExprStep s E) := by
  have hnot_prim : ∀ k : Fin 2, ¬ IsPrimitive (r k) := fun k hk => hno_prim ⟨k, hk⟩
  cases s with
  | inv j =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR hr_i ht0 ht1 hm0 hS0_0 hS0_1 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase0 j ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; exact hR.inv
            · rw [upd_self_local, rCount_inv]; exact hr_i
            · rw [upd_self_local, tCount_inv]; exact ht0
            · rw [upd_other_local]; exact ht1
            · rw [upd_other_local]; exact hm0
            · rw [upd_other_local, upd_other_local]; exact hS0_0
            · rw [upd_other_local, upd_other_local]; exact hS0_1
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact hR
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_other_hit_local]; exact ht0
            · rw [upd_self_local, tCount_inv]; exact ht1
            · rw [upd_self_local, rCount_inv]; exact hm0
            · rw [upd_self_local, upd_self_local, rCount_inv]; exact fun h0 => (hS0_0 h0).inv
            · rw [upd_self_local, upd_self_local, rCount_inv]; exact fun h1 => (hS0_1 h1).inv
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o hr_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase1 j S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; exact h_i.inv
            · rw [upd_self_local, tCount_inv]; exact ht_i
            · rw [upd_self_local, rCount_inv]; exact hr_i
            · rw [upd_other_local]; exact h_o
            · rw [upd_other_local]; exact ht_o
            · rw [upd_other_local]; exact hr_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact h_i
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_self_local]; exact h_o.inv
            · rw [upd_self_local, tCount_inv]; exact ht_o
            · rw [upd_self_local, rCount_inv]; exact hr_o
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase2 j S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; exact h_i.inv
            · rw [upd_self_local, tCount_inv]; exact ht_i
            · rw [upd_self_local, rCount_inv]; exact hr_i
            · rw [upd_other_local, upd_other_local]; exact h_o
            · rw [upd_other_local]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact h_i
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_self_local, upd_self_local, rCount_inv]
              exact h_o.elim (fun h => Or.inl ⟨h.1.inv, h.2⟩) (fun h => Or.inr ⟨h.1.inv, h.2⟩)
            · rw [upd_self_local, tCount_inv]; exact ht_o
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_pair ht_i hOther_not_prim =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase3 j S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_self_local, upd_self_local, rCount_inv, upd_other_local, upd_other_local]
              exact h_pair.elim
                (fun ⟨h1, hr1, ho⟩ => Or.inl ⟨h1.inv, hr1, ho⟩)
                (fun ⟨h2, hr2, ho⟩ => Or.inr ⟨h2.inv, hr2, ho⟩)
            · rw [upd_self_local, tCount_inv]; exact ht_i
            · rw [upd_other_local]; exact hOther_not_prim
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_other_hit_local, upd_other_hit_local, upd_self_local, upd_self_local, tCount_inv]
              exact h_pair.elim
                (fun ⟨h1, hr1, ho⟩ => Or.inl ⟨h1, hr1,
                  ho.elim (fun h => Or.inl ⟨h.1.inv, h.2⟩) (fun h => Or.inr ⟨h.1.inv, h.2⟩)⟩)
                (fun ⟨h2, hr2, ho⟩ => Or.inr ⟨h2, hr2,
                  ho.elim (fun h => Or.inl ⟨h.1.inv, h.2⟩) (fun h => Or.inr ⟨h.1.inv, h.2⟩)⟩)
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_self_local]
              intro hp; exact hOther_not_prim (by simpa using isPrimitive_inv hp)
      | phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ht_i ht_o hOther_guard hm4 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase4 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self_local, tCount_inv]; exact ht_i
            · rw [upd_other_local]; exact ht_o
            · rw [upd_other_local, upd_other_local]; exact hOther_guard
            · intro h4
              obtain ⟨hk0, hpure, hnp, hc⟩ := hm4 h4
              rw [upd_other_local, upd_self_local, upd_self_local, tCount_inv]
              refine ⟨hk0, hpure, hnp, ?_⟩
              rcases hc with ⟨h, ht⟩ | ⟨h, ht⟩ | ⟨h, ht⟩ | ⟨h, ht⟩
              · exact Or.inl ⟨h.inv, ht⟩
              · exact Or.inr (Or.inl ⟨h.inv, ht⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨h.inv, ht⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h.inv, ht⟩))
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_self_local, tCount_inv]; exact ht_o
            · rw [upd_self_local, upd_self_local, tCount_inv]
              intro hlt hp; exact hOther_guard hlt (by simpa using isPrimitive_inv hp)
            · intro h4
              obtain ⟨hk0, hpure, hnp, hc⟩ := hm4 h4
              rw [upd_self_local, upd_other_hit_local, upd_other_hit_local]
              refine ⟨hk0, hpure, fun hp => hnp (by simpa using isPrimitive_inv hp), hc⟩
  | conj j w =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR hr_i ht0 ht1 hm0 hS0_0 hS0_1 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase0 j ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; exact hR.conj w
            · rw [upd_self_local, rCount_conj]; exact hr_i
            · rw [upd_self_local, tCount_conj]; exact ht0
            · rw [upd_other_local]; exact ht1
            · rw [upd_other_local]; exact hm0
            · rw [upd_other_local, upd_other_local]; exact hS0_0
            · rw [upd_other_local, upd_other_local]; exact hS0_1
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact hR
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_other_hit_local]; exact ht0
            · rw [upd_self_local, tCount_conj]; exact ht1
            · rw [upd_self_local, rCount_conj]; exact hm0
            · rw [upd_self_local, upd_self_local, rCount_conj]; exact fun h0 => (hS0_0 h0).conj w
            · rw [upd_self_local, upd_self_local, rCount_conj]; exact fun h1 => (hS0_1 h1).conj w
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o hr_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase1 j S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; exact h_i.conj w
            · rw [upd_self_local, tCount_conj]; exact ht_i
            · rw [upd_self_local, rCount_conj]; exact hr_i
            · rw [upd_other_local]; exact h_o
            · rw [upd_other_local]; exact ht_o
            · rw [upd_other_local]; exact hr_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact h_i
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_self_local]; exact h_o.conj w
            · rw [upd_self_local, tCount_conj]; exact ht_o
            · rw [upd_self_local, rCount_conj]; exact hr_o
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase2 j S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; exact h_i.conj w
            · rw [upd_self_local, tCount_conj]; exact ht_i
            · rw [upd_self_local, rCount_conj]; exact hr_i
            · rw [upd_other_local, upd_other_local]; exact h_o
            · rw [upd_other_local]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact h_i
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_self_local, upd_self_local, rCount_conj]
              exact h_o.elim (fun h => Or.inl ⟨h.1.conj w, h.2⟩) (fun h => Or.inr ⟨h.1.conj w, h.2⟩)
            · rw [upd_self_local, tCount_conj]; exact ht_o
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_pair ht_i hOther_not_prim =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase3 j S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_self_local, upd_self_local, rCount_conj, upd_other_local, upd_other_local]
              exact h_pair.elim
                (fun ⟨h1, hr1, ho⟩ => Or.inl ⟨h1.conj w, hr1, ho⟩)
                (fun ⟨h2, hr2, ho⟩ => Or.inr ⟨h2.conj w, hr2, ho⟩)
            · rw [upd_self_local, tCount_conj]; exact ht_i
            · rw [upd_other_local]; exact hOther_not_prim
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_other_hit_local, upd_other_hit_local, upd_self_local, upd_self_local, tCount_conj]
              exact h_pair.elim
                (fun ⟨h1, hr1, ho⟩ => Or.inl ⟨h1, hr1,
                  ho.elim (fun h => Or.inl ⟨h.1.conj w, h.2⟩) (fun h => Or.inr ⟨h.1.conj w, h.2⟩)⟩)
                (fun ⟨h2, hr2, ho⟩ => Or.inr ⟨h2, hr2,
                  ho.elim (fun h => Or.inl ⟨h.1.conj w, h.2⟩) (fun h => Or.inr ⟨h.1.conj w, h.2⟩)⟩)
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_self_local]
              intro hp
              exact hOther_not_prim (by simpa [mul_assoc] using isPrimitive_conj (c := w⁻¹) hp)
      | phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ht_i ht_o hOther_guard hm4 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase4 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self_local, tCount_conj]; exact ht_i
            · rw [upd_other_local]; exact ht_o
            · rw [upd_other_local, upd_other_local]; exact hOther_guard
            · intro h4
              obtain ⟨hk0, hpure, hnp, hc⟩ := hm4 h4
              rw [upd_other_local, upd_self_local, upd_self_local, tCount_conj]
              refine ⟨hk0, hpure, hnp, ?_⟩
              rcases hc with ⟨h, ht⟩ | ⟨h, ht⟩ | ⟨h, ht⟩ | ⟨h, ht⟩
              · exact Or.inl ⟨h.conj w, ht⟩
              · exact Or.inr (Or.inl ⟨h.conj w, ht⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨h.conj w, ht⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨h.conj w, ht⟩))
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact ht_i
            · rw [upd_self_local, tCount_conj]; exact ht_o
            · rw [upd_self_local, upd_self_local, tCount_conj]
              intro hlt hp
              exact hOther_guard hlt (by simpa [mul_assoc] using isPrimitive_conj (c := w⁻¹) hp)
            · intro h4
              obtain ⟨hk0, hpure, hnp, hc⟩ := hm4 h4
              rw [upd_self_local, upd_other_hit_local, upd_other_hit_local]
              refine ⟨hk0, hpure,
                fun hp => hnp (by simpa [mul_assoc] using isPrimitive_conj (c := w⁻¹) hp), hc⟩
  | swap =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR hr_i ht0 ht1 hm0 hS0_0 hS0_1 =>
          refine .phase0 (otherSlot i) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simpa [otherSlot_invol]
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o hr_o =>
          refine .phase1 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1
            ?_ ?_ ?_ ?_ ?_ ?_ <;> simpa [otherSlot_invol]
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o =>
          refine .phase2 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1
            ?_ ?_ ?_ ?_ ?_ <;> simpa [otherSlot_invol]
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_pair ht_i hOther_not_prim =>
          refine .phase3 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
      | phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ht_i ht_o hOther_guard hm4 =>
          refine .phase4 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
  | mulRight dst pos =>
      simp only [ColoredStep.isMul, if_true, applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR hr_i ht0 ht1 hm0 hS0_0 hS0_1 =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · let S₀ := r (otherSlot dst)
            let E_S0 := E (otherSlot dst)
            have hS_self : SplitRS S₀ 0 1 S₀ :=
              ⟨[], [(true, 1)], rfl, rfl, by simp [prodR, prodS, sConj]⟩
            have hR_S0 : SplitRS S₀ 1 0 (r dst) := by
              obtain ⟨rL, sL, hr, hs, heq⟩ := hR
              rcases sL with _ | _ <;> try simp at hs
              exact ⟨rL, [], hr, rfl, by simpa [prodS] using heq⟩
            refine .phase1 (otherSlot dst) S₀ E_S0 (by dsimp [E_S0]; omega) (heval _) ht1 hS0_0 hS0_1
              ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_local]; exact hS_self
            · rw [upd_other_local]; exact ht1
            · rw [upd_other_local]
            · rw [otherSlot_invol, upd_self_local]
              exact hR_S0.mul (hS_self.zpow pos)
            · rw [otherSlot_invol, upd_self_local, tCount_append, tCount_exprSigned, ht0, ht1]
            · rw [otherSlot_invol, upd_self_local, rCount_append, rCount_exprSigned, hr_i]
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact hR
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_other_hit_local]; exact ht0
            · rw [upd_self_local, tCount_append, tCount_exprSigned, otherSlot_invol, ht1, ht0]
            · rw [upd_self_local, rCount_append, rCount_exprSigned, otherSlot_invol, hr_i]; omega
            · rw [upd_self_local, rCount_append, rCount_exprSigned, otherSlot_invol, hr_i]
              intro h0; omega
            · rw [upd_self_local, upd_self_local, rCount_append, rCount_exprSigned, otherSlot_invol, hr_i]
              intro h1
              have h0 : rCount (E (otherSlot i)) = 0 := by omega
              exact (hS0_0 h0).mul (hR.zpow pos)
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o hr_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase2 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; simpa using h_i.mul (h_o.zpow pos)
            · rw [upd_self_local, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_self_local, rCount_append, rCount_exprSigned, hr_i, hr_o]; omega
            · rw [upd_other_local, upd_other_local]; exact Or.inr ⟨h_o, hr_o⟩
            · rw [upd_other_local]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local, otherSlot_invol]; simpa using h_o.mul (h_i.zpow pos)
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [upd_self_local, otherSlot_invol, rCount_append, rCount_exprSigned, hr_o, hr_i]; omega
            · rw [otherSlot_invol, upd_other_hit_local, upd_other_hit_local]; exact Or.inl ⟨h_i, hr_i⟩
            · rw [otherSlot_invol, upd_other_hit_local]; exact ht_i
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase3 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_self_local, upd_self_local, rCount_append, rCount_exprSigned,
                  upd_other_local, upd_other_local]
              rcases h_o with ⟨ho1, hro1⟩ | ⟨ho2, hro2⟩
              · exact Or.inl ⟨by simpa using h_i.mul (ho1.zpow pos),
                  by rw [hr_i, hro1]; omega, Or.inl ⟨ho1, ht_o⟩⟩
              · exact Or.inr ⟨by simpa using h_i.mul (ho2.zpow pos),
                  by rw [hr_i, hro2]; omega, Or.inl ⟨ho2, ht_o⟩⟩
            · rw [upd_self_local, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_other_local]; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_self_local, upd_self_local, otherSlot_invol, rCount_append, rCount_exprSigned,
                  upd_other_hit_local, upd_other_hit_local]
              rcases h_o with ⟨ho1, hro1⟩ | ⟨ho2, hro2⟩
              · exact Or.inl ⟨by simpa using ho1.mul (h_i.zpow pos),
                  by rw [hro1, hr_i]; omega, Or.inr ⟨h_i, ht_i⟩⟩
              · exact Or.inr ⟨by simpa using ho2.mul (h_i.zpow pos),
                  by rw [hro2, hr_i]; omega, Or.inr ⟨h_i, ht_i⟩⟩
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, upd_other_hit_local]; exact hnot_prim i
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 _ h_pair ht_i _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self_local, tCount_append, tCount_exprSigned]
              rcases h_pair with ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ | ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ <;> omega
            · rw [upd_other_local]
              rcases h_pair with ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ | ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ <;> omega
            · rw [upd_other_local, upd_other_local]; intro _; exact hnot_prim (otherSlot dst)
            · intro h4
              have hk0 : rCount E_S0 = 0 := by omega
              rw [upd_other_local, upd_self_local, upd_self_local, tCount_append, tCount_exprSigned]
              refine ⟨hk0, hS0_0 hk0, hnot_prim (otherSlot dst), ?_⟩
              rcases h_pair with ⟨hi13, _, ⟨ho01, hto⟩ | ⟨ho12, hto⟩⟩ |
                                 ⟨hi23, _, ⟨ho11, hto⟩ | ⟨ho12, hto⟩⟩
              · exact Or.inl ⟨by simpa using hi13.mul (ho01.zpow pos), by omega⟩
              · exact Or.inr (Or.inl ⟨by simpa using hi13.mul (ho12.zpow pos), by omega⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨by simpa using hi23.mul (ho11.zpow pos), by omega⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨by simpa using hi23.mul (ho12.zpow pos), by omega⟩))
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned]
              rcases h_pair with ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ | ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ <;> omega
            · rw [otherSlot_invol, upd_other_hit_local]; omega
            · rw [otherSlot_invol, upd_other_hit_local, upd_other_hit_local]
              intro _; exact hnot_prim i
            · intro h4
              have hk0 : rCount E_S0 = 0 := by omega
              rw [otherSlot_invol, upd_other_hit_local, upd_self_local, upd_self_local,
                  tCount_append, tCount_exprSigned]
              refine ⟨hk0, hS0_0 hk0, hnot_prim i, ?_⟩
              rcases h_pair with ⟨hi13, _, ⟨ho01, hto⟩ | ⟨ho12, hto⟩⟩ |
                                 ⟨hi23, _, ⟨ho11, hto⟩ | ⟨ho12, hto⟩⟩
              · exact Or.inl ⟨by simpa using ho01.mul (hi13.zpow pos), by omega⟩
              · exact Or.inr (Or.inl ⟨by simpa using ho12.mul (hi13.zpow pos), by omega⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨by simpa using ho11.mul (hi23.zpow pos), by omega⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨by simpa using ho12.mul (hi23.zpow pos), by omega⟩))
      | phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ht_i ht_o _ _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ (fun h4 => by omega)
            · rw [upd_self_local, tCount_append, tCount_exprSigned]; omega
            · rw [upd_other_local]; exact ht_o
            · rw [upd_other_local, upd_other_local]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ (fun h4 => by omega)
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, upd_other_hit_local]; omega
            · rw [otherSlot_invol, upd_other_hit_local, upd_other_hit_local]
              intro _; exact hnot_prim i
  | mulLeft dst pos =>
      simp only [ColoredStep.isMul, if_true, applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR hr_i ht0 ht1 hm0 hS0_0 hS0_1 =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · let S₀ := r (otherSlot dst)
            let E_S0 := E (otherSlot dst)
            have hS_self : SplitRS S₀ 0 1 S₀ :=
              ⟨[], [(true, 1)], rfl, rfl, by simp [prodR, prodS, sConj]⟩
            have hR_S0 : SplitRS S₀ 1 0 (r dst) := by
              obtain ⟨rL, sL, hr, hs, heq⟩ := hR
              rcases sL with _ | _ <;> try simp at hs
              exact ⟨rL, [], hr, rfl, by simpa [prodS] using heq⟩
            refine .phase1 (otherSlot dst) S₀ E_S0 (by dsimp [E_S0]; omega) (heval _) ht1 hS0_0 hS0_1
              ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_local]; exact hS_self
            · rw [upd_other_local]; exact ht1
            · rw [upd_other_local]
            · rw [otherSlot_invol, upd_self_local]
              simpa using (hS_self.zpow pos).mul hR_S0
            · rw [otherSlot_invol, upd_self_local, tCount_append, tCount_exprSigned, ht0, ht1]
            · rw [otherSlot_invol, upd_self_local, rCount_append, rCount_exprSigned, hr_i]
              dsimp [E_S0]; omega
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ ?_ ?_ ?_ ?_
            · rw [upd_other_hit_local]; exact hR
            · rw [upd_other_hit_local]; exact hr_i
            · rw [upd_other_hit_local]; exact ht0
            · rw [upd_self_local, tCount_append, tCount_exprSigned, otherSlot_invol, ht1, ht0]
            · rw [upd_self_local, rCount_append, rCount_exprSigned, otherSlot_invol, hr_i]; omega
            · rw [upd_self_local, rCount_append, rCount_exprSigned, otherSlot_invol, hr_i]
              intro h0; omega
            · rw [upd_self_local, upd_self_local, rCount_append, rCount_exprSigned, otherSlot_invol, hr_i]
              intro h1
              have h0 : rCount (E (otherSlot i)) = 0 := by omega
              simpa using (hR.zpow pos).mul (hS0_0 h0)
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o hr_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase2 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local]; simpa using (h_o.zpow pos).mul h_i
            · rw [upd_self_local, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_self_local, rCount_append, rCount_exprSigned, hr_i, hr_o]; omega
            · rw [upd_other_local, upd_other_local]; exact Or.inr ⟨h_o, hr_o⟩
            · rw [upd_other_local]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_ ?_ ?_
            · rw [upd_self_local, otherSlot_invol]; simpa using (h_i.zpow pos).mul h_o
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [upd_self_local, otherSlot_invol, rCount_append, rCount_exprSigned, hr_o, hr_i]; omega
            · rw [otherSlot_invol, upd_other_hit_local, upd_other_hit_local]; exact Or.inl ⟨h_i, hr_i⟩
            · rw [otherSlot_invol, upd_other_hit_local]; exact ht_i
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 hS0_1 h_i ht_i hr_i h_o ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase3 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_self_local, upd_self_local, rCount_append, rCount_exprSigned,
                  upd_other_local, upd_other_local]
              rcases h_o with ⟨ho1, hro1⟩ | ⟨ho2, hro2⟩
              · exact Or.inl ⟨by simpa using (ho1.zpow pos).mul h_i,
                  by rw [hr_i, hro1]; omega, Or.inl ⟨ho1, ht_o⟩⟩
              · exact Or.inr ⟨by simpa using (ho2.zpow pos).mul h_i,
                  by rw [hr_i, hro2]; omega, Or.inl ⟨ho2, ht_o⟩⟩
            · rw [upd_self_local, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_other_local]; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 hS0_0 hS0_1 ?_ ?_ ?_
            · rw [upd_self_local, upd_self_local, otherSlot_invol, rCount_append, rCount_exprSigned,
                  upd_other_hit_local, upd_other_hit_local]
              rcases h_o with ⟨ho1, hro1⟩ | ⟨ho2, hro2⟩
              · exact Or.inl ⟨by simpa using (h_i.zpow pos).mul ho1,
                  by rw [hro1, hr_i]; omega, Or.inr ⟨h_i, ht_i⟩⟩
              · exact Or.inr ⟨by simpa using (h_i.zpow pos).mul ho2,
                  by rw [hro2, hr_i]; omega, Or.inr ⟨h_i, ht_i⟩⟩
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, upd_other_hit_local]; exact hnot_prim i
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 hS0_0 _ h_pair ht_i _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self_local, tCount_append, tCount_exprSigned]
              rcases h_pair with ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ | ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ <;> omega
            · rw [upd_other_local]
              rcases h_pair with ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ | ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ <;> omega
            · rw [upd_other_local, upd_other_local]; intro _; exact hnot_prim (otherSlot dst)
            · intro h4
              have hk0 : rCount E_S0 = 0 := by omega
              rw [upd_other_local, upd_self_local, upd_self_local, tCount_append, tCount_exprSigned]
              refine ⟨hk0, hS0_0 hk0, hnot_prim (otherSlot dst), ?_⟩
              rcases h_pair with ⟨hi13, _, ⟨ho01, hto⟩ | ⟨ho12, hto⟩⟩ |
                                 ⟨hi23, _, ⟨ho11, hto⟩ | ⟨ho12, hto⟩⟩
              · exact Or.inl ⟨by simpa using (ho01.zpow pos).mul hi13, by omega⟩
              · exact Or.inr (Or.inl ⟨by simpa using (ho12.zpow pos).mul hi13, by omega⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨by simpa using (ho11.zpow pos).mul hi23, by omega⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨by simpa using (ho12.zpow pos).mul hi23, by omega⟩))
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned]
              rcases h_pair with ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ | ⟨_, _, ⟨_, hto⟩ | ⟨_, hto⟩⟩ <;> omega
            · rw [otherSlot_invol, upd_other_hit_local]; omega
            · rw [otherSlot_invol, upd_other_hit_local, upd_other_hit_local]
              intro _; exact hnot_prim i
            · intro h4
              have hk0 : rCount E_S0 = 0 := by omega
              rw [otherSlot_invol, upd_other_hit_local, upd_self_local, upd_self_local,
                  tCount_append, tCount_exprSigned]
              refine ⟨hk0, hS0_0 hk0, hnot_prim i, ?_⟩
              rcases h_pair with ⟨hi13, _, ⟨ho01, hto⟩ | ⟨ho12, hto⟩⟩ |
                                 ⟨hi23, _, ⟨ho11, hto⟩ | ⟨ho12, hto⟩⟩
              · exact Or.inl ⟨by simpa using (hi13.zpow pos).mul ho01, by omega⟩
              · exact Or.inr (Or.inl ⟨by simpa using (hi13.zpow pos).mul ho12, by omega⟩)
              · exact Or.inr (Or.inr (Or.inl ⟨by simpa using (hi23.zpow pos).mul ho11, by omega⟩))
              · exact Or.inr (Or.inr (Or.inr ⟨by simpa using (hi23.zpow pos).mul ho12, by omega⟩))
      | phase4 i S₀ E_S0 hm hS0_eval hS0_t1 ht_i ht_o _ _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ (fun h4 => by omega)
            · rw [upd_self_local, tCount_append, tCount_exprSigned]; omega
            · rw [upd_other_local]; exact ht_o
            · rw [upd_other_local, upd_other_local]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ (fun h4 => by omega)
            · rw [upd_self_local, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, upd_other_hit_local]; omega
            · rw [otherSlot_invol, upd_other_hit_local, upd_other_hit_local]
              intro _; exact hnot_prim i

theorem isAKnStart_exists_phase0_five (n : ℕ) {r₀ : Relators 2} (hstart : IsAKnStart n r₀) :
    ∃ E₀ : Fin 2 → ColoredExpr,
      (∀ k, evalColored n (E₀ k) = r₀ k) ∧ PrePrimInv5 n 0 r₀ E₀ := by
  obtain ⟨i, posR, posT, cR, cT, hi, ho⟩ := hstart
  let E₀ : Fin 2 → ColoredExpr := fun k =>
    if k = i then [⟨false, posR, cR⟩] else [⟨true, posT, cT⟩]
  refine ⟨E₀, ?_, ?_⟩
  · intro k
    rcases Decidable.eq_or_ne k i with rfl | hne
    · simp only [E₀, if_true]; rw [hi]
      cases posR <;> simp [evalColored, evalFactor, baseRelator, zpowBool]
    · simp only [E₀, if_neg hne]; rw [eq_otherSlot_of_ne hne.symm, ho]
      cases posT <;> simp [evalColored, evalFactor, baseRelator, zpowBool]
  · refine .phase0 i ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact ⟨[(posR, cR)], [], rfl, rfl, by simp [prodR, prodS, rConj, hi]⟩
    · simp [E₀, rCount]
    · simp [E₀, tCount]
    · simp [E₀, if_neg (otherSlot_ne i), tCount]
    · simp [E₀, if_neg (otherSlot_ne i), rCount]
    · intro _
      exact ⟨[], [(posT, cT)], rfl, rfl, by simp [prodR, prodS, sConj, ho]⟩
    · simp [E₀, if_neg (otherSlot_ne i), rCount]

theorem prePrimInv5_until_first_primitive {n muls : ℕ} (hn : 3 ≤ n)
    (steps : List ColoredStep)
    (r : Relators 2) (E : Fin 2 → ColoredExpr)
    (heval : ∀ k, evalColored n (E k) = r k)
    (hinv : PrePrimInv5 n muls r E)
    (h_one_nonprim : ∃ k : Fin 2, ¬ IsPrimitive (r k))
    (hend : HasPrimitiveRow (runWordSteps steps r)) :
    ∃ (pref suff : List ColoredStep) (j : Fin 2),
      steps = pref ++ suff ∧
      IsPrimitive (runWordSteps pref r j) ∧
      (∃ k : Fin 2, ¬ IsPrimitive (runWordSteps pref r k)) ∧
      3 ≤ rCount (runExprSteps pref E j) ∧
      3 ≤ tCount (runExprSteps pref E j) ∧
      7 ≤ rCount (runExprSteps pref E j) + tCount (runExprSteps pref E j) ∧
      4 ≤ countMuls pref + muls ∧
      (tCount (runExprSteps pref E j) = 3 → 4 ≤ rCount (runExprSteps pref E j)) ∧
      (countMuls pref + muls = 4 →
        ((tCount (runExprSteps pref E j) = 4 ∧ Type34 (TnWord n) (runWordSteps pref r j)) ∨
         (tCount (runExprSteps pref E j) = 5 ∧ Type35 (TnWord n) (runWordSteps pref r j)) ∨
         (tCount (runExprSteps pref E j) = 3 ∧
           ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
             evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧ rCount E_S0 = 1 ∧
             SplitRS (TnWord n) 1 1 S₀ ∧
             (Type13 S₀ (runWordSteps pref r j) ∨ Type23 S₀ (runWordSteps pref r j))))) := by
  classical
  by_cases hnow : HasPrimitiveRow r
  · obtain ⟨j, hj⟩ := hnow
    obtain ⟨hr3, ht3, hsum7, hm4, ht3_r4, hm4_cls⟩ :=
      prePrimInv5_prim_consequences hn heval hinv hj
    exact ⟨[], steps, j, rfl, hj, h_one_nonprim, hr3, ht3, hsum7,
      by simpa [countMuls] using hm4, ht3_r4, by simpa [countMuls] using hm4_cls⟩
  · cases steps with
    | nil => exfalso; exact hnow hend
    | cons s rest =>
        have hstep_inv := prePrimInv5_step heval hnow hinv s
        have hstep_eval := evalColored_applyExprStep n s r E heval
        have hstep_nonprim := applyWordStep_preserves_one_nonprim hnow s
        obtain ⟨pref, suff, j, heq, hj, hnp, hr3, ht3, hsum7, hm4, ht3_r4, hm4_cls⟩ :=
          prePrimInv5_until_first_primitive hn rest (applyWordStep s r) (applyExprStep s E)
            hstep_eval hstep_inv hstep_nonprim hend
        have hcm : countMuls (s :: pref) + muls =
            countMuls pref + ((if s.isMul then 1 else 0) + muls) := by
          simp [countMuls]; omega
        refine ⟨s :: pref, suff, j, by rw [heq]; rfl, hj, hnp, hr3, ht3, hsum7,
          by rw [hcm]; exact hm4, ht3_r4, fun h4 => hm4_cls (by rw [← hcm]; exact h4)⟩

/-- **Unconditional All-Route `≥ 7`-Factor First-Primitive Bound & Complete `m = 4` Classification (`∀ n ≥ 3`):**
For every `(M1)/(M2)/(M3)` derivation from any `AK(n)` start (`n ≥ 3`) reaching a primitive row:
1. The literal colored expression `E_first := runExprSteps pref E₀ j` of the first primitive row
   satisfies `3 ≤ rCount E_first`, `3 ≤ tCount E_first`, **`7 ≤ rCount E_first + tCount E_first`**,
   and **`7 ≤ E_first.length`** unconditionally across **all** `tCount`.
2. If the prefix to the first primitive row uses **at most `4` multiplications** (`countMuls pref = 4`),
   the first primitive relator `w := runWordSteps pref r₀ j` belongs to one of four templates:
   `Type34 (TnWord n) w` (`W_{34}`), `Type35 (TnWord n) w` (`W_{35}`), `Type13 S₀ w` (`W_{43}`),
   or `Type23 S₀ w` (`W_{53}`) with `S₀ ∈ SplitRS (TnWord n) 1 1` (`k₀ ≥ 2` requires `≥ 5` muls). -/
theorem akn_first_primitive_factors_ge_seven_and_m4_classification_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (steps : List ColoredStep)
    (hend : HasPrimitiveRow (runWordSteps steps r₀)) :
    ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
      (∀ k, evalColored n (E₀ k) = r₀ k) ∧
      steps = pref ++ suff ∧
      evalColored n (runExprSteps pref E₀ j) = runWordSteps pref r₀ j ∧
      IsPrimitive (runWordSteps pref r₀ j) ∧
      3 ≤ rCount (runExprSteps pref E₀ j) ∧
      3 ≤ tCount (runExprSteps pref E₀ j) ∧
      7 ≤ rCount (runExprSteps pref E₀ j) + tCount (runExprSteps pref E₀ j) ∧
      7 ≤ (runExprSteps pref E₀ j).length ∧
      4 ≤ countMuls pref ∧
      (tCount (runExprSteps pref E₀ j) = 3 → 4 ≤ rCount (runExprSteps pref E₀ j)) ∧
      (countMuls pref = 4 →
        ((tCount (runExprSteps pref E₀ j) = 4 ∧ Type34 (TnWord n) (runWordSteps pref r₀ j)) ∨
         (tCount (runExprSteps pref E₀ j) = 5 ∧ Type35 (TnWord n) (runWordSteps pref r₀ j)) ∨
         (tCount (runExprSteps pref E₀ j) = 3 ∧
           ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
             evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧ rCount E_S0 = 1 ∧
             SplitRS (TnWord n) 1 1 S₀ ∧
             (Type13 S₀ (runWordSteps pref r₀ j) ∨ Type23 S₀ (runWordSteps pref r₀ j))))) := by
  obtain ⟨E₀, heval₀, hinv₀⟩ := isAKnStart_exists_phase0_five n hstart
  have hno₀ := not_hasPrimitiveRow_aknStart hn hstart
  have hnp₀ : ∃ k : Fin 2, ¬ IsPrimitive (r₀ k) := ⟨0, fun h0 => hno₀ ⟨0, h0⟩⟩
  obtain ⟨pref, suff, j, hsplit, hj, _, hr3, ht3, hsum7, hm4, ht3_r4, hm4_cls⟩ :=
    prePrimInv5_until_first_primitive hn steps r₀ E₀ heval₀ hinv₀ hnp₀ hend
  have hlen7 : 7 ≤ (runExprSteps pref E₀ j).length := by
    rw [← rCount_add_tCount_eq_length]; exact hsum7
  refine ⟨E₀, pref, suff, j, heval₀, hsplit,
    evalColored_runExprSteps n pref r₀ E₀ heval₀ j,
    hj, hr3, ht3, hsum7, hlen7, by omega, ht3_r4, fun h4 => hm4_cls (by omega)⟩

/-- Direct `AK(3)` specialization for official `ACPath` routes: the first primitive
relator on any `ACPath` from `ac00399Start` has **`≥ 7` base-relator conjugates** (`rCount ≥ 3`,
`tCount ≥ 3`, `rCount + tCount ≥ 7`), and any `4`-multiplication path to a primitive row lands in
`W_{34}`, `W_{35}`, `W_{43}`, or `W_{53}`. -/
theorem ac00399_first_primitive_factors_ge_seven
    {r_end : Relators 2} (p : ACPath ac00399Start r_end) (hend : HasPrimitiveRow r_end) :
    ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
      p.toColoredSteps = pref ++ suff ∧
      evalColored 3 (runExprSteps pref E₀ j) = runWordSteps pref ac00399Start j ∧
      IsPrimitive (runWordSteps pref ac00399Start j) ∧
      3 ≤ rCount (runExprSteps pref E₀ j) ∧
      3 ≤ tCount (runExprSteps pref E₀ j) ∧
      7 ≤ rCount (runExprSteps pref E₀ j) + tCount (runExprSteps pref E₀ j) ∧
      4 ≤ countMuls pref ∧
      (countMuls pref = 4 →
        (Type34 (TnWord 3) (runWordSteps pref ac00399Start j) ∨
         Type35 (TnWord 3) (runWordSteps pref ac00399Start j) ∨
         ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
           evalColored 3 E_S0 = S₀ ∧ tCount E_S0 = 1 ∧ rCount E_S0 = 1 ∧
           SplitRS (TnWord 3) 1 1 S₀ ∧
           (Type13 S₀ (runWordSteps pref ac00399Start j) ∨
            Type23 S₀ (runWordSteps pref ac00399Start j)))) := by
  have hend' : HasPrimitiveRow (runWordSteps p.toColoredSteps ac00399Start) := by
    rwa [p.run_toColoredSteps]
  obtain ⟨E₀, pref, suff, j, _, hsplit, hev, hj, hr3, ht3, h7, _, hm4, _, hcls⟩ :=
    akn_first_primitive_factors_ge_seven_and_m4_classification_all_n
      (by decide) isAKnStart_ac00399 p.toColoredSteps hend'
  refine ⟨E₀, pref, suff, j, hsplit, hev, hj, hr3, ht3, h7, hm4, ?_⟩
  intro h4
  rcases hcls h4 with ⟨_, h34⟩ | ⟨_, h35⟩ | ⟨_, h53⟩
  · exact Or.inl h34
  · exact Or.inr (Or.inl h35)
  · exact Or.inr (Or.inr h53)

private theorem expSum_of_isConj_m4 (i : Fin 2) {u v : Word 2} (h : IsConj u v) :
    expSum i u = expSum i v := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp [expSum_mul, expSum_inv]

/-- **All-`n` Generator Exclusions Across All Four `m = 4` Templates (`W_{34}, W_{35}, W_{43}, W_{53}`):**
1. For **every `n ≥ 3`**, **none** of the four `4`-multiplication
   templates (`Type34 (TnWord n)`, `Type35 (TnWord n)`, `Type13 S₀`, `Type23 S₀` with `rCount E_S0 = 1`)
   can reach a conjugate of **`gx` or `gx⁻¹`** (`x^±1`); hence reaching `x^±1` as the first primitive
   row requires **at least `5` multiplication moves** for all `n ≥ 3`.
2. For **every `n ≥ 4`**, **none** of the four `4`-multiplication templates can reach a conjugate of
   **`gy` or `gy⁻¹`** (`y^±1`) either; hence for `n ≥ 4`, reaching any conjugate of `x^±1` or `y^±1`
   as the first primitive row requires **at least `5` multiplication moves**. -/
theorem akn_four_mult_generator_exclusions_all_n {n : ℕ} (hn : 3 ≤ n) :
    (∀ w : Word 2, Type34 (TnWord n) w →
      ¬ IsConj w gx ∧ ¬ IsConj w gx⁻¹ ∧ ¬ IsConj w gy ∧ ¬ IsConj w gy⁻¹) ∧
    (∀ w : Word 2, Type35 (TnWord n) w →
      ¬ IsConj w gx ∧ ¬ IsConj w gx⁻¹ ∧ (4 ≤ n → ¬ IsConj w gy ∧ ¬ IsConj w gy⁻¹)) ∧
    (∀ {S₀ : Word 2} {E_S0 : ColoredExpr},
      evalColored n E_S0 = S₀ → tCount E_S0 = 1 → rCount E_S0 = 1 →
      (∀ w : Word 2, Type13 S₀ w →
        ¬ IsConj w gx ∧ ¬ IsConj w gx⁻¹ ∧ ¬ IsConj w gy ∧ ¬ IsConj w gy⁻¹) ∧
      (∀ w : Word 2, Type23 S₀ w →
        ¬ IsConj w gx ∧ ¬ IsConj w gx⁻¹ ∧ (4 ≤ n → ¬ IsConj w gy ∧ ¬ IsConj w gy⁻¹))) := by
  let E_T : ColoredExpr := [⟨true, true, 1⟩]
  have hET_eval : evalColored n E_T = TnWord n := by
    simp [E_T, evalColored, evalFactor, baseRelator]
  have hET_t : tCount E_T = 1 := rfl
  have hET_r : rCount E_T = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · -- `Type34 (TnWord n)`: `tCount = 4` (even), so `expSum 0 w + expSum 1 w` is even!
    intro w hw34
    obtain ⟨Ec, hEc_ev, hEc_t, _⟩ := hw34.exists_colored n hET_eval hET_t
    have hexp := expSum_evalColored n Ec
    rw [hEc_ev] at hexp
    have hpar := tCount_mod_two_eq_tSignedSum_mod_two Ec
    rw [hEc_t] at hpar
    have hsum_even : (expSum 0 w + expSum 1 w) % 2 = 0 := by
      have hsum : expSum 0 w + expSum 1 w = -tSignedSum Ec := by linarith [hexp.1, hexp.2]
      rw [hsum]; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hsum_even
      simp [gx, expSum_of] at hsum_even
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hsum_even
      simp [gx, expSum_inv, expSum_of] at hsum_even
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hsum_even
      simp [gy, expSum_of] at hsum_even
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hsum_even
      simp [gy, expSum_inv, expSum_of] at hsum_even
  · -- `Type35 (TnWord n)`: `rCount Ec = 3`, so `|expSum 0 w + n * (expSum 0 w + expSum 1 w)| ≤ 3`!
    intro w hw35
    obtain ⟨Ec, hEc_ev, _, hEc_r⟩ := hw35.exists_colored n hET_eval hET_t
    rw [hET_r] at hEc_r
    have hexp := expSum_evalColored n Ec
    rw [hEc_ev] at hexp
    have hr_abs := abs_rSignedSum_le_rCount Ec
    have hr_w : |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| ≤ 3 := by
      have heq : expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w) = rSignedSum Ec := by
        rw [hexp.1, hexp.2]; ring
      rw [heq]; omega
    have hbds := abs_le.mp hr_w
    refine ⟨?_, ?_, fun hn4 => ⟨?_, ?_⟩⟩
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hbds
      simp [gx, expSum_of] at hbds; omega
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hbds
      simp [gx, expSum_inv, expSum_of] at hbds; omega
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hbds
      simp [gy, expSum_of] at hbds; omega
    · intro hc
      rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at hbds
      simp [gy, expSum_inv, expSum_of] at hbds; omega
  · -- `k₀ = 1`: `Type13 S₀` (`|r| ≤ 2`) and `Type23 S₀` (`|r| ≤ 3`)
    intro S₀ E_S0 hS0 ht1 hr1
    refine ⟨?_, ?_⟩
    · intro w hw13
      have hab1 := (type13_abelian_bound n hS0 ht1 hw13).1
      rw [hr1] at hab1
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hc
        have h := abs_le.mp (hab1 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]; simp [gx, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gx, expSum_of] at h; omega
      · intro hc
        have h := abs_le.mp (hab1 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]
          simp [gx, expSum_inv, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gx, expSum_inv, expSum_of] at h; omega
      · intro hc
        have h := abs_le.mp (hab1 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]; simp [gy, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gy, expSum_of] at h; omega
      · intro hc
        have h := abs_le.mp (hab1 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]
          simp [gy, expSum_inv, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gy, expSum_inv, expSum_of] at h; omega
    · intro w hw23
      have hab2 := (type23_abelian_bound n hS0 ht1 hw23).1
      rw [hr1] at hab2
      refine ⟨?_, ?_, fun hn4 => ⟨?_, ?_⟩⟩
      · intro hc
        have h := abs_le.mp (hab2 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]; simp [gx, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gx, expSum_of] at h; omega
      · intro hc
        have h := abs_le.mp (hab2 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]
          simp [gx, expSum_inv, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gx, expSum_inv, expSum_of] at h; omega
      · intro hc
        have h := abs_le.mp (hab2 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]; simp [gy, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gy, expSum_of] at h; omega
      · intro hc
        have h := abs_le.mp (hab2 (by
          rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc]
          simp [gy, expSum_inv, expSum_of]))
        rw [expSum_of_isConj_m4 0 hc, expSum_of_isConj_m4 1 hc] at h
        simp [gy, expSum_inv, expSum_of] at h; omega

/-- Corollary for routes: on `AK(n)` (`n ≥ 3`), reaching a conjugate of `gx^±1` as the first
primitive relator requires **`≥ 5` multiplications**; for `n ≥ 4`, reaching a conjugate of
`gx^±1` or `gy^±1` as the first primitive relator requires **`≥ 5` multiplications**. -/
theorem akn_first_primitive_gx_min_five_mults_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (steps : List ColoredStep)
    (h_end_prim : HasPrimitiveRow (runWordSteps steps r₀))
    (h_first_gx : ∀ (pref suff : List ColoredStep) (j : Fin 2),
      steps = pref ++ suff →
      IsPrimitive (runWordSteps pref r₀ j) →
      countMuls pref = 4 →
      IsConj (runWordSteps pref r₀ j) gx ∨ IsConj (runWordSteps pref r₀ j) gx⁻¹) :
    5 ≤ countMuls steps := by
  obtain ⟨_, pref, suff, j, _, hsplit, _, hj, _, _, _, _, hm4, _, hcls⟩ :=
    akn_first_primitive_factors_ge_seven_and_m4_classification_all_n hn hstart steps h_end_prim
  have hpref_ge5 : 5 ≤ countMuls pref := by
    by_contra hlt5
    have h4 : countMuls pref = 4 := by omega
    have hgx_conj := h_first_gx pref suff j hsplit hj h4
    obtain ⟨hex34, hex35, hex1⟩ := akn_four_mult_generator_exclusions_all_n hn
    rcases hcls h4 with ⟨_, h34⟩ | ⟨_, h35⟩ | ⟨_, S₀, E_S0, hS0, ht1, hr1, _, h13_23⟩
    · rcases hgx_conj with hc | hc
      · exact (hex34 _ h34).1 hc
      · exact (hex34 _ h34).2.1 hc
    · rcases hgx_conj with hc | hc
      · exact (hex35 _ h35).1 hc
      · exact (hex35 _ h35).2.1 hc
    · rcases h13_23 with h13 | h23
      · rcases hgx_conj with hc | hc
        · exact ((hex1 hS0 ht1 hr1).1 _ h13).1 hc
        · exact ((hex1 hS0 ht1 hr1).1 _ h13).2.1 hc
      · rcases hgx_conj with hc | hc
        · exact ((hex1 hS0 ht1 hr1).2 _ h23).1 hc
        · exact ((hex1 hS0 ht1 hr1).2 _ h23).2.1 hc
  have hcm_app : ∀ L₁ L₂ : List ColoredStep,
      countMuls (L₁ ++ L₂) = countMuls L₁ + countMuls L₂ := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp [countMuls]
    | cons x xs ih => simp [countMuls, ih, Nat.add_assoc]
  rw [hsplit, hcm_app pref suff]; omega

-- ============================================================================
-- Section 3: Dedekind–Rolli Sawtooth Quasimorphism on `ℤ_n * ℤ_{n+1}` (`∀ n ≥ 3`)
-- ============================================================================

/-- Odd integer sawtooth weight on `ℤ_n * ℤ_{n+1}` syllables:
`(false, e) ↦ n - 2 * e` (`x^e`), `(true, e) ↦ 0` (`y^e`). -/
def sigmaX (n : ℕ) (s : SylZn) : ℤ :=
  if s.1 then 0 else (n : ℤ) - 2 * (s.2 : ℤ)

/-- Unhomogenized Dedekind–Rolli `x`-sawtooth functional on `ℤ_n * ℤ_{n+1}` syllable lists. -/
def phiX (n : ℕ) (L : List SylZn) : ℤ :=
  (L.map (sigmaX n)).sum

@[simp] theorem phiX_nil (n : ℕ) : phiX n [] = 0 := rfl

@[simp] theorem phiX_cons (n : ℕ) (s : SylZn) (tl : List SylZn) :
    phiX n (s :: tl) = sigmaX n s + phiX n tl := by
  simp [phiX]

theorem phiX_append (n : ℕ) (A B : List SylZn) :
    phiX n (A ++ B) = phiX n A + phiX n B := by
  simp [phiX, List.map_append, List.sum_append]

theorem phiX_reverse (n : ℕ) (L : List SylZn) :
    phiX n L.reverse = phiX n L := by
  induction L with
  | nil => rfl
  | cons s tl ih =>
      rw [List.reverse_cons, phiX_append, ih, phiX_cons, phiX_cons, phiX_nil]
      ring

theorem phiX_of_isRotEqv (n : ℕ) {u v : List SylZn} (h : IsRotEqv u v) :
    phiX n u = phiX n v := by
  induction h with
  | rel _ _ hr =>
      obtain ⟨p, s, rfl, rfl⟩ := hr
      rw [phiX_append, phiX_append, add_comm]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem sigmaX_invSylZn (n : ℕ) {s : SylZn} (hs : validSyl n s = true) :
    sigmaX n (invSylZn n s) = -sigmaX n s := by
  rcases s with ⟨b, e⟩
  have hv : 1 ≤ e ∧ e < modLim n b := of_decide_eq_true hs
  cases b
  · dsimp [modLim] at hv
    simp only [invSylZn, modLim, sigmaX, Bool.false_eq_true, if_false]
    omega
  · simp [invSylZn, sigmaX]

/-- Key single-seam sawtooth defect: merging or cancelling two valid syllables `s₁, s₂` with
`s₁.1 = s₂.1` changes `sigmaX` by `0` on full cancellation (`(s₁.2 + s₂.2) % modLim = 0`) and by
at most `±n` on non-cancelling wraparound. -/
private theorem seam_sigmaX_defect (n : ℕ) {s₁ s₂ : SylZn}
    (h1 : validSyl n s₁ = true) (h2 : validSyl n s₂ = true) (hb : s₁.1 = s₂.1) :
    ((s₁.2 + s₂.2) % modLim n s₁.1 = 0 → sigmaX n s₁ + sigmaX n s₂ = 0) ∧
    ((s₁.2 + s₂.2) % modLim n s₁.1 ≠ 0 →
      |sigmaX n (s₁.1, (s₁.2 + s₂.2) % modLim n s₁.1) - (sigmaX n s₁ + sigmaX n s₂)| ≤ (n : ℤ)) := by
  rcases s₁ with ⟨b₁, e₁⟩
  rcases s₂ with ⟨b₂, e₂⟩
  dsimp only at hb; subst hb
  have hv₁ : 1 ≤ e₁ ∧ e₁ < modLim n b₁ := of_decide_eq_true h1
  have hv₂ : 1 ≤ e₂ ∧ e₂ < modLim n b₁ := of_decide_eq_true h2
  cases b₁
  · dsimp [modLim] at hv₁ hv₂ ⊢
    constructor
    · intro h0
      have hadd : e₁ + e₂ = n := by
        have hlt : e₁ + e₂ < 2 * n := by omega
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
        rcases q with _ | _ | q' <;> nlinarith
      simp only [sigmaX, Bool.false_eq_true, if_false]; omega
    · intro hne0
      by_cases hlt : e₁ + e₂ < n
      · rw [Nat.mod_eq_of_lt hlt]
        simp only [sigmaX, Bool.false_eq_true, if_false]
        have hd : (n : ℤ) - 2 * ↑(e₁ + e₂) - ((n : ℤ) - 2 * ↑e₁ + ((n : ℤ) - 2 * ↑e₂)) = -(n : ℤ) := by
          push_cast; ring
        rw [hd, abs_neg, abs_of_nonneg (by omega)]
      · have hgt : n < e₁ + e₂ := by
          by_contra hle
          have heq : e₁ + e₂ = n := by omega
          exact hne0 (by rw [heq, Nat.mod_self])
        have hmod : (e₁ + e₂) % n = e₁ + e₂ - n := by
          have hrew : e₁ + e₂ = n + (e₁ + e₂ - n) := by omega
          conv_lhs => rw [hrew]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        simp only [sigmaX, Bool.false_eq_true, if_false]
        have hd : (n : ℤ) - 2 * ↑(e₁ + e₂ - n) -
            ((n : ℤ) - 2 * ↑e₁ + ((n : ℤ) - 2 * ↑e₂)) = (n : ℤ) := by omega
        rw [hd, abs_of_nonneg (by omega)]
  · simp only [sigmaX, if_true]
    exact ⟨fun _ => rfl, fun _ => by norm_num⟩

/-- Cyclic reduction `cycRedZn n L` on any reduced list `L` changes `phiX n` by at most `n`:
full-cancellation steps have `Δ phiX = 0`, and a merging step terminates immediately with
`|Δ phiX| ≤ n`. -/
theorem abs_phiX_cycRedZn_sub_le (n : ℕ) :
    ∀ (k : ℕ) (L : List SylZn),
      L.length ≤ k → isRedZn n L = true →
      |phiX n (cycRedZn n L) - phiX n L| ≤ (n : ℤ)
  | 0, L, hle, _ => by
      have hnil : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hc0 : cycRedZn n [] = [] := rfl
      rw [hc0]; simp
  | k + 1, L, hle, hL_red => by
      cases hst : cycStepZn n L with
      | none =>
          rw [cycRedZn_step_none n hst, sub_self, abs_zero]; omega
      | some L' =>
          rw [cycRedZn_step_some n hst]
          rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
          · cases hst
          · cases hst
          · have hsp : s₂ :: tl = (s₂ :: tl).dropLast ++
                [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] :=
              (List.dropLast_append_getLast (List.cons_ne_nil s₂ tl)).symm
            let mid := (s₂ :: tl).dropLast
            let last := (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)
            have hL_eq : s₁ :: s₂ :: tl = [s₁] ++ mid ++ [last] := by
              change s₁ :: (s₂ :: tl) = s₁ :: (mid ++ [last])
              rw [← hsp]
            have hL_len : mid.length + 2 = (s₁ :: s₂ :: tl).length := by
              have hc := congrArg List.length hL_eq
              simp only [List.length_append, List.length_singleton] at hc
              omega
            have hs1_val : validSyl n s₁ = true := isRedZn_head_valid n hL_red
            have hmid_last_red : isRedZn n (mid ++ [last]) = true := by
              rw [hL_eq, List.append_assoc, isRedZn_append_iff] at hL_red
              simp only [Bool.and_eq_true] at hL_red; exact hL_red.1.2
            have hmid_red : isRedZn n mid = true := by
              rw [isRedZn_append_iff] at hmid_last_red
              simp only [Bool.and_eq_true] at hmid_last_red; exact hmid_last_red.1.1
            have hlast_val : validSyl n last = true := by
              rw [isRedZn_append_iff] at hmid_last_red
              simp only [Bool.and_eq_true] at hmid_last_red; exact hmid_last_red.1.2
            have hst' : cycStepZn n (s₁ :: (mid ++ [last])) = some L' := by
              dsimp [mid, last]
              rwa [← hsp]
            rw [cycStepZn_snoc] at hst'
            change (if s₁.1 = last.1 then
                if (last.2 + s₁.2) % modLim n s₁.1 = 0 then some mid
                else some ((s₁.1, (last.2 + s₁.2) % modLim n s₁.1) :: mid)
              else none) = some L' at hst'
            split_ifs at hst' with hb hsum0
            · have hL' : mid = L' := Option.some.inj hst'
              subst hL'
              have hzero := (seam_sigmaX_defect n hlast_val hs1_val hb.symm).1
                (by rwa [← hb])
              have hphi_eq : phiX n (s₁ :: s₂ :: tl) = phiX n mid := by
                rw [hL_eq, phiX_append, phiX_append]
                simp only [phiX_cons, phiX_nil, add_zero]
                linarith
              rw [hphi_eq]
              exact abs_phiX_cycRedZn_sub_le n k mid (by omega) hmid_red
            · have hL' : (s₁.1, (last.2 + s₁.2) % modLim n s₁.1) :: mid = L' :=
                Option.some.inj hst'
              subst hL'
              let s_m : SylZn := (s₁.1, (last.2 + s₁.2) % modLim n s₁.1)
              have hnone_next : cycStepZn n (s_m :: mid) = none := by
                rcases hmid_cases : mid with _ | ⟨m₀, mtl⟩
                · rfl
                · have hsp_m : m₀ :: mtl = (m₀ :: mtl).dropLast ++
                      [(m₀ :: mtl).getLast (List.cons_ne_nil m₀ mtl)] :=
                    (List.dropLast_append_getLast (List.cons_ne_nil m₀ mtl)).symm
                  have hml_red : isRedZn n ((m₀ :: mtl) ++ [last]) = true := by
                    rwa [← hmid_cases]
                  rw [isRedZn_append_iff] at hml_red
                  simp only [Bool.and_eq_true] at hml_red
                  have hget_m : (m₀ :: mtl).getLast? =
                      some ((m₀ :: mtl).getLast (List.cons_ne_nil m₀ mtl)) :=
                    List.getLast?_eq_some_getLast (List.cons_ne_nil m₀ mtl)
                  rw [hget_m, List.head?_singleton] at hml_red
                  have hne_ml : ((m₀ :: mtl).getLast (List.cons_ne_nil m₀ mtl)).1 ≠ last.1 :=
                    bne_iff_ne.mp hml_red.2
                  rw [hsp_m, cycStepZn_snoc, if_neg]
                  dsimp [s_m]; rw [hb]; exact hne_ml.symm
              rw [cycRedZn_step_none n hnone_next]
              have hdef := (seam_sigmaX_defect n hlast_val hs1_val hb.symm).2
                (by rwa [← hb])
              have hdiff_eq :
                  phiX n (s_m :: mid) - phiX n (s₁ :: s₂ :: tl) =
                    sigmaX n (last.1, (last.2 + s₁.2) % modLim n last.1) -
                      (sigmaX n last + sigmaX n s₁) := by
                rw [hL_eq, phiX_append, phiX_append]
                dsimp [s_m]
                rw [hb]
                simp only [phiX_cons, phiX_nil, add_zero]
                ring
              rwa [hdiff_eq]

/-- Reverse-list left action computing `evalWordZn (evalSylZn n R.reverse * evalSylZn n B)`. -/
private def actRevList (n : ℕ) : List SylZn → List SylZn → List SylZn
  | [], B => B
  | s :: rest, B => actRevList n rest (actSylList n s B)

private theorem isRedZn_reverse (n : ℕ) :
    ∀ {L : List SylZn}, isRedZn n L = true → isRedZn n L.reverse = true
  | [], _ => rfl
  | [s], hs => hs
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedZn, Bool.and_eq_true] at h
      have ih := isRedZn_reverse n h.2
      rw [List.reverse_cons, isRedZn_append_iff]
      have hlast_rev : (s₂ :: tl).reverse.getLast? = some s₂ := by
        rw [List.getLast?_reverse]; rfl
      rw [ih, isRedZn_singleton_iff, h.1.1, hlast_rev, List.head?_singleton]
      have h12 : s₁.1 ≠ s₂.1 := bne_iff_ne.mp h.1.2
      exact bne_iff_ne.mpr h12.symm

private theorem evalWordZn_mul_eq_actRevList (n : ℕ) :
    ∀ (R : List SylZn) {B : List SylZn},
      isRedZn n R = true → isRedZn n B = true →
      evalWordZn (evalSylZn n R.reverse * evalSylZn n B) = actRevList n R B
  | [], B, _, hB => by
      simp [actRevList, evalSylZn, evalWordZn_evalSylZn n hB]
  | s :: rest, B, hR, hB => by
      have hs : validSyl n s = true := isRedZn_head_valid n hR
      have hrest : isRedZn n rest = true := isRedZn_tail n hR
      have hact_red : isRedZn n (actSylList n s B) = true := isRedZn_actSylList n hs hB
      simp only [List.reverse_cons, evalSylZn_append, evalSylZn, mul_one, mul_assoc, actRevList]
      rw [← evalSylZn_actSylList n hs hB]
      exact evalWordZn_mul_eq_actRevList n rest hrest hact_red

private theorem actRevList_disjoint (n : ℕ) :
    ∀ (R B : List SylZn),
      isRedZn n R = true → isRedZn n B = true →
      (∀ r ∈ R.head?, ∀ b ∈ B.head?, r.1 ≠ b.1) →
      actRevList n R B = R.reverse ++ B
  | [], B, _, _, _ => by simp [actRevList]
  | r :: rs, B, hR, hB, hdisj => by
      have hr_val : validSyl n r = true := isRedZn_head_valid n hR
      have hrs_red : isRedZn n rs = true := isRedZn_tail n hR
      have hrs_ne_r : ∀ r₂ ∈ rs.head?, r₂.1 ≠ r.1 := by
        rcases rs with _ | ⟨r₂, rtl⟩
        · intro _ h; cases h
        · intro x hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          simp only [isRedZn, Bool.and_eq_true] at hR
          exact (bne_iff_ne.mp hR.1.2).symm
      rcases B with _ | ⟨b, bs⟩
      · simp only [actRevList, actSylList]
        have hrec := actRevList_disjoint n rs [r] hrs_red hr_val (by
          intro r₂ hr₂ x hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          exact hrs_ne_r r₂ hr₂)
        rw [hrec, List.reverse_cons, List.append_nil]
      · have hrb : r.1 ≠ b.1 := hdisj r rfl b rfl
        have hact : actSylList n r (b :: bs) = r :: b :: bs := by
          simp [actSylList, hrb]
        have hrb_red : isRedZn n (r :: b :: bs) = true := by
          rw [← hact]; exact isRedZn_actSylList n hr_val hB
        simp only [actRevList, hact]
        have hrec := actRevList_disjoint n rs (r :: b :: bs) hrs_red hrb_red (by
          intro r₂ hr₂ x hx
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
          subst hx
          exact hrs_ne_r r₂ hr₂)
        rw [hrec, List.reverse_cons, List.append_assoc]; rfl

/-- Bounded quasimorphism multiplication defect on `HZn n`: for all `u, v ∈ HZn n`,
`|phiX n (evalWordZn (u * v)) - (phiX n (evalWordZn u) + phiX n (evalWordZn v))| ≤ n`. -/
theorem abs_phiX_mul_HZn_sub_le (n : ℕ) {u v : Equiv.Perm (RedZn n)}
    (hu : u ∈ HZn n) (hv : v ∈ HZn n) :
    |phiX n (evalWordZn (u * v)) - (phiX n (evalWordZn u) + phiX n (evalWordZn v))| ≤ (n : ℤ) := by
  have hrec : ∀ (R B : List SylZn),
      isRedZn n R = true → isRedZn n B = true →
      |phiX n (actRevList n R B) - (phiX n R + phiX n B)| ≤ (n : ℤ) := by
    intro R
    induction R with
    | nil =>
        intro B _ _; simp [actRevList]
    | cons s rest ih =>
        intro B hR hB
        have hs_val : validSyl n s = true := isRedZn_head_valid n hR
        have hrest_red : isRedZn n rest = true := isRedZn_tail n hR
        have hrest_ne_s : ∀ r₂ ∈ rest.head?, r₂.1 ≠ s.1 := by
          rcases rest with _ | ⟨r₂, rtl⟩
          · intro _ h; cases h
          · intro x hx
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            subst hx
            simp only [isRedZn, Bool.and_eq_true] at hR
            exact (bne_iff_ne.mp hR.1.2).symm
        rcases B with _ | ⟨h, t⟩
        · have hdis := actRevList_disjoint n (s :: rest) [] hR hB (by intro _ _ _ hb; cases hb)
          rw [hdis, List.append_nil, phiX_reverse, phiX_nil, add_zero, sub_self, abs_zero]
          omega
        · have hh_val : validSyl n h = true := isRedZn_head_valid n hB
          have ht_red : isRedZn n t = true := isRedZn_tail n hB
          by_cases hb : s.1 = h.1
          · rcases s with ⟨bs, es⟩
            rcases h with ⟨bh, eh⟩
            dsimp only at hb; subst hb
            by_cases hsum0 : (es + eh) % modLim n bs = 0
            · have hact : actSylList n (bs, es) ((bs, eh) :: t) = t := by
                simp [actSylList, hsum0]
              have hzero := (seam_sigmaX_defect n hs_val hh_val rfl).1 hsum0
              simp only [actRevList, hact, phiX_cons]
              have hrew : phiX n (actRevList n rest t) -
                  (sigmaX n (bs, es) + phiX n rest + (sigmaX n (bs, eh) + phiX n t)) =
                  phiX n (actRevList n rest t) - (phiX n rest + phiX n t) := by linarith
              rw [hrew]
              exact ih t hrest_red ht_red
            · let s_m : SylZn := (bs, (es + eh) % modLim n bs)
              have hact : actSylList n (bs, es) ((bs, eh) :: t) = s_m :: t := by
                simp [actSylList, hsum0, s_m]
              have hsm_red : isRedZn n (s_m :: t) = true := by
                rw [← hact]; exact isRedZn_actSylList n hs_val hB
              have hdis := actRevList_disjoint n rest (s_m :: t) hrest_red hsm_red (by
                intro r₂ hr₂ x hx
                simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
                subst hx
                exact hrest_ne_s r₂ hr₂)
              simp only [actRevList, hact]
              rw [hdis, phiX_append, phiX_reverse, phiX_cons, phiX_cons, phiX_cons]
              have hdef := (seam_sigmaX_defect n hs_val hh_val rfl).2 hsum0
              have hrew : phiX n rest + (sigmaX n s_m + phiX n t) -
                  (sigmaX n (bs, es) + phiX n rest + (sigmaX n (bs, eh) + phiX n t)) =
                  sigmaX n s_m - (sigmaX n (bs, es) + sigmaX n (bs, eh)) := by ring
              rwa [hrew]
          · have hdis := actRevList_disjoint n (s :: rest) (h :: t) hR hB (by
              intro r₂ hr₂ x hx
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr₂ hx
              subst hr₂; subst hx; exact hb)
            rw [hdis, phiX_append, phiX_reverse, sub_self, abs_zero]
            omega
  let U := evalWordZn u
  let V := evalWordZn v
  have hU_red : isRedZn n U = true := evalWordZn_isRedZn u
  have hV_red : isRedZn n V = true := evalWordZn_isRedZn v
  have hUr_red : isRedZn n U.reverse = true := isRedZn_reverse n hU_red
  have huv_eq : u * v = evalSylZn n (U.reverse).reverse * evalSylZn n V := by
    rw [List.reverse_reverse, evalSylZn_evalWordZn n hu, evalSylZn_evalWordZn n hv]
  rw [huv_eq, evalWordZn_mul_eq_actRevList n U.reverse hUr_red hV_red]
  have h1 := hrec U.reverse V hUr_red hV_red
  rwa [phiX_reverse] at h1

/-- Exact homogenized sawtooth value on any single `relAK^±1` conjugate in `ℤ_n * ℤ_{n+1}` (`n ≥ 3`):
`phiX n (cycRedZn n (evalWordZn (rhoZn n _ (rConj bR c)))) = ±(n - 2)`. -/
theorem abs_phiX_cycRedZn_rConj {n : ℕ} (hn : 3 ≤ n) (bR : Bool) (c : Word 2) :
    |phiX n (cycRedZn n (evalWordZn (rhoZn n (by omega) (rConj bR c))))| = (n : ℤ) - 2 := by
  have hn2 : 2 ≤ n := by omega
  have hconj : rhoZn n hn2 (rConj bR c) =
      rhoZn n hn2 c * rhoZn n hn2 (zpowBool relAK bR) * (rhoZn n hn2 c)⁻¹ := by
    simp [rConj, map_mul, map_inv]
  have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c)
    (rhoZn_mem_HZn hn2 (zpowBool relAK bR))
  rw [hconj, phiX_of_isRotEqv n hrot]
  have hrel := rhoZn_relAK_rot0 hn
  cases bR
  · -- `bR = false`: `relAK⁻¹` -> `rotRZn n 6`
    change |phiX n (cycRedZn n (evalWordZn (rhoZn n hn2 relAK⁻¹)))| = (n : ℤ) - 2
    rw [hrel.2]
    obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, hshape, hred, _, ha05, _, _, _, _, _, _, _⟩ :=
      rotRZn_props hn 6
    rw [evalWordZn_evalSylZn n hred]
    have hnone : cycStepZn n (rotRZn n 6) = none := by
      rw [hshape]
      change cycStepZn n (a₀ :: ([a₁, a₂, a₃, a₄] ++ [a₅])) = none
      rw [cycStepZn_snoc, if_neg ha05]
    rw [cycRedZn_step_none n hnone]
    have hphi6 : phiX n (rotRZn n 6) = -((n : ℤ) - 2) := by
      simp [rotRZn, phiX, sigmaX]; omega
    rw [hphi6, abs_neg, abs_of_nonneg (by omega)]
  · -- `bR = true`: `relAK` -> `rotRZn n 0`
    change |phiX n (cycRedZn n (evalWordZn (rhoZn n hn2 relAK)))| = (n : ℤ) - 2
    rw [hrel.1]
    obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅, hshape, hred, _, ha05, _, _, _, _, _, _, _⟩ :=
      rotRZn_props hn 0
    rw [evalWordZn_evalSylZn n hred]
    have hnone : cycStepZn n (rotRZn n 0) = none := by
      rw [hshape]
      change cycStepZn n (a₀ :: ([a₁, a₂, a₃, a₄] ++ [a₅])) = none
      rw [cycStepZn_snoc, if_neg ha05]
    rw [cycRedZn_step_none n hnone]
    have hphi0 : phiX n (rotRZn n 0) = (n : ℤ) - 2 := by
      simp [rotRZn, phiX, sigmaX]; omega
    rw [hphi0, abs_of_nonneg (by omega)]

/-- On every `GoodPosWord v` (`n ≥ 3`), every `x`-syllable in `ℤ_n * ℤ_{n+1}` is `(false, 1)`
with `sigmaX = n - 2`, so `phiX n (cycRedZn n (evalWordZn (rhoZn n _ v))) = expSum 0 v * (n - 2)`. -/
theorem phiX_cycRedZn_goodPosWord {n : ℕ} (hn : 3 ≤ n) {v : Word 2} (hv : GoodPosWord v) :
    phiX n (cycRedZn n (evalWordZn (rhoZn n (by omega) v))) = expSum 0 v * ((n : ℤ) - 2) := by
  have hn2 : 2 ≤ n := by omega
  have hx_eq : rhoZn n hn2 gx = sylPermTotal n (false, 1) := by
    rw [rhoZn_gx, permXZn, sylPermTotal_valid n (validSyl_unit_x hn2)]
  have hyInv_eq : rhoZn n hn2 gy⁻¹ = sylPermTotal n (true, n) := by
    rw [map_inv, rhoZn_gy, permYZn, ← sylPermTotal_valid n (validSyl_unit_y (by omega)),
      sylPermTotal_inv (by omega)]
    rfl
  have hyInv2_eq : rhoZn n hn2 (gy⁻¹ * gy⁻¹) = sylPermTotal n (true, n - 1) := by
    rw [map_mul, hyInv_eq]
    have hv_n : validSyl n (true, n) = true := by
      simp only [validSyl, modLim, if_true, decide_eq_true_eq]; omega
    rw [sylPermTotal_mul_same_bool n true hv_n hv_n]
    have hmod : (n + n) % modLim n true = n - 1 := by
      change (n + n) % (n + 1) = n - 1
      have h1 : n + n = (n + 1) + (n - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, if_neg (by omega)]
  have h_ind : ∀ {w : Word 2} (hw : GoodPosWord w),
      ∃ L : List SylZn,
        L ≠ [] ∧
        isRedZn n L = true ∧
        (L.headD (true, 0)).1 = false ∧
        (L.getLastD (false, 0)).1 = true ∧
        rhoZn n hn2 w = evalSylZn n L ∧
        phiX n L = expSum 0 w * ((n : ℤ) - 2) := by
    intro w hw
    induction hw with
    | b2 =>
        let L₀ : List SylZn := [(false, 1), (true, n - 1)]
        have hred₀ : isRedZn n L₀ = true := by
          simp only [L₀, isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
            decide_eq_true_eq, Bool.and_eq_true]
          exact ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
        have hrho₀ : rhoZn n hn2 (gx * gy⁻¹ * gy⁻¹) = evalSylZn n L₀ := by
          rw [mul_assoc, map_mul, hx_eq, hyInv2_eq]; simp [L₀, evalSylZn]
        refine ⟨L₀, by simp [L₀], hred₀, rfl, rfl, hrho₀, ?_⟩
        simp [L₀, phiX, sigmaX, gx, gy, expSum_mul, expSum_inv, expSum_of]
    | @prependB1 v₀ _ ih =>
        obtain ⟨L₀, hne₀, hred₀, hhd₀, hlt₀, hrho₀, hphi₀⟩ := ih
        let L : List SylZn := [(false, 1), (true, n)] ++ L₀
        have hred : isRedZn n L = true := by
          change isRedZn n ([(false, 1), (true, n)] ++ L₀) = true
          rw [isRedZn_append_iff]
          have hb1 : isRedZn n [(false, 1), (true, n)] = true := by
            simp only [isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
              decide_eq_true_eq, Bool.and_eq_true]
            exact ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
          rcases L₀ with _ | ⟨x₀, xtl⟩
          · exact absurd rfl hne₀
          · simp only [List.headD_cons] at hhd₀
            simp [hb1, hred₀, hhd₀]
        have hlt : (L.getLastD (false, 0)).1 = true := by
          rcases L₀ with _ | ⟨x₀, xtl⟩
          · exact absurd rfl hne₀
          · simpa [L] using hlt₀
        have hrho : rhoZn n hn2 ((gx * gy⁻¹) * v₀) = evalSylZn n L := by
          rw [map_mul, map_mul, hx_eq, hyInv_eq, hrho₀]
          change _ = evalSylZn n ([(false, 1), (true, n)] ++ L₀)
          rw [evalSylZn_append]; simp [evalSylZn, mul_assoc]
        refine ⟨L, by simp [L], hred, rfl, hlt, hrho, ?_⟩
        dsimp [L]
        simp [phiX_cons, hphi₀, sigmaX, expSum_mul, expSum_inv, gx, gy, expSum_of]
        ring
    | @mul u₀ v₀ _ _ ih₁ ih₂ =>
        obtain ⟨L₁, hne₁, hred₁, hhd₁, hlt₁, hrho₁, hphi₁⟩ := ih₁
        obtain ⟨L₂, hne₂, hred₂, hhd₂, hlt₂, hrho₂, hphi₂⟩ := ih₂
        let L := L₁ ++ L₂
        have hred : isRedZn n L = true := by
          dsimp [L]; rw [isRedZn_append_iff]
          rcases L₁ with _ | ⟨x₁, tl₁⟩
          · exact absurd rfl hne₁
          · rcases L₂ with _ | ⟨x₂, tl₂⟩
            · exact absurd rfl hne₂
            · have hg1 : (x₁ :: tl₁).getLast? =
                  some ((x₁ :: tl₁).getLast (List.cons_ne_nil x₁ tl₁)) :=
                List.getLast?_eq_some_getLast (List.cons_ne_nil x₁ tl₁)
              have gl1 : ((x₁ :: tl₁).getLast (List.cons_ne_nil x₁ tl₁)).1 = true := by
                have hgd : (x₁ :: tl₁).getLastD (false, 0) =
                    (x₁ :: tl₁).getLast (List.cons_ne_nil x₁ tl₁) := by
                  rcases tl₁ with _ | ⟨z, zs⟩ <;> rfl
                rwa [← hgd]
              simp only [List.headD_cons] at hhd₂
              simp [hred₁, hred₂, hg1, gl1, hhd₂]
        have hhd : (L.headD (true, 0)).1 = false := by
          rcases L₁ with _ | ⟨x₁, tl₁⟩
          · exact absurd rfl hne₁
          · simpa [L] using hhd₁
        have hlt : (L.getLastD (false, 0)).1 = true := by
          have happ_lastD : ∀ (A : List SylZn) (x : SylZn) (xs : List SylZn),
              (A ++ (x :: xs)).getLastD (false, 0) = (x :: xs).getLastD (false, 0) := by
            intro A x xs
            induction A with
            | nil => rfl
            | cons a as ihA =>
                have hne_rhs : as ++ (x :: xs) ≠ [] := by simp
                have hcons_app : (a :: as) ++ (x :: xs) = a :: (as ++ (x :: xs)) := rfl
                rw [hcons_app]
                rcases h_as : as ++ (x :: xs) with _ | ⟨y, ys⟩
                · exact absurd h_as hne_rhs
                · rw [show (a :: y :: ys).getLastD (false, 0) = (y :: ys).getLastD (false, 0) from rfl,
                      ← h_as, ihA]
          rcases L₂ with _ | ⟨x₂, tl₂⟩
          · exact absurd rfl hne₂
          · dsimp [L]; rw [happ_lastD L₁ x₂ tl₂]; exact hlt₂
        have hrho : rhoZn n hn2 (u₀ * v₀) = evalSylZn n L := by
          rw [map_mul, hrho₁, hrho₂, evalSylZn_append]
        refine ⟨L, by simp [L, hne₁], hred, hhd, hlt, hrho, ?_⟩
        dsimp [L]
        rw [phiX_append, hphi₁, hphi₂, expSum_mul]
        ring
  obtain ⟨L, hne, hred, hhd, hlt, hrho, hphi⟩ := h_ind hv
  have hcyc : cycRedZn n (evalWordZn (rhoZn n hn2 v)) = L := by
    rw [hrho, evalWordZn_evalSylZn n hred]
    rcases L with _ | ⟨a, rest⟩
    · exact absurd rfl hne
    · rcases rest with _ | ⟨b, tl⟩
      · have hhd' : a.1 = false := hhd
        have hlt' : a.1 = true := hlt
        rw [hhd'] at hlt'; cases hlt'
      · have hsp : b :: tl = (b :: tl).dropLast ++ [(b :: tl).getLast (List.cons_ne_nil b tl)] :=
          (List.dropLast_append_getLast (List.cons_ne_nil b tl)).symm
        have ha_f : a.1 = false := hhd
        have hlast_t : ((b :: tl).getLast (List.cons_ne_nil b tl)).1 = true := hlt
        apply cycRedZn_step_none
        rw [hsp, cycStepZn_snoc, if_neg (by rw [ha_f, hlast_t]; decide)]
  rwa [hcyc]

/-- **Dedekind–Rolli Sawtooth Quasimorphism Bound on `AK(n)` (`∀ n ≥ 3`):**
1. For **every** colored expression `E : ColoredExpr` (arbitrary `tCount E`),
   `|phiX n (cycRedZn n (evalWordZn (rhoZn n _ (evalColored n E))))| ≤ rCount E * (3 * n - 2)`.
2. Consequently, whenever `evalColored n E` is conjugate in `Word 2` to any `GoodPosWord v`,
   **`expSum 0 v * (n - 2) ≤ rCount E * (3 * n - 2)`** (bounding `expSum 0 v` and `|tSignedSum E|`
   linearly in `rCount E` across arbitrary unbounded `tCount E`!). -/
theorem sawtooth_x_quasimorphism_bound {n : ℕ} (hn : 3 ≤ n) (E : ColoredExpr) :
    |phiX n (cycRedZn n (evalWordZn (rhoZn n (by omega) (evalColored n E))))| ≤
      (rCount E : ℤ) * (3 * (n : ℤ) - 2) ∧
    (∀ v : Word 2, GoodPosWord v → IsConj (evalColored n E) v →
      expSum 0 v * ((n : ℤ) - 2) ≤ (rCount E : ℤ) * (3 * (n : ℤ) - 2)) := by
  have hn2 : 2 ≤ n := by omega
  have h_unhom :
      ∀ (k : ℕ) (F : ColoredExpr),
        rCount F = k → 1 ≤ k →
        |phiX n (evalWordZn (rhoZn n hn2 (evalColored n F)))| ≤
          (k : ℤ) * (3 * (n : ℤ) - 2) - (n : ℤ) := by
    intro k
    induction k with
    | zero => intro _ _ hk; omega
    | succ m ih =>
        intro F hrc _
        obtain ⟨bR, c, F_rest, hrc_rest, hsplit⟩ :=
          rhoZn_evalColored_split_first_R hn2 F (by omega)
        have h_one_R :
            |phiX n (evalWordZn (rhoZn n hn2 (rConj bR c)))| ≤ 2 * (n : ℤ) - 2 := by
          let gR := rhoZn n hn2 (rConj bR c)
          have hcyc_abs := abs_phiX_cycRedZn_rConj hn bR c
          have hdef := abs_phiX_cycRedZn_sub_le n (evalWordZn gR).length (evalWordZn gR)
            (le_refl _) (evalWordZn_isRedZn gR)
          have htri := abs_sub_le
            (phiX n (evalWordZn gR))
            (phiX n (cycRedZn n (evalWordZn gR))) 0
          simp only [sub_zero] at htri
          rw [abs_sub_comm] at hdef
          linarith
        cases m with
        | zero =>
            have hrest0 : rhoZn n hn2 (evalColored n F_rest) = 1 :=
              rhoZn_evalColored_rCount_zero hn2 F_rest (by omega)
            rw [hsplit, hrest0, mul_one]
            push_cast; linarith
        | succ m' =>
            have ih_rest := ih F_rest (by omega) (by omega)
            have hmul_def := abs_phiX_mul_HZn_sub_le n
              (rhoZn_mem_HZn hn2 (rConj bR c))
              (rhoZn_mem_HZn hn2 (evalColored n F_rest))
            rw [hsplit]
            have hsum_abs := abs_add_le
              (phiX n (evalWordZn (rhoZn n hn2 (rConj bR c))))
              (phiX n (evalWordZn (rhoZn n hn2 (evalColored n F_rest))))
            have htri2 := abs_sub_le
              (phiX n (evalWordZn (rhoZn n hn2 (rConj bR c) * rhoZn n hn2 (evalColored n F_rest))))
              (phiX n (evalWordZn (rhoZn n hn2 (rConj bR c))) +
               phiX n (evalWordZn (rhoZn n hn2 (evalColored n F_rest))))
              0
            simp only [sub_zero] at htri2
            push_cast at ih_rest ⊢
            linarith
  have h_main :
      |phiX n (cycRedZn n (evalWordZn (rhoZn n hn2 (evalColored n E))))| ≤
        (rCount E : ℤ) * (3 * (n : ℤ) - 2) := by
    rcases Nat.eq_zero_or_pos (rCount E) with hr0 | hr_pos
    · rw [hr0, rhoZn_evalColored_rCount_zero hn2 E hr0]
      have hc0 : cycRedZn n (evalWordZn (1 : Equiv.Perm (RedZn n))) = [] := rfl
      rw [hc0]; simp
    · have hun := h_unhom (rCount E) E rfl hr_pos
      let gE := rhoZn n hn2 (evalColored n E)
      have hdef := abs_phiX_cycRedZn_sub_le n (evalWordZn gE).length (evalWordZn gE)
        (le_refl _) (evalWordZn_isRedZn gE)
      have htri := abs_sub_le
        (phiX n (cycRedZn n (evalWordZn gE)))
        (phiX n (evalWordZn gE))
        0
      simp only [sub_zero] at htri
      linarith
  refine ⟨h_main, ?_⟩
  intro v hv hconj
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hmap : rhoZn n hn2 c * rhoZn n hn2 (evalColored n E) * (rhoZn n hn2 c)⁻¹ =
      rhoZn n hn2 v := by
    rw [← hc, map_mul, map_mul, map_inv]
  have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c)
    (rhoZn_mem_HZn hn2 (evalColored n E))
  have hphi_eq :
      phiX n (cycRedZn n (evalWordZn (rhoZn n hn2 (evalColored n E)))) =
        expSum 0 v * ((n : ℤ) - 2) := by
    rw [← phiX_of_isRotEqv n hrot, hmap]
    exact phiX_cycRedZn_goodPosWord hn hv
  have hle := le_abs_self (phiX n (cycRedZn n (evalWordZn (rhoZn n hn2 (evalColored n E)))))
  linarith

end AKnTwoRObstructionAndFourMul
