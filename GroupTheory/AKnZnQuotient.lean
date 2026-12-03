import AKnThreeTAnalysis

/-! Normal forms in the free product of the cyclic groups of orders n and n + 1. -/

namespace AKnZnQuotient

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj)
open TheoremBAllN
open AKnTwoTAllN
open AKnThreeTAnalysis

-- ============================================================================
-- Section 1: Closed-Form Christoffel Primitives & `k₀ = 0` Exponent Classification
-- ============================================================================

private def autXMulYInvHom : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * gy⁻¹, gy]

private def autXMulYHom : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * gy, gy]

private def autXMulYInv : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv autXMulYInvHom autXMulYHom
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXMulYInvHom, autXMulYHom, gx, gy]
      · simp [autXMulYInvHom, autXMulYHom, gx, gy])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXMulYInvHom, autXMulYHom, gx, gy]
      · simp [autXMulYInvHom, autXMulYHom, gx, gy])

private def autYLeftXInvPowHom (m : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx, (gx ^ m)⁻¹ * gy]

private def autYLeftXPowHom (m : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx, gx ^ m * gy]

private def autYLeftXInvPow (m : ℕ) : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv (autYLeftXInvPowHom m) (autYLeftXPowHom m)
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autYLeftXInvPowHom, autYLeftXPowHom, gx, gy]
      · simp [autYLeftXInvPowHom, autYLeftXPowHom, gx, gy])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autYLeftXInvPowHom, autYLeftXPowHom, gx, gy]
      · simp [autYLeftXInvPowHom, autYLeftXPowHom, gx, gy])

private def autYRightXInvPowHom (k : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx, gy * (gx ^ k)⁻¹]

private def autYRightXPowHom (k : ℕ) : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx, gy * gx ^ k]

private def autYRightXInvPow (k : ℕ) : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv (autYRightXInvPowHom k) (autYRightXPowHom k)
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autYRightXInvPowHom, autYRightXPowHom, gx, gy]
      · simp [autYRightXInvPowHom, autYRightXPowHom, gx, gy])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autYRightXInvPowHom, autYRightXPowHom, gx, gy]
      · simp [autYRightXInvPowHom, autYRightXPowHom, gx, gy])

private def autXMulYInvCubeHom : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * (gy⁻¹) ^ 3, gy]

private def autXMulYCubeHom : Word 2 →* Word 2 :=
  FreeGroup.lift ![gx * gy ^ 3, gy]

private def autXMulYInvCube : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv autXMulYInvCubeHom autXMulYCubeHom
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXMulYInvCubeHom, autXMulYCubeHom, gx, gy]
      · simp [autXMulYInvCubeHom, autXMulYCubeHom, gx, gy])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simp [autXMulYInvCubeHom, autXMulYCubeHom, gx, gy]
      · simp [autXMulYInvCubeHom, autXMulYCubeHom, gx, gy])

private theorem isPrimitive_aut (φ : Word 2 ≃* Word 2) {w : Word 2} (hw : IsPrimitive w) :
    IsPrimitive (φ w) := by
  obtain ⟨ψ, hψ⟩ := hw
  exact ⟨ψ.trans φ, by simp [MulEquiv.trans_apply, hψ]⟩

/-- Mixed-sign Christoffel family `(m, -(m + 1))` (`(x Y)^m Y`). -/
def wSlope1 (m : ℕ) : Word 2 :=
  (gx * gy⁻¹) ^ m * gy⁻¹

/-- Same-sign `1 mod 3` Christoffel family `(3k + 1, -(3k + 4))`. -/
def wSameMod1 (k : ℕ) : Word 2 :=
  wSlope1 (k + 1) * wSlope1 k * wSlope1 k

/-- Same-sign `2 mod 3` Christoffel family `(3k + 2, -(3k + 5))`. -/
def wSameMod2 (k : ℕ) : Word 2 :=
  wSlope1 (k + 1) * wSlope1 (k + 1) * wSlope1 k

theorem isPrimitive_wSlope1 (m : ℕ) : IsPrimitive (wSlope1 m) := by
  have hgyInv : IsPrimitive gy⁻¹ := isPrimitive_inv ⟨autSwapXY, by simp [autSwapXY_gx]⟩
  have h1 : IsPrimitive (autXMulYInv (autYLeftXInvPow m gy⁻¹)) :=
    isPrimitive_aut autXMulYInv (isPrimitive_aut (autYLeftXInvPow m) hgyInv)
  have heval : autXMulYInv (autYLeftXInvPow m gy⁻¹) = gy⁻¹ * (gx * gy⁻¹) ^ m := by
    simp [autYLeftXInvPow, autXMulYInv, autYLeftXInvPowHom, autXMulYInvHom, gx, gy]

  rw [heval] at h1
  have hconj := isPrimitive_conj (c := gy) h1
  have heq : gy * (gy⁻¹ * (gx * gy⁻¹) ^ m) * gy⁻¹ = wSlope1 m := by
    unfold wSlope1; group
  rwa [heq] at hconj

theorem isPrimitive_wSameMod1 (k : ℕ) : IsPrimitive (wSameMod1 k) := by
  have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
  have h1 : IsPrimitive (autXMulYInv (autYRightXInvPow k (autXMulYInvCube gx))) :=
    isPrimitive_aut autXMulYInv
      (isPrimitive_aut (autYRightXInvPow k) (isPrimitive_aut autXMulYInvCube hgx))
  have heval :
      autXMulYInv (autYRightXInvPow k (autXMulYInvCube gx)) = wSameMod1 k := by
    have hstep1 : autXMulYInvCube gx = gx * (gy⁻¹) ^ 3 := by
      simp [autXMulYInvCube, autXMulYInvCubeHom, gx, gy]
    have hstep2 : autYRightXInvPow k (gx * (gy⁻¹) ^ 3) =
        gx * (gx ^ k * gy⁻¹) ^ 3 := by
      rw [pow_three, pow_three]
      simp [autYRightXInvPow, autYRightXInvPowHom, gx, gy]
    have hstep3 : autXMulYInv (gx * (gx ^ k * gy⁻¹) ^ 3) =
        (gx * gy⁻¹) * ((gx * gy⁻¹) ^ k * gy⁻¹) ^ 3 := by
      simp [autXMulYInv, autXMulYInvHom, gx, gy]
    rw [hstep1, hstep2, hstep3]
    unfold wSameMod1 wSlope1
    rw [pow_succ' (gx * gy⁻¹) k, pow_three]
    group
  rwa [heval] at h1

theorem isPrimitive_wSameMod2 (k : ℕ) : IsPrimitive (wSameMod2 k) := by
  have hbase : IsPrimitive (wSlope1 2) := isPrimitive_wSlope1 2
  have h1 : IsPrimitive (autXMulYInv (autYRightXInvPow k (wSlope1 2))) :=
    isPrimitive_aut autXMulYInv (isPrimitive_aut (autYRightXInvPow k) hbase)
  have heval : autXMulYInv (autYRightXInvPow k (wSlope1 2)) = wSameMod2 k := by
    have hstep1 : autYRightXInvPow k (wSlope1 2) =
        (gx * (gx ^ k * gy⁻¹)) ^ 2 * (gx ^ k * gy⁻¹) := by
      unfold wSlope1
      simp [autYRightXInvPow, autYRightXInvPowHom, gx, gy]
    have hstep2 : autXMulYInv ((gx * (gx ^ k * gy⁻¹)) ^ 2 * (gx ^ k * gy⁻¹)) =
        ((gx * gy⁻¹) * ((gx * gy⁻¹) ^ k * gy⁻¹)) ^ 2 * ((gx * gy⁻¹) ^ k * gy⁻¹) := by
      simp [autXMulYInv, autXMulYInvHom, gx, gy]
    rw [hstep1, hstep2]
    unfold wSameMod2 wSlope1
    rw [pow_succ' (gx * gy⁻¹) k, pow_two]
    group
  rwa [heval] at h1

private theorem expSum_pow_local (i : Fin 2) (w : Word 2) (k : ℕ) :
    expSum i (w ^ k) = (k : ℤ) * expSum i w := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, expSum_mul, ih]; push_cast; ring

theorem expSum_wSlope1 (m : ℕ) :
    expSum 0 (wSlope1 m) = (m : ℤ) ∧ expSum 1 (wSlope1 m) = -((m : ℤ) + 1) := by
  have hx0 : expSum 0 gx = 1 := by simp [gx, expSum_of]
  have hx1 : expSum 1 gx = 0 := by simp [gx, expSum_of]
  have hy0 : expSum 0 gy = 0 := by simp [gy, expSum_of]
  have hy1 : expSum 1 gy = 1 := by simp [gy, expSum_of]
  unfold wSlope1
  simp only [expSum_mul, expSum_pow_local, expSum_inv, hx0, hx1, hy0, hy1]
  constructor <;> ring

theorem expSum_wSameMod1 (k : ℕ) :
    expSum 0 (wSameMod1 k) = 3 * (k : ℤ) + 1 ∧
    expSum 1 (wSameMod1 k) = -(3 * (k : ℤ) + 4) := by
  unfold wSameMod1
  simp only [expSum_mul, (expSum_wSlope1 _).1, (expSum_wSlope1 _).2]
  push_cast
  constructor <;> ring

theorem expSum_wSameMod2 (k : ℕ) :
    expSum 0 (wSameMod2 k) = 3 * (k : ℤ) + 2 ∧
    expSum 1 (wSameMod2 k) = -(3 * (k : ℤ) + 5) := by
  unfold wSameMod2
  simp only [expSum_mul, (expSum_wSlope1 _).1, (expSum_wSlope1 _).2]
  push_cast
  constructor <;> ring

/-- Inductive class of positive `{gx * gy⁻¹, gx * gy⁻¹ * gy⁻¹}` block words.
Every `k₀ = 0` Christoffel candidate `wSlope1 (m + 1)`, `wSameMod1 (k + 1)`, `wSameMod2 (k + 1)`
lies in `GoodPosWord`. -/
inductive GoodPosWord : Word 2 → Prop
  | b2 : GoodPosWord (gx * gy⁻¹ * gy⁻¹)
  | prependB1 {v : Word 2} : GoodPosWord v → GoodPosWord ((gx * gy⁻¹) * v)
  | mul {u v : Word 2} : GoodPosWord u → GoodPosWord v → GoodPosWord (u * v)

theorem goodPosWord_wSlope1_succ (j : ℕ) : GoodPosWord (wSlope1 (j + 1)) := by
  induction j with
  | zero =>
      have heq : wSlope1 1 = gx * gy⁻¹ * gy⁻¹ := by unfold wSlope1; simp [mul_assoc]
      rw [heq]; exact .b2
  | succ m ih =>
      have heq : wSlope1 (m + 2) = (gx * gy⁻¹) * wSlope1 (m + 1) := by
        unfold wSlope1; rw [pow_succ']; simp [mul_assoc]
      rw [heq]; exact .prependB1 ih

theorem goodPosWord_wSameMod1_succ (j : ℕ) : GoodPosWord (wSameMod1 (j + 1)) :=
  .mul (.mul (goodPosWord_wSlope1_succ (j + 1)) (goodPosWord_wSlope1_succ j))
    (goodPosWord_wSlope1_succ j)

theorem goodPosWord_wSameMod2_succ (j : ℕ) : GoodPosWord (wSameMod2 (j + 1)) :=
  .mul (.mul (goodPosWord_wSlope1_succ (j + 1)) (goodPosWord_wSlope1_succ (j + 1)))
    (goodPosWord_wSlope1_succ j)

/-- **Classification of All `k₀ = 0` Primitive Exponent Pairs (`∀ n ≥ 3`):**
Any primitive word `w : Word 2` satisfying the `k₀ = 0` (`Type13` or `Type23`) abelianization
constraints (`expSum 0 w + expSum 1 w ∈ {1, -1, 3, -3}` and
`|expSum 0 w + n * (expSum 0 w + expSum 1 w)| ≤ 2`) has either `w` or `w⁻¹` conjugate in `Word 2`
to a `GoodPosWord`. -/
theorem k0_zero_primitive_conj_goodPosWord {n : ℕ} (hn : 3 ≤ n) {w : Word 2}
    (hw : IsPrimitive w)
    (hsum : expSum 0 w + expSum 1 w = 1 ∨ expSum 0 w + expSum 1 w = -1 ∨
      expSum 0 w + expSum 1 w = 3 ∨ expSum 0 w + expSum 1 w = -3)
    (hr_le : |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| ≤ 2) :
    ∃ v : Word 2, GoodPosWord v ∧ (IsConj w v ∨ IsConj w⁻¹ v) := by
  have neg_case : ∀ u : Word 2, IsPrimitive u →
      (expSum 0 u + expSum 1 u = -1 ∨ expSum 0 u + expSum 1 u = -3) →
      |expSum 0 u + (n : ℤ) * (expSum 0 u + expSum 1 u)| ≤ 2 →
      ∃ v : Word 2, GoodPosWord v ∧ IsConj u v := by
    intro u hu husum hur
    rcases husum with hs1 | hs3
    · rw [hs1] at hur
      have habs := abs_le.mp hur
      obtain ⟨j, hj⟩ : ∃ j : ℕ, expSum 0 u = (j : ℤ) + 1 :=
        ⟨(expSum 0 u - 1).toNat, by omega⟩
      refine ⟨wSlope1 (j + 1), goodPosWord_wSlope1_succ j, ?_⟩
      apply primitive_conj_of_expSum u (wSlope1 (j + 1)) hu (isPrimitive_wSlope1 (j + 1))
      · rw [(expSum_wSlope1 (j + 1)).1]; push_cast; omega
      · rw [(expSum_wSlope1 (j + 1)).2]; push_cast; omega
    · rw [hs3] at hur
      have habs := abs_le.mp hur
      let r : ℤ := expSum 0 u - 3 * (n : ℤ)
      have hr_bounds : -2 ≤ r ∧ r ≤ 2 := by dsimp [r]; omega
      have hr_ne0 : r ≠ 0 := by
        intro hr0
        refine k0_zero_r0_t3_never_primitive n (w := u) ?_ ?_ hu
        · rw [hs3]; norm_num
        · rw [hs3]; dsimp [r] at hr0; omega
      obtain ⟨k0, rfl⟩ : ∃ k0 : ℕ, n = k0 + 2 := ⟨n - 2, by omega⟩
      have hr_cases : r = -2 ∨ r = -1 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr_cases with hr | hr | hr | hr
      · refine ⟨wSameMod1 (k0 + 1), goodPosWord_wSameMod1_succ k0, ?_⟩
        apply primitive_conj_of_expSum u _ hu (isPrimitive_wSameMod1 (k0 + 1))
        · rw [(expSum_wSameMod1 (k0 + 1)).1]; dsimp [r] at hr; push_cast at hr ⊢; omega
        · rw [(expSum_wSameMod1 (k0 + 1)).2]; dsimp [r] at hr; push_cast at hr hs3 ⊢; omega
      · refine ⟨wSameMod2 (k0 + 1), goodPosWord_wSameMod2_succ k0, ?_⟩
        apply primitive_conj_of_expSum u _ hu (isPrimitive_wSameMod2 (k0 + 1))
        · rw [(expSum_wSameMod2 (k0 + 1)).1]; dsimp [r] at hr; push_cast at hr ⊢; omega
        · rw [(expSum_wSameMod2 (k0 + 1)).2]; dsimp [r] at hr; push_cast at hr hs3 ⊢; omega
      · refine ⟨wSameMod1 (k0 + 2), goodPosWord_wSameMod1_succ (k0 + 1), ?_⟩
        apply primitive_conj_of_expSum u _ hu (isPrimitive_wSameMod1 (k0 + 2))
        · rw [(expSum_wSameMod1 (k0 + 2)).1]; dsimp [r] at hr; push_cast at hr ⊢; omega
        · rw [(expSum_wSameMod1 (k0 + 2)).2]; dsimp [r] at hr; push_cast at hr hs3 ⊢; omega
      · refine ⟨wSameMod2 (k0 + 2), goodPosWord_wSameMod2_succ (k0 + 1), ?_⟩
        apply primitive_conj_of_expSum u _ hu (isPrimitive_wSameMod2 (k0 + 2))
        · rw [(expSum_wSameMod2 (k0 + 2)).1]; dsimp [r] at hr; push_cast at hr ⊢; omega
        · rw [(expSum_wSameMod2 (k0 + 2)).2]; dsimp [r] at hr; push_cast at hr hs3 ⊢; omega
  rcases hsum with h1 | hm1 | h3 | hm3
  · obtain ⟨v, hv, hc⟩ := neg_case w⁻¹ (isPrimitive_inv hw)
      (Or.inl (by simp [expSum_inv]; omega))
      (by
        have heq : expSum 0 w⁻¹ + (n : ℤ) * (expSum 0 w⁻¹ + expSum 1 w⁻¹) =
            -(expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)) := by
          simp [expSum_inv]; ring
        rw [heq, abs_neg]; exact hr_le)
    exact ⟨v, hv, Or.inr hc⟩
  · obtain ⟨v, hv, hc⟩ := neg_case w hw (Or.inl hm1) hr_le
    exact ⟨v, hv, Or.inl hc⟩
  · obtain ⟨v, hv, hc⟩ := neg_case w⁻¹ (isPrimitive_inv hw)
      (Or.inr (by simp [expSum_inv]; omega))
      (by
        have heq : expSum 0 w⁻¹ + (n : ℤ) * (expSum 0 w⁻¹ + expSum 1 w⁻¹) =
            -(expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)) := by
          simp [expSum_inv]; ring
        rw [heq, abs_neg]; exact hr_le)
    exact ⟨v, hv, Or.inr hc⟩
  · obtain ⟨v, hv, hc⟩ := neg_case w hw (Or.inr hm3) hr_le
    exact ⟨v, hv, Or.inl hc⟩

-- ============================================================================
-- Section 2: Exact Cayley Action `rhoZn n` of `ℤ_n * ℤ_{n+1}` (`∀ n ≥ 3`)
-- ============================================================================

/-- Syllable in `ℤ_n * ℤ_{n+1}`: `(false, e)` represents `x^e` (`1 ≤ e < n`),
`(true, e)` represents `y^e` (`1 ≤ e < n + 1`). -/
abbrev SylZn := Bool × ℕ

def modLim (n : ℕ) (b : Bool) : ℕ :=
  if b then n + 1 else n

def validSyl (n : ℕ) (s : SylZn) : Bool :=
  decide (1 ≤ s.2 ∧ s.2 < modLim n s.1)

def isRedZn (n : ℕ) : List SylZn → Bool
  | [] => true
  | [s] => validSyl n s
  | s₁ :: s₂ :: rest => validSyl n s₁ && (s₁.1 != s₂.1) && isRedZn n (s₂ :: rest)

def RedZn (n : ℕ) : Type :=
  { L : List SylZn // isRedZn n L = true }

def emptyRedZn (n : ℕ) : RedZn n :=
  ⟨[], rfl⟩

def actSylList (n : ℕ) (s : SylZn) : List SylZn → List SylZn
  | [] => [s]
  | h :: t =>
      if s.1 = h.1 then
        let m := modLim n s.1
        let sum := (s.2 + h.2) % m
        if sum = 0 then t else (s.1, sum) :: t
      else
        s :: h :: t

theorem isRedZn_tail (n : ℕ) {s : SylZn} {t : List SylZn} (h : isRedZn n (s :: t) = true) :
    isRedZn n t = true := by
  rcases t with _ | ⟨s₂, rest⟩
  · rfl
  · simp only [isRedZn, Bool.and_eq_true] at h
    exact h.2

theorem isRedZn_head_valid (n : ℕ) {s : SylZn} {t : List SylZn} (h : isRedZn n (s :: t) = true) :
    validSyl n s = true := by
  rcases t with _ | ⟨s₂, rest⟩
  · exact h
  · simp only [isRedZn, Bool.and_eq_true] at h
    exact h.1.1

theorem isRedZn_actSylList (n : ℕ) {s : SylZn} (hs : validSyl n s = true)
    {L : List SylZn} (hL : isRedZn n L = true) :
    isRedZn n (actSylList n s L) = true := by
  rcases L with _ | ⟨h, t⟩
  · simpa [actSylList, isRedZn] using hs
  · simp only [actSylList]
    by_cases hb : s.1 = h.1
    · rw [if_pos hb]
      by_cases hsum0 : (s.2 + h.2) % modLim n s.1 = 0
      · rw [if_pos hsum0]
        exact isRedZn_tail n hL
      · rw [if_neg hsum0]
        have hs_val : 1 ≤ s.2 ∧ s.2 < modLim n s.1 := of_decide_eq_true hs
        have hsum_lt : (s.2 + h.2) % modLim n s.1 < modLim n s.1 := Nat.mod_lt _ (by omega)
        have hv_new : validSyl n (s.1, (s.2 + h.2) % modLim n s.1) = true := by
          simp only [validSyl, decide_eq_true_eq]
          omega
        rcases t with _ | ⟨h₂, rest⟩
        · exact hv_new
        · simp only [isRedZn, Bool.and_eq_true] at hL ⊢
          refine ⟨⟨hv_new, ?_⟩, hL.2⟩
          rw [hb]; exact hL.1.2
    · rw [if_neg hb]
      simp only [isRedZn, Bool.and_eq_true]
      have hne : (s.1 != h.1) = true := by
        cases hs1 : s.1 <;> cases hh1 : h.1 <;> simp_all
      exact ⟨⟨hs, hne⟩, hL⟩

/-- Core fusion law for two valid syllables with the **same** boolean `b`. -/
theorem actSylList_same_bool (n : ℕ) (b : Bool) {e₁ e₂ : ℕ}
    (he₁ : validSyl n (b, e₁) = true) (he₂ : validSyl n (b, e₂) = true)
    {L : List SylZn} (hL : isRedZn n L = true) :
    actSylList n (b, e₁) (actSylList n (b, e₂) L) =
      if (e₁ + e₂) % modLim n b = 0 then L
      else actSylList n (b, (e₁ + e₂) % modLim n b) L := by
  let m := modLim n b
  have hv₁ : 1 ≤ e₁ ∧ e₁ < m := of_decide_eq_true he₁
  have hv₂ : 1 ≤ e₂ ∧ e₂ < m := of_decide_eq_true he₂
  rcases L with _ | ⟨⟨bh, eh⟩, t⟩
  · simp only [actSylList, if_true]
  · by_cases hbh : b = bh
    · subst hbh
      have hvh : 1 ≤ eh ∧ eh < m := of_decide_eq_true (isRedZn_head_valid n hL)
      have ht_head : ∀ x tl, t = x :: tl → b ≠ x.1 := by
        intro x tl htx
        subst htx
        simp only [isRedZn, Bool.and_eq_true, bne_iff_ne] at hL
        exact hL.1.2
      have hmod_assoc : (e₁ + (e₂ + eh) % m) % m = ((e₁ + e₂) % m + eh) % m := by
        calc (e₁ + (e₂ + eh) % m) % m
            = (e₁ % m + (e₂ + eh) % m) % m := by rw [Nat.mod_eq_of_lt hv₁.2]
          _ = (e₁ + (e₂ + eh)) % m := (Nat.add_mod e₁ (e₂ + eh) m).symm
          _ = ((e₁ + e₂) + eh) % m := by rw [Nat.add_assoc]
          _ = ((e₁ + e₂) % m + eh % m) % m := Nat.add_mod (e₁ + e₂) eh m
          _ = ((e₁ + e₂) % m + eh) % m := by rw [Nat.mod_eq_of_lt hvh.2]
      have hlhs1 : actSylList n (b, e₂) ((b, eh) :: t) =
          if (e₂ + eh) % m = 0 then t else (b, (e₂ + eh) % m) :: t := by
        simp [actSylList, m]
      rw [hlhs1]
      by_cases hs2 : (e₂ + eh) % m = 0
      · rw [if_pos hs2]
        have hact_t : actSylList n (b, e₁) t = (b, e₁) :: t := by
          rcases t with _ | ⟨x, tl⟩
          · rfl
          · simp [actSylList, ht_head x tl rfl]
        rw [hact_t]
        have he2_eh : e₂ + eh = m := by
          have hlt : e₂ + eh < 2 * m := by omega
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hs2
          rcases q with _ | _ | q' <;> nlinarith
        by_cases hs12 : (e₁ + e₂) % m = 0
        · rw [if_pos hs12]
          have he1_e2 : e₁ + e₂ = m := by
            have hlt : e₁ + e₂ < 2 * m := by omega
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hs12
            rcases q with _ | _ | q' <;> nlinarith
          have heq : e₁ = eh := by omega
          rw [heq]
        · rw [if_neg hs12]
          have hrem : ((e₁ + e₂) % m + eh) % m = e₁ := by
            rw [← hmod_assoc, hs2, Nat.add_zero, Nat.mod_eq_of_lt hv₁.2]
          have hne0 : ((e₁ + e₂) % modLim n b + eh) % modLim n b ≠ 0 := by
            change ((e₁ + e₂) % m + eh) % m ≠ 0
            rw [hrem]; omega
          simp only [actSylList, if_true]
          rw [if_neg hne0]
          change (b, e₁) :: t = (b, ((e₁ + e₂) % m + eh) % m) :: t
          rw [hrem]
      · rw [if_neg hs2]
        simp only [actSylList, if_true]
        change (if (e₁ + (e₂ + eh) % m) % m = 0 then t
            else (b, (e₁ + (e₂ + eh) % m) % m) :: t) =
          if (e₁ + e₂) % m = 0 then (b, eh) :: t
          else (if ((e₁ + e₂) % m + eh) % m = 0 then t
            else (b, ((e₁ + e₂) % m + eh) % m) :: t)
        rw [hmod_assoc]
        by_cases hs12 : (e₁ + e₂) % m = 0
        · rw [if_pos hs12, hs12, Nat.zero_add, Nat.mod_eq_of_lt hvh.2, if_neg (by omega)]
        · rw [if_neg hs12]
    · simp [actSylList, hbh]

def invSylZn (n : ℕ) (s : SylZn) : SylZn :=
  (s.1, modLim n s.1 - s.2)

theorem validSyl_invSylZn (n : ℕ) {s : SylZn} (hs : validSyl n s = true) :
    validSyl n (invSylZn n s) = true := by
  rcases s with ⟨b, e⟩
  have hv : 1 ≤ e ∧ e < modLim n b := of_decide_eq_true hs
  simp only [invSylZn, validSyl, decide_eq_true_eq]
  omega

theorem invSylZn_involutive (n : ℕ) {s : SylZn} (hs : validSyl n s = true) :
    invSylZn n (invSylZn n s) = s := by
  rcases s with ⟨b, e⟩
  have hv : 1 ≤ e ∧ e < modLim n b := of_decide_eq_true hs
  unfold invSylZn
  dsimp only
  ext <;> [rfl; omega]

def sylPermZn (n : ℕ) (s : SylZn) (hs : validSyl n s = true) : Equiv.Perm (RedZn n) where
  toFun u := ⟨actSylList n s u.1, isRedZn_actSylList n hs u.2⟩
  invFun u := ⟨actSylList n (invSylZn n s) u.1, isRedZn_actSylList n (validSyl_invSylZn n hs) u.2⟩
  left_inv u := by
    apply Subtype.ext
    rcases s with ⟨b, e⟩
    have hv : 1 ≤ e ∧ e < modLim n b := of_decide_eq_true hs
    have hsum : ((modLim n b - e) + e) % modLim n b = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    change actSylList n (b, modLim n b - e) (actSylList n (b, e) u.1) = u.1
    rw [actSylList_same_bool n b (validSyl_invSylZn n hs) hs u.2, if_pos hsum]
  right_inv u := by
    apply Subtype.ext
    rcases s with ⟨b, e⟩
    have hv : 1 ≤ e ∧ e < modLim n b := of_decide_eq_true hs
    have hsum : (e + (modLim n b - e)) % modLim n b = 0 := by
      rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]
    change actSylList n (b, e) (actSylList n (b, modLim n b - e) u.1) = u.1
    rw [actSylList_same_bool n b hs (validSyl_invSylZn n hs) u.2, if_pos hsum]

theorem sylPermZn_inv (n : ℕ) (s : SylZn) (hs : validSyl n s = true) :
    (sylPermZn n s hs)⁻¹ = sylPermZn n (invSylZn n s) (validSyl_invSylZn n hs) := by
  ext u; rfl

theorem sylPermZn_mul_same_bool (n : ℕ) (b : Bool) {e₁ e₂ : ℕ}
    (he₁ : validSyl n (b, e₁) = true) (he₂ : validSyl n (b, e₂) = true) :
    (if h0 : (e₁ + e₂) % modLim n b = 0 then
      sylPermZn n (b, e₁) he₁ * sylPermZn n (b, e₂) he₂ = 1
     else
      have he12 : validSyl n (b, (e₁ + e₂) % modLim n b) = true := by
        have hv₁ : 1 ≤ e₁ ∧ e₁ < modLim n b := of_decide_eq_true he₁
        have hlt : (e₁ + e₂) % modLim n b < modLim n b := Nat.mod_lt _ (by omega)
        simp only [validSyl, decide_eq_true_eq]; omega
      sylPermZn n (b, e₁) he₁ * sylPermZn n (b, e₂) he₂ =
        sylPermZn n (b, (e₁ + e₂) % modLim n b) he12) := by
  split_ifs with h0
  · ext u : 1
    apply Subtype.ext
    change actSylList n (b, e₁) (actSylList n (b, e₂) u.1) = u.1
    rw [actSylList_same_bool n b he₁ he₂ u.2, if_pos h0]
  · ext u : 1
    apply Subtype.ext
    change actSylList n (b, e₁) (actSylList n (b, e₂) u.1) =
      actSylList n (b, (e₁ + e₂) % modLim n b) u.1
    rw [actSylList_same_bool n b he₁ he₂ u.2, if_neg h0]

theorem validSyl_unit_x {n : ℕ} (hn : 2 ≤ n) : validSyl n (false, 1) = true := by
  simp only [validSyl, modLim, Bool.false_eq_true, if_false, decide_eq_true_eq]; omega

theorem validSyl_unit_y {n : ℕ} (hn : 1 ≤ n) : validSyl n (true, 1) = true := by
  simp only [validSyl, modLim, if_true, decide_eq_true_eq]; omega

def permXZn (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (RedZn n) :=
  sylPermZn n (false, 1) (validSyl_unit_x hn)

def permYZn (n : ℕ) (hn : 2 ≤ n) : Equiv.Perm (RedZn n) :=
  sylPermZn n (true, 1) (validSyl_unit_y (by omega))

private theorem sylPermZn_pow_unit (n : ℕ) (b : Bool) (h1 : validSyl n (b, 1) = true) :
    ∀ k : ℕ, 1 ≤ k → k < modLim n b →
      ∃ hk : validSyl n (b, k) = true,
        (sylPermZn n (b, 1) h1) ^ k = sylPermZn n (b, k) hk
  | 0, hk1, _ => absurd hk1 (by decide)
  | 1, _, _ => ⟨h1, pow_one _⟩
  | k + 2, _, hk_lt => by
      obtain ⟨hk1, ih⟩ := sylPermZn_pow_unit n b h1 (k + 1) (by omega) (by omega)
      have hk2 : validSyl n (b, k + 2) = true := by
        simp only [validSyl, decide_eq_true_eq]; omega
      refine ⟨hk2, ?_⟩
      rw [pow_succ', ih]
      have hmod : (1 + (k + 1)) % modLim n b = k + 2 := by
        rw [show 1 + (k + 1) = k + 2 by omega]
        exact Nat.mod_eq_of_lt hk_lt
      have hne0 : (1 + (k + 1)) % modLim n b ≠ 0 := by omega
      have hmul := sylPermZn_mul_same_bool n b h1 hk1
      rw [dif_neg hne0] at hmul
      rw [hmul]
      ext u : 1
      apply Subtype.ext
      change actSylList n (b, (1 + (k + 1)) % modLim n b) u.1 = actSylList n (b, k + 2) u.1
      rw [hmod]

theorem sylPermZn_pow_modLim_eq_one (n : ℕ) (b : Bool)
    (hm : 2 ≤ modLim n b) (h1 : validSyl n (b, 1) = true) :
    (sylPermZn n (b, 1) h1) ^ (modLim n b) = 1 := by
  have hm_eq : modLim n b = (modLim n b - 1) + 1 := by omega
  conv_lhs => rw [hm_eq]
  rw [pow_succ']
  obtain ⟨hpred, hpow⟩ := sylPermZn_pow_unit n b h1 (modLim n b - 1) (by omega) (by omega)
  rw [hpow]
  have h0 : (1 + (modLim n b - 1)) % modLim n b = 0 := by
    rw [show 1 + (modLim n b - 1) = modLim n b by omega, Nat.mod_self]
  have hmul := sylPermZn_mul_same_bool n b h1 hpred
  rwa [dif_pos h0] at hmul

theorem permXZn_pow_n {n : ℕ} (hn : 2 ≤ n) : (permXZn n hn) ^ n = 1 :=
  sylPermZn_pow_modLim_eq_one n false (by simp [modLim]; omega) (validSyl_unit_x hn)

theorem permYZn_pow_succ_n {n : ℕ} (hn : 2 ≤ n) : (permYZn n hn) ^ (n + 1) = 1 :=
  sylPermZn_pow_modLim_eq_one n true (by simp [modLim]; omega) (validSyl_unit_y (by omega))

/-- Canonical homomorphism `F₂ → ℤ_n * ℤ_{n+1}` killing `TnWord n = x^n Y^{n+1}`. -/
def rhoZn (n : ℕ) (hn : 2 ≤ n) : Word 2 →* Equiv.Perm (RedZn n) :=
  FreeGroup.lift ![permXZn n hn, permYZn n hn]

@[simp] theorem rhoZn_gx {n : ℕ} (hn : 2 ≤ n) : rhoZn n hn gx = permXZn n hn := by
  simp [rhoZn, gx]

@[simp] theorem rhoZn_gy {n : ℕ} (hn : 2 ≤ n) : rhoZn n hn gy = permYZn n hn := by
  simp [rhoZn, gy]

theorem rhoZn_TnWord {n : ℕ} (hn : 2 ≤ n) : rhoZn n hn (TnWord n) = 1 := by
  unfold TnWord
  rw [map_mul, map_pow, map_pow, map_inv, rhoZn_gx, rhoZn_gy,
    inv_pow, permXZn_pow_n hn, permYZn_pow_succ_n hn, inv_one, mul_one]

theorem rhoZn_evalColored_rCount_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ E : ColoredExpr, rCount E = 0 → rhoZn n hn (evalColored n E) = 1
  | [], _ => by simp [evalColored]
  | f :: fs, hr => by
      rcases hT : f.isT
      · simp [rCount, hT] at hr
      · have hr' : rCount fs = 0 := by simpa [rCount, hT] using hr
        rw [evalColored, map_mul, rhoZn_evalColored_rCount_zero hn fs hr', mul_one]
        unfold evalFactor baseRelator
        rw [if_pos hT]
        cases f.pos <;> simp [map_mul, map_inv, rhoZn_TnWord hn]

-- ============================================================================
-- Section 3a: `evalSylZn`, `cycRedZn`, Conjugation Invariance & `GoodPosWord`
-- ============================================================================

def sylPermTotal (n : ℕ) (s : SylZn) : Equiv.Perm (RedZn n) :=
  if hs : validSyl n s = true then sylPermZn n s hs else 1

theorem sylPermTotal_valid (n : ℕ) {s : SylZn} (hs : validSyl n s = true) :
    sylPermTotal n s = sylPermZn n s hs := by
  simp [sylPermTotal, hs]

theorem validSyl_invSylZn_iff {n : ℕ} (hn : 1 ≤ n) (s : SylZn) :
    validSyl n (invSylZn n s) = validSyl n s := by
  rcases s with ⟨b, e⟩
  have hm : 1 ≤ modLim n b := by cases b; exact hn; exact Nat.le_add_left 1 n
  simp only [invSylZn, validSyl]
  by_cases hv : 1 ≤ e ∧ e < modLim n b
  · rw [decide_eq_true hv]
    exact decide_eq_true ⟨by omega, by omega⟩
  · rw [decide_eq_false hv]
    exact decide_eq_false (by omega)

theorem sylPermTotal_inv {n : ℕ} (hn : 1 ≤ n) (s : SylZn) :
    (sylPermTotal n s)⁻¹ = sylPermTotal n (invSylZn n s) := by
  by_cases hs : validSyl n s = true
  · have hinv : validSyl n (invSylZn n s) = true := validSyl_invSylZn n hs
    rw [sylPermTotal_valid n hs, sylPermTotal_valid n hinv, sylPermZn_inv]
  · have hs_f : validSyl n s = false := Bool.eq_false_iff.mpr hs
    have hinv_f : validSyl n (invSylZn n s) = false := by
      rw [validSyl_invSylZn_iff hn, hs_f]
    simp [sylPermTotal, hs, hinv_f]

def evalSylZn (n : ℕ) : List SylZn → Equiv.Perm (RedZn n)
  | [] => 1
  | s :: tl => sylPermTotal n s * evalSylZn n tl

theorem evalSylZn_append (n : ℕ) (A B : List SylZn) :
    evalSylZn n (A ++ B) = evalSylZn n A * evalSylZn n B := by
  induction A with
  | nil => simp [evalSylZn]
  | cons s tl ih => simp [evalSylZn, ih, mul_assoc]

def revInvZn (n : ℕ) (L : List SylZn) : List SylZn :=
  (L.map (invSylZn n)).reverse

theorem evalSylZn_revInvZn {n : ℕ} (hn : 1 ≤ n) (L : List SylZn) :
    evalSylZn n (revInvZn n L) = (evalSylZn n L)⁻¹ := by
  induction L with
  | nil => simp [revInvZn, evalSylZn]
  | cons s tl ih =>
      unfold revInvZn at ih ⊢
      rw [List.map_cons, List.reverse_cons, evalSylZn_append]
      simp only [evalSylZn, mul_one, ih, sylPermTotal_inv hn, mul_inv_rev]

def HZn (n : ℕ) : Subgroup (Equiv.Perm (RedZn n)) :=
  Subgroup.closure (Set.range (sylPermTotal n))

theorem sylPermTotal_mem_HZn (n : ℕ) (s : SylZn) :
    sylPermTotal n s ∈ HZn n :=
  Subgroup.subset_closure ⟨s, rfl⟩

theorem evalSylZn_mem_HZn (n : ℕ) (L : List SylZn) :
    evalSylZn n L ∈ HZn n := by
  induction L with
  | nil => exact (HZn n).one_mem
  | cons s tl ih => exact (HZn n).mul_mem (sylPermTotal_mem_HZn n s) ih

theorem rhoZn_mem_HZn {n : ℕ} (hn : 2 ≤ n) (w : Word 2) :
    rhoZn n hn w ∈ HZn n := by
  refine @Quot.ind _ _ (fun z => rhoZn n hn z ∈ HZn n) (fun L => ?_) w
  change rhoZn n hn (FreeGroup.mk L) ∈ HZn n
  induction L with
  | nil =>
      have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
      rw [h1, map_one]; exact (HZn n).one_mem
  | cons a as ih =>
      have hcons : FreeGroup.mk (a :: as) = FreeGroup.mk [a] * FreeGroup.mk as := by
        rw [FreeGroup.mul_mk]; rfl
      rw [hcons, map_mul]
      refine (HZn n).mul_mem ?_ ih
      rcases a with ⟨j, b⟩
      fin_cases j <;> cases b
      · change (rhoZn n hn gx)⁻¹ ∈ HZn n
        rw [rhoZn_gx, permXZn, ← sylPermTotal_valid n (validSyl_unit_x hn)]
        exact (HZn n).inv_mem (sylPermTotal_mem_HZn n _)
      · change rhoZn n hn gx ∈ HZn n
        rw [rhoZn_gx, permXZn, ← sylPermTotal_valid n (validSyl_unit_x hn)]
        exact sylPermTotal_mem_HZn n _
      · change (rhoZn n hn gy)⁻¹ ∈ HZn n
        rw [rhoZn_gy, permYZn, ← sylPermTotal_valid n (validSyl_unit_y (by omega))]
        exact (HZn n).inv_mem (sylPermTotal_mem_HZn n _)
      · change rhoZn n hn gy ∈ HZn n
        rw [rhoZn_gy, permYZn, ← sylPermTotal_valid n (validSyl_unit_y (by omega))]
        exact sylPermTotal_mem_HZn n _

def evalWordZn {n : ℕ} (g : Equiv.Perm (RedZn n)) : List SylZn :=
  (g (emptyRedZn n)).1

theorem evalWordZn_isRedZn {n : ℕ} (g : Equiv.Perm (RedZn n)) :
    isRedZn n (evalWordZn g) = true :=
  (g (emptyRedZn n)).2

theorem evalWordZn_evalSylZn (n : ℕ) {L : List SylZn} (hL : isRedZn n L = true) :
    evalWordZn (evalSylZn n L) = L := by
  induction L with
  | nil => rfl
  | cons s tl ih =>
      have hs : validSyl n s = true := isRedZn_head_valid n hL
      have htl : isRedZn n tl = true := isRedZn_tail n hL
      have hrec := ih htl
      unfold evalWordZn at hrec ⊢
      simp only [evalSylZn, sylPermTotal_valid n hs]
      change actSylList n s (evalSylZn n tl (emptyRedZn n)).1 = s :: tl
      rw [hrec]
      rcases tl with _ | ⟨s₂, rest⟩
      · rfl
      · simp only [isRedZn, Bool.and_eq_true, bne_iff_ne] at hL
        simp [actSylList, hL.1.2]

theorem evalSylZn_actSylList (n : ℕ) {s : SylZn} (hs : validSyl n s = true)
    {L : List SylZn} (hL : isRedZn n L = true) :
    evalSylZn n (actSylList n s L) = sylPermTotal n s * evalSylZn n L := by
  rcases L with _ | ⟨h, t⟩
  · simp [actSylList, evalSylZn]
  · have hh : validSyl n h = true := isRedZn_head_valid n hL
    simp only [actSylList]
    by_cases hb : s.1 = h.1
    · rw [if_pos hb]
      rcases s with ⟨bs, es⟩
      rcases h with ⟨bh, eh⟩
      dsimp only at hb
      subst hb
      have hmul := sylPermZn_mul_same_bool n bs hs hh
      by_cases hsum0 : (es + eh) % modLim n bs = 0
      · rw [if_pos hsum0]
        rw [dif_pos hsum0] at hmul
        simp only [evalSylZn, sylPermTotal_valid n hs, sylPermTotal_valid n hh,
          ← mul_assoc, hmul, one_mul]
      · rw [if_neg hsum0]
        rw [dif_neg hsum0] at hmul
        have hv_sum : validSyl n (bs, (es + eh) % modLim n bs) = true := by
          have hvs : 1 ≤ es ∧ es < modLim n bs := of_decide_eq_true hs
          have hlt : (es + eh) % modLim n bs < modLim n bs := Nat.mod_lt _ (by omega)
          simp only [validSyl, decide_eq_true_eq]; omega
        simp only [evalSylZn, sylPermTotal_valid n hs, sylPermTotal_valid n hh,
          sylPermTotal_valid n hv_sum, ← mul_assoc, hmul]
    · rw [if_neg hb]
      simp [evalSylZn]

private theorem evalSylZn_apply_HZn (n : ℕ) {u : Equiv.Perm (RedZn n)} (hu : u ∈ HZn n) :
    ∀ x : RedZn n, evalSylZn n (u x).1 = u * evalSylZn n x.1 := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · intro g hg x
    obtain ⟨s, rfl⟩ := hg
    by_cases hs : validSyl n s = true
    · rw [sylPermTotal_valid n hs]
      change evalSylZn n (actSylList n s x.1) = sylPermZn n s hs * evalSylZn n x.1
      rw [evalSylZn_actSylList n hs x.2, sylPermTotal_valid n hs]
    · simp [sylPermTotal, hs]
  · intro x; simp
  · intro g1 g2 _ _ ih1 ih2 x
    change evalSylZn n (g1 (g2 x)).1 = (g1 * g2) * evalSylZn n x.1
    rw [ih1 (g2 x), ih2 x, mul_assoc]
  · intro g _ ih x
    have h1 := ih (g⁻¹ x)
    have hgg : g (g⁻¹ x) = x := by change (g * g⁻¹) x = x; rw [mul_inv_cancel]; rfl
    rw [hgg] at h1
    calc evalSylZn n (g⁻¹ x).1 = g⁻¹ * (g * evalSylZn n (g⁻¹ x).1) := by group
      _ = g⁻¹ * evalSylZn n x.1 := by rw [← h1]

theorem evalSylZn_evalWordZn (n : ℕ) {u : Equiv.Perm (RedZn n)} (hu : u ∈ HZn n) :
    evalSylZn n (evalWordZn u) = u := by
  simpa [evalWordZn, emptyRedZn, evalSylZn] using evalSylZn_apply_HZn n hu (emptyRedZn n)

/-- One cyclic reduction step in `ℤ_n * ℤ_{n+1}`. -/
def cycStepZn (n : ℕ) : List SylZn → Option (List SylZn)
  | [] => none
  | [_] => none
  | s₁ :: s₂ :: tl =>
      let last := (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)
      let mid  := (s₂ :: tl).dropLast
      if s₁.1 = last.1 then
        let sum := (last.2 + s₁.2) % modLim n s₁.1
        if sum = 0 then some mid else some ((s₁.1, sum) :: mid)
      else
        none

def cycRedZnAux (n : ℕ) : ℕ → List SylZn → List SylZn
  | 0, L => L
  | fuel + 1, L =>
      match cycStepZn n L with
      | none => L
      | some L' => cycRedZnAux n fuel L'

def cycRedZn (n : ℕ) (L : List SylZn) : List SylZn :=
  cycRedZnAux n L.length L

theorem cycStepZn_snoc (n : ℕ) (s₁ last : SylZn) (mid : List SylZn) :
    cycStepZn n (s₁ :: (mid ++ [last])) =
      if s₁.1 = last.1 then
        let sum := (last.2 + s₁.2) % modLim n s₁.1
        if sum = 0 then some mid else some ((s₁.1, sum) :: mid)
      else
        none := by
  rcases mid with _ | ⟨m₀, mtl⟩
  · simp [cycStepZn]
  · simp only [List.cons_append, cycStepZn]
    have hne : m₀ :: (mtl ++ [last]) ≠ [] := List.cons_ne_nil _ _
    have hlast : (m₀ :: (mtl ++ [last])).getLast hne = last := by
      simp
    have hdrop : (m₀ :: (mtl ++ [last])).dropLast = m₀ :: mtl := by
      have h1 : m₀ :: (mtl ++ [last]) = (m₀ :: mtl) ++ [last] := rfl
      rw [h1, List.dropLast_concat]
    rw [hlast, hdrop]

theorem cycStepZn_length_lt (n : ℕ) {L L' : List SylZn} (h : cycStepZn n L = some L') :
    L'.length < L.length := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · cases h
  · cases h
  · have hsplit : s₂ :: tl = (s₂ :: tl).dropLast ++ [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] :=
      (List.dropLast_append_getLast (List.cons_ne_nil s₂ tl)).symm
    rw [hsplit, cycStepZn_snoc] at h
    let mid := (s₂ :: tl).dropLast
    let last := (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)
    change (if s₁.1 = last.1 then
        if (last.2 + s₁.2) % modLim n s₁.1 = 0 then some mid
        else some ((s₁.1, (last.2 + s₁.2) % modLim n s₁.1) :: mid)
      else none) = some L' at h
    have hlen_eq : (s₁ :: s₂ :: tl).length = mid.length + 2 := by
      have hc := congrArg List.length hsplit
      simp only [List.length_cons, List.length_append, List.length_nil] at hc ⊢
      dsimp [mid]; omega
    rw [hlen_eq]
    split_ifs at h with hb h0
    · have heq := Option.some.inj h; rw [← heq]; omega
    · have heq := Option.some.inj h; rw [← heq]; simp

private theorem cycRedZnAux_eq_cycRedZn (n : ℕ) :
    ∀ (fuel : ℕ) (L : List SylZn), L.length ≤ fuel → cycRedZnAux n fuel L = cycRedZn n L
  | 0, L, hle => by
      have h0 : L.length = 0 := by omega
      unfold cycRedZn; rw [h0]
  | fuel + 1, L, hle => by
      unfold cycRedZn
      rcases hlen : L.length with _ | m
      · have hnil : L = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil; rfl
      · simp only [cycRedZnAux]
        cases hst : cycStepZn n L with
        | none => rfl
        | some L' =>
            have hlt := cycStepZn_length_lt n hst
            rw [hlen] at hlt
            dsimp only
            rw [cycRedZnAux_eq_cycRedZn n fuel L' (by omega),
                cycRedZnAux_eq_cycRedZn n m L' (by omega)]

theorem cycRedZn_step_some (n : ℕ) {L L' : List SylZn} (h : cycStepZn n L = some L') :
    cycRedZn n L = cycRedZn n L' := by
  have hlt := cycStepZn_length_lt n h
  rcases hlen : L.length with _ | m
  · rw [hlen] at hlt; omega
  · unfold cycRedZn
    rw [hlen, cycRedZnAux, h]
    exact cycRedZnAux_eq_cycRedZn n m L' (by omega)

theorem cycRedZn_step_none (n : ℕ) {L : List SylZn} (h : cycStepZn n L = none) :
    cycRedZn n L = L := by
  unfold cycRedZn
  rcases L.length with _ | m
  · rfl
  · simp [cycRedZnAux, h]

/-- Syllable-shape obstruction predicate in `ℤ_n * ℤ_{n+1}`:
returns `true` iff some `x`-syllable is not `x^{+1}` or some `y`-syllable is outside `{y^{-1}, y^{-2}}`. -/
def badSylPred (n : ℕ) (s : SylZn) : Bool :=
  if s.1 then decide (s.2 ≠ n ∧ s.2 ≠ n - 1) else decide (s.2 ≠ 1)

def hasBadSyl (n : ℕ) (L : List SylZn) : Bool :=
  L.any (badSylPred n)

theorem hasBadSyl_append (n : ℕ) (A B : List SylZn) :
    hasBadSyl n (A ++ B) = (hasBadSyl n A || hasBadSyl n B) :=
  List.any_append

theorem hasBadSyl_of_isRotEqv (n : ℕ) {u v : List SylZn} (h : IsRotEqv u v) :
    hasBadSyl n u = hasBadSyl n v := by
  induction h with
  | rel _ _ hr =>
      obtain ⟨p, s, rfl, rfl⟩ := hr
      rw [hasBadSyl_append, hasBadSyl_append, Bool.or_comm]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem hasBadSyl_true_of_infix (n : ℕ) (pre mid suf : List SylZn)
    (hmid : hasBadSyl n mid = true) :
    hasBadSyl n (pre ++ mid ++ suf) = true := by
  rw [hasBadSyl_append, hasBadSyl_append, hmid]
  simp

-- ============================================================================
-- Section 3b: Conjugation Invariance of `cycRedZn` & `GoodPosWord` Invariant
-- ============================================================================

theorem isRedZn_append_iff (n : ℕ) :
    ∀ (A B : List SylZn),
      isRedZn n (A ++ B) =
        (isRedZn n A && isRedZn n B &&
          match A.getLast?, B.head? with
          | some a, some b => a.1 != b.1
          | _, _ => true)
  | [], B => by simp [isRedZn]
  | [a], [] => by simp [isRedZn]
  | [a], b :: bs => by
      simp only [List.singleton_append, isRedZn, List.getLast?_singleton, List.head?_cons]
      cases validSyl n a <;> cases isRedZn n (b :: bs) <;> cases (a.1 != b.1) <;> rfl
  | a₁ :: a₂ :: as, B => by
      have ih := isRedZn_append_iff n (a₂ :: as) B
      have hlast : (a₁ :: a₂ :: as).getLast? = (a₂ :: as).getLast? := by simp
      have hcons : (a₁ :: a₂ :: as) ++ B = a₁ :: (a₂ :: (as ++ B)) := rfl
      have hcons2 : (a₂ :: as) ++ B = a₂ :: (as ++ B) := rfl
      rw [hcons, isRedZn, ← hcons2, ih, isRedZn, hlast]
      cases validSyl n a₁ <;> cases (a₁.1 != a₂.1) <;> simp [Bool.and_assoc]

theorem isRedZn_singleton_iff (n : ℕ) (s : SylZn) :
    isRedZn n [s] = validSyl n s := rfl

theorem sylPermTotal_mul_same_bool (n : ℕ) (b : Bool) {e₁ e₂ : ℕ}
    (he₁ : validSyl n (b, e₁) = true) (he₂ : validSyl n (b, e₂) = true) :
    sylPermTotal n (b, e₁) * sylPermTotal n (b, e₂) =
      if (e₁ + e₂) % modLim n b = 0 then 1
      else sylPermTotal n (b, (e₁ + e₂) % modLim n b) := by
  rw [sylPermTotal_valid n he₁, sylPermTotal_valid n he₂]
  have hmul := sylPermZn_mul_same_bool n b he₁ he₂
  by_cases h0 : (e₁ + e₂) % modLim n b = 0
  · rw [if_pos h0]; rw [dif_pos h0] at hmul; exact hmul
  · rw [if_neg h0]; rw [dif_neg h0] at hmul
    have hv : validSyl n (b, (e₁ + e₂) % modLim n b) = true := by
      have hv₁ : 1 ≤ e₁ ∧ e₁ < modLim n b := of_decide_eq_true he₁
      have hlt : (e₁ + e₂) % modLim n b < modLim n b := Nat.mod_lt _ (by omega)
      simp only [validSyl, decide_eq_true_eq]; omega
    rw [sylPermTotal_valid n hv]; exact hmul

theorem cycStepZn_sound {n : ℕ} {L L' : List SylZn}
    (hL : isRedZn n L = true) (hst : cycStepZn n L = some L') :
    ∃ last : SylZn,
      validSyl n last = true ∧
      last.1 = (L.headD (false, 0)).1 ∧
      isRedZn n L' = true ∧
      evalSylZn n L = (sylPermTotal n last)⁻¹ * evalSylZn n L' * sylPermTotal n last := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · cases hst
  · cases hst
  · have hsplit : s₂ :: tl = (s₂ :: tl).dropLast ++ [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] :=
      (List.dropLast_append_getLast (List.cons_ne_nil s₂ tl)).symm
    let mid := (s₂ :: tl).dropLast
    let last := (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)
    have hL_eq : s₁ :: s₂ :: tl = [s₁] ++ mid ++ [last] := by
      change s₁ :: (s₂ :: tl) = s₁ :: (mid ++ [last])
      rw [← hsplit]
    rw [hL_eq] at hL hst
    have hst' : cycStepZn n (s₁ :: (mid ++ [last])) = some L' := hst
    rw [cycStepZn_snoc] at hst'
    change (if s₁.1 = last.1 then
        if (last.2 + s₁.2) % modLim n s₁.1 = 0 then some mid
        else some ((s₁.1, (last.2 + s₁.2) % modLim n s₁.1) :: mid)
      else none) = some L' at hst'
    split_ifs at hst' with hb hsum0
    · have hL' : mid = L' := Option.some.inj hst'
      subst hL'
      have hs1_val : validSyl n s₁ = true := by
        rw [List.append_assoc, isRedZn_append_iff] at hL
        simp only [Bool.and_eq_true] at hL; exact hL.1.1
      have hmid_last : isRedZn n (mid ++ [last]) = true := by
        rw [List.append_assoc, isRedZn_append_iff] at hL
        simp only [Bool.and_eq_true] at hL; exact hL.1.2
      have hmid_red : isRedZn n mid = true := by
        rw [isRedZn_append_iff] at hmid_last
        simp only [Bool.and_eq_true] at hmid_last; exact hmid_last.1.1
      have hlast_val : validSyl n last = true := by
        rw [isRedZn_append_iff] at hmid_last
        simp only [Bool.and_eq_true] at hmid_last; exact hmid_last.1.2
      refine ⟨last, hlast_val, hb.symm, hmid_red, ?_⟩
      rcases s₁ with ⟨b₁, e₁⟩
      rcases last with ⟨b₂, e₂⟩
      dsimp only at hb; subst hb
      have hmul := sylPermTotal_mul_same_bool n b₁ hlast_val hs1_val
      rw [if_pos hsum0] at hmul
      rw [hL_eq, evalSylZn_append, evalSylZn_append]
      simp only [evalSylZn, mul_one]
      calc sylPermTotal n (b₁, e₁) * evalSylZn n mid * sylPermTotal n (b₁, e₂)
          = (sylPermTotal n (b₁, e₂))⁻¹ * (sylPermTotal n (b₁, e₂) * sylPermTotal n (b₁, e₁)) *
              evalSylZn n mid * sylPermTotal n (b₁, e₂) := by group
        _ = (sylPermTotal n (b₁, e₂))⁻¹ * evalSylZn n mid * sylPermTotal n (b₁, e₂) := by
              rw [hmul, mul_one]
    · have hL' : (s₁.1, (last.2 + s₁.2) % modLim n s₁.1) :: mid = L' := Option.some.inj hst'
      subst hL'
      have hs1_val : validSyl n s₁ = true := by
        rw [List.append_assoc, isRedZn_append_iff] at hL
        simp only [Bool.and_eq_true] at hL; exact hL.1.1
      have hmid_last : isRedZn n (mid ++ [last]) = true := by
        rw [List.append_assoc, isRedZn_append_iff] at hL
        simp only [Bool.and_eq_true] at hL; exact hL.1.2
      have hmid_red : isRedZn n mid = true := by
        rw [isRedZn_append_iff] at hmid_last
        simp only [Bool.and_eq_true] at hmid_last; exact hmid_last.1.1
      have hlast_val : validSyl n last = true := by
        rw [isRedZn_append_iff] at hmid_last
        simp only [Bool.and_eq_true] at hmid_last; exact hmid_last.1.2
      have hmid_ne : mid ≠ [] := by
        intro hnil
        rw [hnil] at hL
        simp only [List.singleton_append, isRedZn, hb, bne_self_eq_false,
          Bool.and_false, Bool.false_and] at hL
        cases hL
      rcases hmid_eq : mid with _ | ⟨m₀, mtl⟩
      · exact absurd hmid_eq hmid_ne
      · rw [hmid_eq] at hL hmid_red hL_eq
        have hs1_ne_m0 : (s₁.1 != m₀.1) = true := by
          change isRedZn n (s₁ :: m₀ :: (mtl ++ [last])) = true at hL
          simp only [isRedZn, Bool.and_eq_true] at hL
          exact hL.1.2
        have hv_sum : validSyl n (s₁.1, (last.2 + s₁.2) % modLim n s₁.1) = true := by
          have hv1 : 1 ≤ s₁.2 ∧ s₁.2 < modLim n s₁.1 := of_decide_eq_true hs1_val
          have hlt : (last.2 + s₁.2) % modLim n s₁.1 < modLim n s₁.1 := Nat.mod_lt _ (by omega)
          simp only [validSyl, decide_eq_true_eq]; omega
        have hL'_red : isRedZn n ((s₁.1, (last.2 + s₁.2) % modLim n s₁.1) :: m₀ :: mtl) = true := by
          simp only [isRedZn, Bool.and_eq_true]
          exact ⟨⟨hv_sum, hs1_ne_m0⟩, hmid_red⟩
        refine ⟨last, hlast_val, hb.symm, hL'_red, ?_⟩
        rcases s₁ with ⟨b₁, e₁⟩
        rcases last with ⟨b₂, e₂⟩
        dsimp only at hb; subst hb
        have hmul := sylPermTotal_mul_same_bool n b₁ hlast_val hs1_val
        rw [if_neg hsum0] at hmul
        rw [hL_eq, evalSylZn_append, evalSylZn_append]
        simp only [evalSylZn, mul_one]
        calc sylPermTotal n (b₁, e₁) * (sylPermTotal n m₀ * evalSylZn n mtl) *
              sylPermTotal n (b₁, e₂)
            = (sylPermTotal n (b₁, e₂))⁻¹ *
                ((sylPermTotal n (b₁, e₂) * sylPermTotal n (b₁, e₁)) *
                  (sylPermTotal n m₀ * evalSylZn n mtl)) *
                sylPermTotal n (b₁, e₂) := by group
          _ = _ := by rw [hmul]

private theorem isRotEqv_rot_left (s : SylZn) (mid : List SylZn) :
    IsRotEqv (s :: mid) (mid ++ [s]) :=
  Relation.EqvGen.rel _ _ ⟨[s], mid, rfl, rfl⟩

private theorem isRotEqv_rot_right (s : SylZn) (mid : List SylZn) :
    IsRotEqv (mid ++ [s]) (s :: mid) :=
  Relation.EqvGen.symm _ _ (isRotEqv_rot_left s mid)

private theorem isRotEqv_cycRedZn_conj_syl_strong {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (u : Equiv.Perm (RedZn n)),
      u ∈ HZn n → (evalWordZn u).length = k →
      ∀ (p : SylZn), validSyl n p = true →
        IsRotEqv (cycRedZn n (evalWordZn (sylPermTotal n p * u * (sylPermTotal n p)⁻¹)))
          (cycRedZn n (evalWordZn u))
  | k, u, hu, hlen, p, hp => by
      have hn1 : 1 ≤ n := by omega
      let L := evalWordZn u
      have hL_red : isRedZn n L = true := evalWordZn_isRedZn u
      have hL_eval : evalSylZn n L = u := evalSylZn_evalWordZn n hu
      have hp_inv_val : validSyl n (invSylZn n p) = true := validSyl_invSylZn n hp
      cases hst : cycStepZn n L with
      | some L' =>
          have hlt : L'.length < k := by rw [← hlen]; exact cycStepZn_length_lt n hst
          obtain ⟨last, hlast_val, hlast_b, hL'_red, hL_conj⟩ :=
            cycStepZn_sound hL_red hst
          have hcyc_eq : cycRedZn n L = cycRedZn n L' := cycRedZn_step_some n hst
          by_cases hpb : p.1 = last.1
          · rcases p with ⟨bp, ep⟩
            rcases last with ⟨bl, el⟩
            dsimp only at hpb; subst hpb
            have hlast_inv_val : validSyl n (invSylZn n (bp, el)) = true :=
              validSyl_invSylZn n hlast_val
            have hmul := sylPermTotal_mul_same_bool n bp hp hlast_inv_val
            have hconj_eq :
                sylPermTotal n (bp, ep) * u * (sylPermTotal n (bp, ep))⁻¹ =
                  (sylPermTotal n (bp, ep) * (sylPermTotal n (bp, el))⁻¹) * evalSylZn n L' *
                    (sylPermTotal n (bp, ep) * (sylPermTotal n (bp, el))⁻¹)⁻¹ := by
              rw [← hL_eval, hL_conj]; group
            rw [sylPermTotal_inv hn1 (bp, el)] at hconj_eq
            change _ = (sylPermTotal n (bp, ep) * sylPermTotal n (invSylZn n (bp, el))) *
              evalSylZn n L' * _ at hconj_eq
            dsimp [invSylZn] at hmul hconj_eq
            by_cases hsum0 : (ep + (modLim n bp - el)) % modLim n bp = 0
            · rw [if_pos hsum0] at hmul
              rw [hconj_eq, hmul, one_mul, inv_one, mul_one, evalWordZn_evalSylZn n hL'_red]
              change IsRotEqv (cycRedZn n L') (cycRedZn n L)
              rw [hcyc_eq]; exact Relation.EqvGen.refl _
            · rw [if_neg hsum0] at hmul
              let q : SylZn := (bp, (ep + (modLim n bp - el)) % modLim n bp)
              have hq_val : validSyl n q = true := by
                have hvp : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
                have hlt_m : (ep + (modLim n bp - el)) % modLim n bp < modLim n bp :=
                  Nat.mod_lt _ (by omega)
                simp only [q, validSyl, decide_eq_true_eq]; omega
              rw [hconj_eq, hmul]
              have hu' : evalSylZn n L' ∈ HZn n := evalSylZn_mem_HZn n L'
              have hlen' : (evalWordZn (evalSylZn n L')).length = L'.length := by
                rw [evalWordZn_evalSylZn n hL'_red]
              have ih := isRotEqv_cycRedZn_conj_syl_strong hn L'.length (evalSylZn n L')
                hu' hlen' q hq_val
              rw [evalWordZn_evalSylZn n hL'_red] at ih
              change IsRotEqv _ (cycRedZn n L)
              rw [hcyc_eq]; exact ih
          · -- `p.1 ≠ last.1`: `p :: L ++ [p⁻¹]` is already reduced, and 1 step cancels `p⁻¹` & `p`!
            have hL_ne : L ≠ [] := by intro h0; rw [h0] at hst; cases hst
            have hhead_b : (L.head hL_ne).1 = last.1 := by
              rcases L with _ | ⟨x, xs⟩
              · exact absurd rfl hL_ne
              · exact hlast_b.symm
            have hlast_L : (L.getLast hL_ne).1 = last.1 := by
              rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
              · exact absurd rfl hL_ne
              · cases hst
              · have hsp : s₂ :: tl = (s₂ :: tl).dropLast ++
                    [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] :=
                  (List.dropLast_append_getLast (List.cons_ne_nil s₂ tl)).symm
                have hget : (s₁ :: s₂ :: tl).getLast hL_ne =
                    (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl) := rfl
                rw [hsp, cycStepZn_snoc] at hst
                let md := (s₂ :: tl).dropLast
                let lt := (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)
                change (if s₁.1 = lt.1 then _ else none) = some L' at hst
                split_ifs at hst with h1
                · change lt.1 = last.1
                  have hs1_eq : s₁.1 = last.1 := hlast_b.symm
                  rw [← h1, hs1_eq]
            let R := [p] ++ L ++ [invSylZn n p]
            have hR_red : isRedZn n R = true := by
              change isRedZn n (([p] ++ L) ++ [invSylZn n p]) = true
              rw [isRedZn_append_iff, isRedZn_append_iff]
              rcases L with _ | ⟨x, xs⟩
              · exact absurd rfl hL_ne
              · have h1 : (p.1 != x.1) = true := by
                  have hx : x.1 = last.1 := hlast_b.symm
                  rw [hx]; exact bne_iff_ne.mpr hpb
                have hget_x : (x :: xs).getLast? =
                    some ((x :: xs).getLast (List.cons_ne_nil x xs)) :=
                  List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)
                have hget_px : ([p] ++ (x :: xs)).getLast? =
                    some ((x :: xs).getLast (List.cons_ne_nil x xs)) := by
                  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil x xs), hget_x]
                have h2 : (((x :: xs).getLast (List.cons_ne_nil x xs)).1 != (invSylZn n p).1) = true := by
                  rw [hlast_L]; exact bne_iff_ne.mpr (Ne.symm hpb)
                rw [hget_px]
                simp [isRedZn_singleton_iff, hp, hL_red, hp_inv_val, h1, h2]
            have hR_eval : sylPermTotal n p * u * (sylPermTotal n p)⁻¹ = evalSylZn n R := by
              change _ = evalSylZn n ([p] ++ (L ++ [invSylZn n p]))
              rw [evalSylZn_append, evalSylZn_append, ← hL_eval, sylPermTotal_inv hn1 p]
              simp [evalSylZn, mul_assoc]
            rw [hR_eval, evalWordZn_evalSylZn n hR_red]
            have hstep_R : cycStepZn n R = some L := by
              dsimp [R]
              change cycStepZn n (p :: (L ++ [invSylZn n p])) = some L
              rw [cycStepZn_snoc]
              rcases p with ⟨bp, ep⟩
              have hv : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
              have hsum : ((modLim n bp - ep) + ep) % modLim n bp = 0 := by
                rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
              simp [invSylZn, hsum]
            rw [cycRedZn_step_some n hstep_R]
            exact Relation.EqvGen.refl _
      | none =>
          have hcyc_L : cycRedZn n L = L := cycRedZn_step_none n hst
          rcases hL_shape : L with _ | ⟨s₁, rest⟩
          · -- `L = []`
            have hu1 : u = 1 := by rw [← hL_eval, hL_shape]; rfl
            rw [hu1, mul_one, mul_inv_cancel]
            have he0 : evalWordZn (1 : Equiv.Perm (RedZn n)) = [] := rfl
            rw [he0]; exact Relation.EqvGen.refl _
          · rcases rest with _ | ⟨s₂, tl⟩
            · -- `L = [s₁]`
              have hs1_val : validSyl n s₁ = true := by rw [hL_shape] at hL_red; exact hL_red
              have hu_s1 : u = sylPermTotal n s₁ := by
                rw [← hL_eval, hL_shape]; simp [evalSylZn]
              by_cases hpb : p.1 = s₁.1
              · rcases p with ⟨bp, ep⟩
                rcases s₁ with ⟨bs, es⟩
                dsimp only at hpb; subst hpb
                have hcomm : sylPermTotal n (bp, ep) * sylPermTotal n (bp, es) =
                    sylPermTotal n (bp, es) * sylPermTotal n (bp, ep) := by
                  rw [sylPermTotal_mul_same_bool n bp hp hs1_val,
                      sylPermTotal_mul_same_bool n bp hs1_val hp, Nat.add_comm]
                have hconj_s1 :
                    sylPermTotal n (bp, ep) * sylPermTotal n (bp, es) *
                      (sylPermTotal n (bp, ep))⁻¹ = sylPermTotal n (bp, es) := by
                  rw [hcomm]; group
                rw [hu_s1, hconj_s1]
                exact Relation.EqvGen.refl _
              · let R : List SylZn := [p, s₁, invSylZn n p]
                have hR_red : isRedZn n R = true := by
                  simp only [R, isRedZn, hp, hs1_val, hp_inv_val, Bool.true_and, Bool.and_true,
                    Bool.and_eq_true]
                  exact ⟨bne_iff_ne.mpr hpb, bne_iff_ne.mpr (Ne.symm hpb)⟩
                have hR_eval : sylPermTotal n p * u * (sylPermTotal n p)⁻¹ = evalSylZn n R := by
                  rw [hu_s1, sylPermTotal_inv hn1 p]
                  simp [R, evalSylZn, mul_assoc]
                have hstep_R : cycStepZn n R = some [s₁] := by
                  change cycStepZn n (p :: ([s₁] ++ [invSylZn n p])) = some [s₁]
                  rw [cycStepZn_snoc]
                  rcases p with ⟨bp, ep⟩
                  have hv : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
                  have hsum : ((modLim n bp - ep) + ep) % modLim n bp = 0 := by
                    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
                  simp [invSylZn, hsum]
                rw [hR_eval, evalWordZn_evalSylZn n hR_red, cycRedZn_step_some n hstep_R]
                change IsRotEqv (cycRedZn n [s₁]) (cycRedZn n L)
                rw [hL_shape]
                exact Relation.EqvGen.refl _
            · -- `L = s₁ :: mid ++ [last]` with `s₁.1 ≠ last.1`
              have hsplit : s₂ :: tl = (s₂ :: tl).dropLast ++
                  [(s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)] :=
                (List.dropLast_append_getLast (List.cons_ne_nil s₂ tl)).symm
              let mid := (s₂ :: tl).dropLast
              let last := (s₂ :: tl).getLast (List.cons_ne_nil s₂ tl)
              have hL_full : L = s₁ :: (mid ++ [last]) := by rw [hL_shape, ← hsplit]
              have hst_full : cycStepZn n (s₁ :: (mid ++ [last])) = none := by
                rw [← hL_full]; exact hst
              rw [cycStepZn_snoc] at hst_full
              have hs1_ne_last : s₁.1 ≠ last.1 := by
                intro heq
                rw [if_pos heq] at hst_full
                dsimp only at hst_full
                split_ifs at hst_full
              have hL_app : L = [s₁] ++ mid ++ [last] := by simpa using hL_full
              have hs1_val : validSyl n s₁ = true := by
                rw [hL_app, List.append_assoc, isRedZn_append_iff] at hL_red
                simp only [Bool.and_eq_true] at hL_red; exact hL_red.1.1
              have hmid_last_red : isRedZn n (mid ++ [last]) = true := by
                rw [hL_app, List.append_assoc, isRedZn_append_iff] at hL_red
                simp only [Bool.and_eq_true] at hL_red; exact hL_red.1.2
              have hlast_val : validSyl n last = true := by
                rw [isRedZn_append_iff] at hmid_last_red
                simp only [Bool.and_eq_true] at hmid_last_red; exact hmid_last_red.1.2
              have hs1_mid_red : isRedZn n (s₁ :: mid) = true := by
                have h1 : L = (s₁ :: mid) ++ [last] := by simpa using hL_full
                rw [h1, isRedZn_append_iff] at hL_red
                simp only [Bool.and_eq_true] at hL_red; exact hL_red.1.1
              have hs1_mid_last_b : ((s₁ :: mid).getLast (List.cons_ne_nil s₁ mid)).1 ≠ last.1 := by
                have h1 : L = (s₁ :: mid) ++ [last] := by simpa using hL_full
                rw [h1, isRedZn_append_iff] at hL_red
                simp only [Bool.and_eq_true] at hL_red
                have hget : (s₁ :: mid).getLast? =
                    some ((s₁ :: mid).getLast (List.cons_ne_nil s₁ mid)) :=
                  List.getLast?_eq_some_getLast (List.cons_ne_nil s₁ mid)
                rw [hget] at hL_red
                simpa [bne_iff_ne] using hL_red.2
              have hmid_last_head_b : s₁.1 ≠ ((mid ++ [last]).head (by simp)).1 := by
                rw [hL_app, List.append_assoc, isRedZn_append_iff] at hL_red
                simp only [Bool.and_eq_true, List.getLast?_singleton] at hL_red
                have hhd : (mid ++ [last]).head? = some ((mid ++ [last]).head (by simp)) :=
                  List.head?_eq_some_head (by simp)
                rw [hhd] at hL_red
                simpa [bne_iff_ne] using hL_red.2
              by_cases hps1 : p.1 = s₁.1
              · -- `p.1 = s₁.1` and `p.1 ≠ last.1`
                have hplast : last.1 ≠ p.1 := fun h => hs1_ne_last (hps1.symm.trans h.symm)
                rcases p with ⟨bp, ep⟩
                rcases s₁ with ⟨bs, es⟩
                dsimp only at hps1; subst hps1
                have hmul := sylPermTotal_mul_same_bool n bp hp hs1_val
                by_cases hsum0 : (ep + es) % modLim n bp = 0
                · rw [if_pos hsum0] at hmul
                  have hes_eq : (bp, es) = invSylZn n (bp, ep) := by
                    have hvp : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
                    have hvs : 1 ≤ es ∧ es < modLim n bp := of_decide_eq_true hs1_val
                    have hadd : ep + es = modLim n bp := by
                      have hlt : ep + es < 2 * modLim n bp := by omega
                      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum0
                      rcases q with _ | _ | q' <;> nlinarith
                    unfold invSylZn; dsimp only; ext <;> [rfl; omega]
                  let R := (mid ++ [last]) ++ [invSylZn n (bp, ep)]
                  have hR_red : isRedZn n R = true := by
                    dsimp [R]
                    rw [isRedZn_append_iff]
                    simp only [hmid_last_red, hp_inv_val, isRedZn_singleton_iff, Bool.true_and,
                      List.getLast?_append_of_ne_nil _ (List.cons_ne_nil last []),
                      List.getLast?_singleton, List.head?_singleton]
                    exact bne_iff_ne.mpr hplast
                  have hR_eval :
                      sylPermTotal n (bp, ep) * u * (sylPermTotal n (bp, ep))⁻¹ = evalSylZn n R := by
                    dsimp [R]
                    rw [evalSylZn_append, ← hL_eval, hL_app, evalSylZn_append, evalSylZn_append,
                      sylPermTotal_inv hn1 (bp, ep)]
                    simp only [evalSylZn, mul_one]
                    calc sylPermTotal n (bp, ep) *
                          (sylPermTotal n (bp, es) * evalSylZn n mid * sylPermTotal n last) *
                          sylPermTotal n (invSylZn n (bp, ep))
                        = (sylPermTotal n (bp, ep) * sylPermTotal n (bp, es)) *
                            (evalSylZn n mid * sylPermTotal n last) *
                            sylPermTotal n (invSylZn n (bp, ep)) := by group
                      _ = _ := by rw [hmul, one_mul, evalSylZn_append]; simp [evalSylZn, mul_assoc]
                  have hR_none : cycStepZn n R = none := by
                    rcases hml : mid ++ [last] with _ | ⟨x₀, xtl⟩
                    · simp at hml
                    · have hx0_ne : x₀.1 ≠ bp := by
                        have hhd : ((mid ++ [last]).head (by simp)) = x₀ := by simp [hml]
                        rw [← hhd]; exact hmid_last_head_b.symm
                      dsimp [R]; rw [hml, List.cons_append, cycStepZn_snoc]
                      exact if_neg hx0_ne
                  rw [hR_eval, evalWordZn_evalSylZn n hR_red, cycRedZn_step_none n hR_none]
                  change IsRotEqv R (cycRedZn n L)
                  rw [hcyc_L, hL_full]
                  dsimp [R]
                  rw [← hes_eq]
                  exact isRotEqv_rot_right (bp, es) (mid ++ [last])
                · rw [if_neg hsum0] at hmul
                  let s_new : SylZn := (bp, (ep + es) % modLim n bp)
                  have hs_new_val : validSyl n s_new = true := by
                    have hvp : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
                    have hlt : (ep + es) % modLim n bp < modLim n bp := Nat.mod_lt _ (by omega)
                    simp only [s_new, validSyl, decide_eq_true_eq]; omega
                  let R := s_new :: ((mid ++ [last]) ++ [invSylZn n (bp, ep)])
                  have hR_red : isRedZn n R = true := by
                    have htail_red : isRedZn n ((mid ++ [last]) ++ [invSylZn n (bp, ep)]) = true := by
                      rw [isRedZn_append_iff]
                      simp only [hmid_last_red, hp_inv_val, isRedZn_singleton_iff, Bool.true_and,
                        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil last []),
                        List.getLast?_singleton, List.head?_singleton]
                      exact bne_iff_ne.mpr hplast
                    change isRedZn n ([s_new] ++ ((mid ++ [last]) ++ [invSylZn n (bp, ep)])) = true
                    rw [isRedZn_append_iff]
                    simp only [isRedZn_singleton_iff, hs_new_val, htail_red, Bool.true_and,
                      List.getLast?_singleton]
                    rcases hml : mid ++ [last] with _ | ⟨x₀, xtl⟩
                    · simp at hml
                    · have hx0_ne : bp ≠ x₀.1 := by
                        have hhd : ((mid ++ [last]).head (by simp)) = x₀ := by simp [hml]
                        rw [← hhd]; exact hmid_last_head_b
                      simp [List.cons_append, bne_iff_ne, s_new, hx0_ne]
                  have hR_eval :
                      sylPermTotal n (bp, ep) * u * (sylPermTotal n (bp, ep))⁻¹ = evalSylZn n R := by
                    dsimp [R]
                    rw [evalSylZn, evalSylZn_append, ← hL_eval, hL_app, evalSylZn_append,
                      evalSylZn_append, sylPermTotal_inv hn1 (bp, ep)]
                    simp only [evalSylZn, mul_one]
                    calc sylPermTotal n (bp, ep) *
                          (sylPermTotal n (bp, es) * evalSylZn n mid * sylPermTotal n last) *
                          sylPermTotal n (invSylZn n (bp, ep))
                        = (sylPermTotal n (bp, ep) * sylPermTotal n (bp, es)) *
                            (evalSylZn n mid * sylPermTotal n last) *
                            sylPermTotal n (invSylZn n (bp, ep)) := by group
                      _ = _ := by
                            rw [hmul, evalSylZn_append]
                            simp [s_new, evalSylZn, mul_assoc]
                  have hR_step : cycStepZn n R = some L := by
                    dsimp [R]
                    rw [cycStepZn_snoc]
                    have hvp : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
                    have hvs : 1 ≤ es ∧ es < modLim n bp := of_decide_eq_true hs1_val
                    have hback : ((modLim n bp - ep) + (ep + es) % modLim n bp) % modLim n bp = es := by
                      have hsub_lt : modLim n bp - ep < modLim n bp := by omega
                      calc ((modLim n bp - ep) + (ep + es) % modLim n bp) % modLim n bp
                          = ((modLim n bp - ep) % modLim n bp + (ep + es) % modLim n bp) % modLim n bp := by
                              rw [Nat.mod_eq_of_lt hsub_lt]
                        _ = ((modLim n bp - ep) + (ep + es)) % modLim n bp := (Nat.add_mod _ _ _).symm
                        _ = (modLim n bp + es) % modLim n bp := by
                              rw [show (modLim n bp - ep) + (ep + es) = modLim n bp + es by omega]
                        _ = es % modLim n bp := Nat.add_mod_left _ _
                        _ = es := Nat.mod_eq_of_lt hvs.2
                    have hes_ne0 : es ≠ 0 := by omega
                    simp [s_new, invSylZn, hback, hes_ne0, hL_full]
                  rw [hR_eval, evalWordZn_evalSylZn n hR_red, cycRedZn_step_some n hR_step]
                  exact Relation.EqvGen.refl _
              · -- `p.1 ≠ s₁.1`, hence `p.1 = last.1`
                have hplast : p.1 = last.1 := by
                  have hbool : ∀ a b c : Bool, a ≠ b → b ≠ c → a = c := by
                    intro a b c hab hbc
                    cases a <;> cases b <;> cases c <;> first | rfl | exact absurd rfl hab | exact absurd rfl hbc
                  exact hbool p.1 s₁.1 last.1 hps1 hs1_ne_last
                rcases p with ⟨bp, ep⟩
                rcases last with ⟨bl, el⟩
                dsimp only at hplast; subst hplast
                have hmul := sylPermTotal_mul_same_bool n bp hlast_val hp_inv_val
                dsimp [invSylZn] at hmul
                by_cases hdiff0 : (el + (modLim n bp - ep)) % modLim n bp = 0
                · rw [if_pos hdiff0] at hmul
                  have hel_eq : (bp, ep) = (bp, el) := by
                    have hvp : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
                    have hvl : 1 ≤ el ∧ el < modLim n bp := of_decide_eq_true hlast_val
                    have hadd : el + (modLim n bp - ep) = modLim n bp := by
                      have hlt : el + (modLim n bp - ep) < 2 * modLim n bp := by omega
                      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdiff0
                      rcases q with _ | _ | q' <;> nlinarith
                    ext <;> [rfl; omega]
                  let R := (bp, ep) :: (s₁ :: mid)
                  have hR_red : isRedZn n R = true := by
                    change isRedZn n ([(bp, ep)] ++ (s₁ :: mid)) = true
                    rw [isRedZn_append_iff]
                    simp [isRedZn_singleton_iff, hp, hs1_mid_red, bne_iff_ne, hps1]
                  have hR_eval :
                      sylPermTotal n (bp, ep) * u * (sylPermTotal n (bp, ep))⁻¹ = evalSylZn n R := by
                    dsimp [R]
                    rw [← hL_eval, hL_app, evalSylZn_append, evalSylZn_append,
                      sylPermTotal_inv hn1 (bp, ep)]
                    simp only [evalSylZn, mul_one]
                    calc sylPermTotal n (bp, ep) *
                          (sylPermTotal n s₁ * evalSylZn n mid * sylPermTotal n (bp, el)) *
                          sylPermTotal n (invSylZn n (bp, ep))
                        = sylPermTotal n (bp, ep) * (sylPermTotal n s₁ * evalSylZn n mid) *
                            (sylPermTotal n (bp, el) * sylPermTotal n (bp, modLim n bp - ep)) := by
                              dsimp [invSylZn]; group
                      _ = _ := by rw [hmul, mul_one]
                  have hR_none : cycStepZn n R = none := by
                    have hsp2 : s₁ :: mid = (s₁ :: mid).dropLast ++
                        [(s₁ :: mid).getLast (List.cons_ne_nil s₁ mid)] :=
                      (List.dropLast_append_getLast (List.cons_ne_nil s₁ mid)).symm
                    dsimp [R]; rw [hsp2, cycStepZn_snoc]
                    exact if_neg (Ne.symm hs1_mid_last_b)
                  rw [hR_eval, evalWordZn_evalSylZn n hR_red, cycRedZn_step_none n hR_none]
                  change IsRotEqv R (cycRedZn n L)
                  rw [hcyc_L, show L = (s₁ :: mid) ++ [(bp, el)] by simpa using hL_full]
                  dsimp [R]; rw [hel_eq]
                  exact isRotEqv_rot_left (bp, el) (s₁ :: mid)
                · rw [if_neg hdiff0] at hmul
                  let s_end : SylZn := (bp, (el + (modLim n bp - ep)) % modLim n bp)
                  have hs_end_val : validSyl n s_end = true := by
                    have hvl : 1 ≤ el ∧ el < modLim n bp := of_decide_eq_true hlast_val
                    have hlt : (el + (modLim n bp - ep)) % modLim n bp < modLim n bp :=
                      Nat.mod_lt _ (by omega)
                    simp only [s_end, validSyl, decide_eq_true_eq]; omega
                  let R := (bp, ep) :: ((s₁ :: mid) ++ [s_end])
                  have hR_red : isRedZn n R = true := by
                    have htail_red : isRedZn n ((s₁ :: mid) ++ [s_end]) = true := by
                      rw [isRedZn_append_iff]
                      have hget : (s₁ :: mid).getLast? =
                          some ((s₁ :: mid).getLast (List.cons_ne_nil s₁ mid)) :=
                        List.getLast?_eq_some_getLast (List.cons_ne_nil s₁ mid)
                      simp only [hs1_mid_red, isRedZn_singleton_iff, hs_end_val, Bool.true_and,
                        hget, List.head?_singleton]
                      exact bne_iff_ne.mpr hs1_mid_last_b
                    change isRedZn n ([(bp, ep)] ++ ((s₁ :: mid) ++ [s_end])) = true
                    rw [isRedZn_append_iff]
                    have htr : isRedZn n (s₁ :: (mid ++ [s_end])) = true := htail_red
                    simp [isRedZn_singleton_iff, hp, htr, bne_iff_ne, hps1]
                  have hR_eval :
                      sylPermTotal n (bp, ep) * u * (sylPermTotal n (bp, ep))⁻¹ = evalSylZn n R := by
                    dsimp [R]
                    rw [← hL_eval, hL_app, evalSylZn_append, evalSylZn_append,
                      sylPermTotal_inv hn1 (bp, ep)]
                    simp only [evalSylZn, mul_one]
                    calc sylPermTotal n (bp, ep) *
                          (sylPermTotal n s₁ * evalSylZn n mid * sylPermTotal n (bp, el)) *
                          sylPermTotal n (invSylZn n (bp, ep))
                        = sylPermTotal n (bp, ep) * (sylPermTotal n s₁ * evalSylZn n mid) *
                            (sylPermTotal n (bp, el) * sylPermTotal n (bp, modLim n bp - ep)) := by
                              dsimp [invSylZn]; group
                      _ = _ := by
                            rw [hmul, evalSylZn_append]
                            simp [s_end, evalSylZn, mul_assoc]
                  have hR_step : cycStepZn n R = some ((bp, el) :: (s₁ :: mid)) := by
                    change cycStepZn n ((bp, ep) :: ((s₁ :: mid) ++ [s_end])) = _
                    rw [cycStepZn_snoc]
                    have hvp : 1 ≤ ep ∧ ep < modLim n bp := of_decide_eq_true hp
                    have hvl : 1 ≤ el ∧ el < modLim n bp := of_decide_eq_true hlast_val
                    have hback : ((el + (modLim n bp - ep)) % modLim n bp + ep) % modLim n bp = el := by
                      calc ((el + (modLim n bp - ep)) % modLim n bp + ep) % modLim n bp
                          = ((el + (modLim n bp - ep)) % modLim n bp + ep % modLim n bp) % modLim n bp := by
                              rw [Nat.mod_eq_of_lt hvp.2]
                        _ = ((el + (modLim n bp - ep)) + ep) % modLim n bp := (Nat.add_mod _ _ _).symm
                        _ = (modLim n bp + el) % modLim n bp := by
                              rw [show (el + (modLim n bp - ep)) + ep = modLim n bp + el by omega]
                        _ = el % modLim n bp := Nat.add_mod_left _ _
                        _ = el := Nat.mod_eq_of_lt hvl.2
                    have hel_ne0 : el ≠ 0 := by omega
                    simp [s_end, hback, hel_ne0]
                  have hrot_none : cycStepZn n ((bp, el) :: (s₁ :: mid)) = none := by
                    have hsp2 : s₁ :: mid = (s₁ :: mid).dropLast ++
                        [(s₁ :: mid).getLast (List.cons_ne_nil s₁ mid)] :=
                      (List.dropLast_append_getLast (List.cons_ne_nil s₁ mid)).symm
                    rw [hsp2, cycStepZn_snoc]
                    exact if_neg (Ne.symm hs1_mid_last_b)
                  rw [hR_eval, evalWordZn_evalSylZn n hR_red, cycRedZn_step_some n hR_step,
                    cycRedZn_step_none n hrot_none]
                  change IsRotEqv ((bp, el) :: (s₁ :: mid)) (cycRedZn n L)
                  rw [hcyc_L, show L = (s₁ :: mid) ++ [(bp, el)] by simpa using hL_full]
                  exact isRotEqv_rot_left (bp, el) (s₁ :: mid)
termination_by k => k

theorem isRotEqv_cycRedZn_conj_HZn {n : ℕ} (hn : 2 ≤ n)
    {g u : Equiv.Perm (RedZn n)} (hg : g ∈ HZn n) (hu : u ∈ HZn n) :
    IsRotEqv (cycRedZn n (evalWordZn (g * u * g⁻¹))) (cycRedZn n (evalWordZn u)) := by
  refine Subgroup.closure_induction
    (p := fun g _ => ∀ v ∈ HZn n,
      IsRotEqv (cycRedZn n (evalWordZn (g * v * g⁻¹))) (cycRedZn n (evalWordZn v)))
    ?_ ?_ ?_ ?_ hg u hu
  · intro g hmem v hv
    obtain ⟨s, rfl⟩ := hmem
    by_cases hs : validSyl n s = true
    · exact isRotEqv_cycRedZn_conj_syl_strong hn (evalWordZn v).length v hv rfl s hs
    · simp only [sylPermTotal, dif_neg hs, one_mul, inv_one, mul_one]
      exact Relation.EqvGen.refl _
  · intro v _
    simp only [one_mul, inv_one, mul_one]
    exact Relation.EqvGen.refl _
  · intro g1 g2 _ _ ih1 ih2 v hv
    have hconj : (g1 * g2) * v * (g1 * g2)⁻¹ = g1 * (g2 * v * g2⁻¹) * g1⁻¹ := by group
    rw [hconj]
    have hv2 : g2 * v * g2⁻¹ ∈ HZn n :=
      (HZn n).mul_mem ((HZn n).mul_mem (by assumption) hv) ((HZn n).inv_mem (by assumption))
    exact Relation.EqvGen.trans _ _ _ (ih1 (g2 * v * g2⁻¹) hv2) (ih2 v hv)
  · intro g hg_mem ih v hv
    have hv' : g⁻¹ * v * (g⁻¹)⁻¹ ∈ HZn n :=
      (HZn n).mul_mem ((HZn n).mul_mem ((HZn n).inv_mem hg_mem) hv)
        ((HZn n).inv_mem ((HZn n).inv_mem hg_mem))
    have h1 := ih (g⁻¹ * v * (g⁻¹)⁻¹) hv'
    have hcancel : g * (g⁻¹ * v * (g⁻¹)⁻¹) * g⁻¹ = v := by group
    rw [hcancel] at h1
    exact Relation.EqvGen.symm _ _ h1

/-- Evaluation of every `GoodPosWord` in `ℤ_n * ℤ_{n+1}` (`n ≥ 3`):
already cyclically reduced, non-empty, starts with `(false, 1)`, ends with `(true, ·)`,
and satisfies `hasBadSyl n = false`. -/
theorem goodPosWord_zn_invariant {n : ℕ} (hn : 3 ≤ n) {v : Word 2} (hv : GoodPosWord v) :
    ∃ L : List SylZn,
      L ≠ [] ∧
      isRedZn n L = true ∧
      (L.headD (true, 0)).1 = false ∧
      (L.getLastD (false, 0)).1 = true ∧
      hasBadSyl n L = false ∧
      rhoZn n (by omega) v = evalSylZn n L ∧
      cycRedZn n (evalWordZn (rhoZn n (by omega) v)) = L := by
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
  have hL_cyc : ∀ L : List SylZn,
      L ≠ [] → isRedZn n L = true →
      (L.headD (true, 0)).1 = false → (L.getLastD (false, 0)).1 = true →
      cycRedZn n L = L := by
    intro L hne _ hhd hlt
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
  induction hv with
  | b2 =>
      let L : List SylZn := [(false, 1), (true, n - 1)]
      have hred : isRedZn n L = true := by
        simp only [L, isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
          decide_eq_true_eq, Bool.and_eq_true]
        refine ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
      have hbad : hasBadSyl n L = false := by
        simp [L, hasBadSyl, badSylPred]
      have hrho : rhoZn n hn2 (gx * gy⁻¹ * gy⁻¹) = evalSylZn n L := by
        rw [mul_assoc, map_mul, hx_eq, hyInv2_eq]
        simp [L, evalSylZn]
      refine ⟨L, by simp [L], hred, rfl, rfl, hbad, hrho, ?_⟩
      rw [hrho, evalWordZn_evalSylZn n hred]
      exact hL_cyc L (by simp [L]) hred rfl rfl
  | @prependB1 v₀ _ ih =>
      obtain ⟨L₀, hne₀, hred₀, hhd₀, hlt₀, hbad₀, hrho₀, _⟩ := ih
      let L : List SylZn := [(false, 1), (true, n)] ++ L₀
      have hred : isRedZn n L = true := by
        change isRedZn n ([(false, 1), (true, n)] ++ L₀) = true
        rw [isRedZn_append_iff]
        have hb1 : isRedZn n [(false, 1), (true, n)] = true := by
          simp only [isRedZn, validSyl, modLim, Bool.false_eq_true, if_false, if_true,
            decide_eq_true_eq, Bool.and_eq_true]
          refine ⟨⟨⟨by omega, by omega⟩, by decide⟩, ⟨by omega, by omega⟩⟩
        rcases L₀ with _ | ⟨x₀, xtl⟩
        · exact absurd rfl hne₀
        · simp only [List.headD_cons] at hhd₀
          simp [hb1, hred₀, hhd₀]
      have hlt : (L.getLastD (false, 0)).1 = true := by
        rcases L₀ with _ | ⟨x₀, xtl⟩
        · exact absurd rfl hne₀
        · simpa [L] using hlt₀
      have hbad : hasBadSyl n L = false := by
        change hasBadSyl n ([(false, 1), (true, n)] ++ L₀) = false
        rw [hasBadSyl_append, hbad₀]
        simp [hasBadSyl, badSylPred]
      have hrho : rhoZn n hn2 ((gx * gy⁻¹) * v₀) = evalSylZn n L := by
        rw [map_mul, map_mul, hx_eq, hyInv_eq, hrho₀]
        change _ = evalSylZn n ([(false, 1), (true, n)] ++ L₀)
        rw [evalSylZn_append]
        simp [evalSylZn, mul_assoc]
      refine ⟨L, by simp [L], hred, rfl, hlt, hbad, hrho, ?_⟩
      rw [hrho, evalWordZn_evalSylZn n hred]
      exact hL_cyc L (by simp [L]) hred rfl hlt
  | @mul u₀ v₀ _ _ ih₁ ih₂ =>
      obtain ⟨L₁, hne₁, hred₁, hhd₁, hlt₁, hbad₁, hrho₁, _⟩ := ih₁
      obtain ⟨L₂, hne₂, hred₂, hhd₂, hlt₂, hbad₂, hrho₂, _⟩ := ih₂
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
      let L := L₁ ++ L₂
      have hred : isRedZn n L = true := by
        dsimp [L]
        rw [isRedZn_append_iff]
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
        rcases L₂ with _ | ⟨x₂, tl₂⟩
        · exact absurd rfl hne₂
        · dsimp [L]; rw [happ_lastD L₁ x₂ tl₂]; exact hlt₂
      have hbad : hasBadSyl n L = false := by
        dsimp [L]; rw [hasBadSyl_append, hbad₁, hbad₂]; rfl
      have hrho : rhoZn n hn2 (u₀ * v₀) = evalSylZn n L := by
        rw [map_mul, hrho₁, hrho₂, evalSylZn_append]
      refine ⟨L, by simp [L, hne₁], hred, hhd, hlt, hbad, hrho, ?_⟩
      rw [hrho, evalWordZn_evalSylZn n hred]
      exact hL_cyc L (by simp [L, hne₁]) hred hhd hlt


end AKnZnQuotient
