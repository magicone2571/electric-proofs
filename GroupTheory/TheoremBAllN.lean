import RelativeQuadratic
import AKOneT

/-! The zero-, one- and two-factor restrictions in the Akbulut–Kirby family. -/

namespace TheoremBAllN

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj)


-- ============================================================================
-- Section 1: Colored Expressions over (relAK, TnWord n) and Abelianization
-- ============================================================================

def TnWord (n : ℕ) : Word 2 :=
  gx ^ n * (gy⁻¹) ^ (n + 1)

structure ColoredFactor where
  isT  : Bool
  pos  : Bool
  conj : Word 2

abbrev ColoredExpr := List ColoredFactor

def baseRelator (n : ℕ) (isT pos : Bool) : Word 2 :=
  if isT then
    if pos then TnWord n else (TnWord n)⁻¹
  else
    if pos then relAK else relAK⁻¹

def evalFactor (n : ℕ) (f : ColoredFactor) : Word 2 :=
  f.conj * baseRelator n f.isT f.pos * f.conj⁻¹

def evalColored (n : ℕ) : ColoredExpr → Word 2
  | [] => 1
  | f :: fs => evalFactor n f * evalColored n fs

theorem evalColored_append (n : ℕ) (E₁ E₂ : ColoredExpr) :
    evalColored n (E₁ ++ E₂) = evalColored n E₁ * evalColored n E₂ := by
  induction E₁ with
  | nil => simp [evalColored]
  | cons f fs ih => simp [evalColored, ih, mul_assoc]

def invFactor (f : ColoredFactor) : ColoredFactor :=
  ⟨f.isT, !f.pos, f.conj⟩

def invColored (E : ColoredExpr) : ColoredExpr :=
  (E.map invFactor).reverse

theorem evalFactor_inv (n : ℕ) (f : ColoredFactor) :
    evalFactor n (invFactor f) = (evalFactor n f)⁻¹ := by
  rcases f with ⟨isT, pos, c⟩
  cases isT <;> cases pos <;> simp [invFactor, evalFactor, baseRelator] <;> group

theorem evalColored_inv (n : ℕ) (E : ColoredExpr) :
    evalColored n (invColored E) = (evalColored n E)⁻¹ := by
  induction E with
  | nil => simp [invColored, evalColored]
  | cons f fs ih =>
      unfold invColored at ih ⊢
      rw [List.map_cons, List.reverse_cons, evalColored_append]
      simp only [evalColored, mul_one, ih, evalFactor_inv, mul_inv_rev]

def conjColored (w : Word 2) (E : ColoredExpr) : ColoredExpr :=
  E.map (fun f => ⟨f.isT, f.pos, w * f.conj⟩)

theorem evalColored_conj (n : ℕ) (w : Word 2) (E : ColoredExpr) :
    evalColored n (conjColored w E) = w * evalColored n E * w⁻¹ := by
  induction E with
  | nil => simp [conjColored, evalColored]
  | cons f fs ih =>
      have hcons : conjColored w (f :: fs) = ⟨f.isT, f.pos, w * f.conj⟩ :: conjColored w fs := rfl
      rw [hcons, evalColored, evalColored, ih]
      simp only [evalFactor]
      group

def tCount (E : ColoredExpr) : ℕ :=
  (E.filter (fun f => f.isT)).length

def rCount (E : ColoredExpr) : ℕ :=
  (E.filter (fun f => !f.isT)).length

def tSigns (E : ColoredExpr) : List Bool :=
  (E.filter (fun f => f.isT)).map (fun f => f.pos)

theorem tSigns_length (E : ColoredExpr) : (tSigns E).length = tCount E := by
  simp [tSigns, tCount]

theorem tCount_append (E₁ E₂ : ColoredExpr) :
    tCount (E₁ ++ E₂) = tCount E₁ + tCount E₂ := by
  simp [tCount, List.filter_append]

theorem rCount_append (E₁ E₂ : ColoredExpr) :
    rCount (E₁ ++ E₂) = rCount E₁ + rCount E₂ := by
  simp [rCount, List.filter_append]

theorem tCount_inv (E : ColoredExpr) : tCount (invColored E) = tCount E := by
  unfold invColored tCount
  rw [List.filter_reverse, List.length_reverse, List.filter_map]
  simp [Function.comp_def, invFactor]

theorem rCount_inv (E : ColoredExpr) : rCount (invColored E) = rCount E := by
  unfold invColored rCount
  rw [List.filter_reverse, List.length_reverse, List.filter_map]
  simp [Function.comp_def, invFactor]

theorem tCount_conj (w : Word 2) (E : ColoredExpr) : tCount (conjColored w E) = tCount E := by
  unfold conjColored tCount
  rw [List.filter_map]
  simp [Function.comp_def]

theorem rCount_conj (w : Word 2) (E : ColoredExpr) : rCount (conjColored w E) = rCount E := by
  unfold conjColored rCount
  rw [List.filter_map]
  simp [Function.comp_def]

theorem tSigns_append (E₁ E₂ : ColoredExpr) :
    tSigns (E₁ ++ E₂) = tSigns E₁ ++ tSigns E₂ := by
  simp [tSigns, List.filter_append]

theorem tSigns_conj (w : Word 2) (E : ColoredExpr) :
    tSigns (conjColored w E) = tSigns E := by
  unfold conjColored tSigns
  rw [List.filter_map, List.map_map]
  rfl

theorem tSigns_inv (E : ColoredExpr) :
    tSigns (invColored E) = ((tSigns E).map (!·)).reverse := by
  induction E with
  | nil => rfl
  | cons f fs ih =>
      unfold invColored at ih ⊢
      rw [List.map_cons, List.reverse_cons, tSigns_append, ih]
      cases hf : f.isT <;> simp [tSigns, invFactor, hf]

def signInt (b : Bool) : ℤ := if b then 1 else -1

def rSignedSum : ColoredExpr → ℤ
  | [] => 0
  | f :: fs => (if f.isT then 0 else signInt f.pos) + rSignedSum fs

def tSignedSum : ColoredExpr → ℤ
  | [] => 0
  | f :: fs => (if f.isT then signInt f.pos else 0) + tSignedSum fs

def signsSum : List Bool → ℤ
  | [] => 0
  | b :: bs => signInt b + signsSum bs

theorem tSignedSum_eq_signsSum (E : ColoredExpr) :
    tSignedSum E = signsSum (tSigns E) := by
  induction E with
  | nil => rfl
  | cons f fs ih =>
      cases hf : f.isT <;> simp [tSignedSum, tSigns, hf, signsSum, ih]

@[simp] theorem expSum_identity (i : Fin 2) : expSum i (1 : Word 2) = 0 := by
  simp [expSum]

private theorem expSum_pow_nat (i : Fin 2) (w : Word 2) (k : ℕ) :
    expSum i (w ^ k) = (k : ℤ) * expSum i w := by
  induction k with
  | zero => simp
  | succ m ih => rw [pow_succ, expSum_mul, ih]; push_cast; ring

theorem expSum_TnWord (n : ℕ) :
    expSum 0 (TnWord n) = (n : ℤ) ∧ expSum 1 (TnWord n) = -((n : ℤ) + 1) := by
  unfold TnWord
  simp [expSum_mul, expSum_pow_nat, expSum_inv, expSum_of, gx, gy]

theorem expSum_relAK :
    expSum 0 relAK = 1 ∧ expSum 1 relAK = -1 := by
  unfold relAK
  simp [expSum_mul, expSum_inv, expSum_of, gx, gy]

theorem expSum_evalFactor (n : ℕ) (f : ColoredFactor) :
    expSum 0 (evalFactor n f) =
      (if f.isT then 0 else signInt f.pos) + (n : ℤ) * (if f.isT then signInt f.pos else 0) ∧
    expSum 1 (evalFactor n f) =
      -(if f.isT then 0 else signInt f.pos) - ((n : ℤ) + 1) * (if f.isT then signInt f.pos else 0) := by
  rcases f with ⟨isT, pos, c⟩
  have hT := expSum_TnWord n
  have hR := expSum_relAK
  cases isT <;> cases pos <;>
    simp [evalFactor, baseRelator, signInt, expSum_mul, expSum_inv, hT.1, hT.2, hR.1, hR.2]

theorem expSum_evalColored (n : ℕ) (E : ColoredExpr) :
    expSum 0 (evalColored n E) = rSignedSum E + (n : ℤ) * tSignedSum E ∧
    expSum 1 (evalColored n E) = -rSignedSum E - ((n : ℤ) + 1) * tSignedSum E := by
  induction E with
  | nil => simp [evalColored, rSignedSum, tSignedSum]
  | cons f fs ih =>
      have hf := expSum_evalFactor n f
      simp only [evalColored, rSignedSum, tSignedSum, expSum_mul, hf.1, hf.2, ih.1, ih.2]
      constructor <;> ring

private def abMatHom (φ : Word 2 →* Word 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![expSum 0 (φ gx), expSum 0 (φ gy); expSum 1 (φ gx), expSum 1 (φ gy)]

private theorem expSum_map_linear (φ : Word 2 →* Word 2) (i : Fin 2) (w : Word 2) :
    expSum i (φ w) = expSum i (φ gx) * expSum 0 w + expSum i (φ gy) * expSum 1 w := by
  refine @Quot.ind _ _
    (fun z => expSum i (φ z) = expSum i (φ gx) * expSum 0 z + expSum i (φ gy) * expSum 1 z)
    (fun L => ?_) w
  change expSum i (φ (FreeGroup.mk L)) =
    expSum i (φ gx) * expSum 0 (FreeGroup.mk L) + expSum i (φ gy) * expSum 1 (FreeGroup.mk L)
  induction L with
  | nil =>
      have h1 : FreeGroup.mk ([] : List (Fin 2 × Bool)) = 1 := rfl
      rw [h1, map_one]; simp
  | cons a as ih =>
      have hcons : FreeGroup.mk (a :: as) = FreeGroup.mk [a] * FreeGroup.mk as := by
        rw [FreeGroup.mul_mk]; rfl
      rw [hcons, map_mul, expSum_mul, expSum_mul, expSum_mul, ih]
      rcases a with ⟨j, b⟩
      fin_cases j <;> cases b
      · change expSum i (φ gx⁻¹) + _ =
          expSum i (φ gx) * (expSum 0 gx⁻¹ + _) + expSum i (φ gy) * (expSum 1 gx⁻¹ + _)
        simp [map_inv, expSum_inv, expSum_of, gx, gy]; ring
      · change expSum i (φ gx) + _ =
          expSum i (φ gx) * (expSum 0 gx + _) + expSum i (φ gy) * (expSum 1 gx + _)
        simp [expSum_of, gx, gy]; ring
      · change expSum i (φ gy⁻¹) + _ =
          expSum i (φ gx) * (expSum 0 gy⁻¹ + _) + expSum i (φ gy) * (expSum 1 gy⁻¹ + _)
        simp [map_inv, expSum_inv, expSum_of, gx, gy]; ring
      · change expSum i (φ gy) + _ =
          expSum i (φ gx) * (expSum 0 gy + _) + expSum i (φ gy) * (expSum 1 gy + _)
        simp [expSum_of, gx, gy]; ring

private theorem abMatHom_comp (ψ φ : Word 2 →* Word 2) :
    abMatHom (ψ.comp φ) = abMatHom ψ * abMatHom φ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (dsimp [abMatHom, Matrix.mul_apply];
     rw [expSum_map_linear];
     simp [Fin.sum_univ_two])

private theorem int_unit_of_mul_eq_one {a b : ℤ} (h : a * b = 1) : b = 1 ∨ b = -1 := by
  by_cases hb1 : 2 ≤ b
  · exfalso
    by_cases ha : a ≤ 0 <;> nlinarith
  · by_cases hb2 : b ≤ -2
    · exfalso
      by_cases ha : 0 ≤ a <;> nlinarith
    · by_cases hb0 : b = 0
      · subst hb0; simp at h
      · omega

theorem isPrimitive_bezout {w : Word 2} (hw : IsPrimitive w) :
    ∃ b d : ℤ,
      expSum 0 w * d - b * expSum 1 w = 1 ∨
      expSum 0 w * d - b * expSum 1 w = -1 := by
  obtain ⟨φ, hφ⟩ := hw
  have hcomp : (φ.symm.toMonoidHom).comp φ.toMonoidHom = MonoidHom.id (Word 2) := by
    ext z; simp
  have hmat := congrArg Matrix.det (abMatHom_comp φ.symm.toMonoidHom φ.toMonoidHom)
  rw [hcomp, Matrix.det_mul] at hmat
  have hid : (abMatHom (MonoidHom.id (Word 2))).det = 1 := by
    simp [abMatHom, expSum_of, gx, gy]
  rw [hid] at hmat
  have hunit := int_unit_of_mul_eq_one hmat.symm
  refine ⟨expSum 0 (φ gy), expSum 1 (φ gy), ?_⟩
  have hφ_gx : φ gx = w := hφ
  have hdet_eq : (abMatHom φ.toMonoidHom).det =
      expSum 0 w * expSum 1 (φ gy) - expSum 0 (φ gy) * expSum 1 w := by
    simp only [abMatHom, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.empty_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    change expSum 0 (φ gx) * expSum 1 (φ gy) - expSum 0 (φ gy) * expSum 1 (φ gx) = _
    rw [hφ_gx]
  rw [← hdet_eq]
  exact hunit

theorem rhoC2C3_evalFactor_not_T (n : ℕ) (f : ColoredFactor) (hf : f.isT = false) :
    rhoC2C3 (evalFactor n f) = 1 := by
  rcases f with ⟨isT, pos, c⟩
  simp only at hf; subst hf
  cases pos <;> simp [evalFactor, baseRelator, map_mul, map_inv, rhoC2C3_relAK]

theorem rhoC2C3_evalColored_filter_T (n : ℕ) (E : ColoredExpr) :
    rhoC2C3 (evalColored n E) = rhoC2C3 (evalColored n (E.filter (fun f => f.isT))) := by
  induction E with
  | nil => rfl
  | cons f fs ih =>
      cases hf : f.isT
      · simp [List.filter, hf, evalColored, rhoC2C3_evalFactor_not_T n f hf, ih]
      · simp [List.filter, hf, evalColored, ih]

-- ============================================================================
-- Section 2: Automorphisms, `autSwapXY`, `wPos`, `Theorem B0`, and `Theorem B1`
-- ============================================================================

private def buildAut (u v u' v' : Word 2)
    (hu : FreeGroup.lift ![u', v'] u = gx)
    (hv : FreeGroup.lift ![u', v'] v = gy)
    (hu' : FreeGroup.lift ![u, v] u' = gx)
    (hv' : FreeGroup.lift ![u, v] v' = gy) : Word 2 ≃* Word 2 :=
  MonoidHom.toMulEquiv (FreeGroup.lift ![u, v]) (FreeGroup.lift ![u', v'])
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simpa [gx] using hu
      · simpa [gy] using hv)
    (by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simpa [gx] using hu'
      · simpa [gy] using hv')

def autSwapXY : Word 2 ≃* Word 2 :=
  buildAut gy gx gy gx (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

@[simp] theorem autSwapXY_gx : autSwapXY gx = gy := by simp [autSwapXY, buildAut, gx]
@[simp] theorem autSwapXY_gy : autSwapXY gy = gx := by simp [autSwapXY, buildAut, gy]

theorem isPrimitive_autSwapXY {u : Word 2} (hu : IsPrimitive u) :
    IsPrimitive (autSwapXY u) := by
  obtain ⟨φ, rfl⟩ := hu
  exact ⟨φ.trans autSwapXY, rfl⟩

theorem expSum_autSwapXY (u : Word 2) :
    expSum 0 (autSwapXY u) = expSum 1 u ∧ expSum 1 (autSwapXY u) = expSum 0 u := by
  have h0 := expSum_map_linear autSwapXY.toMonoidHom 0 u
  have h1 := expSum_map_linear autSwapXY.toMonoidHom 1 u
  have hx : autSwapXY.toMonoidHom gx = gy := autSwapXY_gx
  have hy : autSwapXY.toMonoidHom gy = gx := autSwapXY_gy
  rw [hx, hy] at h0 h1
  simp [expSum_of, gx, gy] at h0 h1
  exact ⟨h0, h1⟩

theorem actA_inv_eq : actA⁻¹ = actA :=
  inv_eq_of_mul_eq_one_right actA_sq

theorem actC_inv_eq : actC⁻¹ = actC ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  calc actC * actC ^ 2 = actC ^ 3 := by group
    _ = 1 := actC_cube

theorem actC2_inv_eq : (actC ^ 2)⁻¹ = actC := by
  apply inv_eq_of_mul_eq_one_right
  calc actC ^ 2 * actC = actC ^ 3 := by group
    _ = 1 := actC_cube

theorem actA_conj_permX : actA * permX * actA⁻¹ = permY := by
  rw [actA_inv_eq]
  unfold permX permY
  calc actA * (actC ^ 2 * actA) * actA
      = actA * actC ^ 2 * (actA * actA) := by group
    _ = actA * actC ^ 2 := by rw [actA_sq, mul_one]

theorem actA_conj_permY : actA * permY * actA⁻¹ = permX := by
  rw [actA_inv_eq, ← actA_conj_permX, actA_inv_eq]
  calc actA * (actA * permX * actA) * actA
      = (actA * actA) * permX * (actA * actA) := by group
    _ = permX := by rw [actA_sq, one_mul, mul_one]

theorem rhoC2C3_autSwapXY (u : Word 2) :
    rhoC2C3 (autSwapXY u) = actA * rhoC2C3 u * actA⁻¹ := by
  let lhs : Word 2 →* Equiv.Perm RedC2C3 := rhoC2C3.comp autSwapXY.toMonoidHom
  let rhs : Word 2 →* Equiv.Perm RedC2C3 := (MulAut.conj actA).toMonoidHom.comp rhoC2C3
  have heq : lhs = rhs := by
    apply FreeGroup.ext_hom; intro i; fin_cases i
    · change rhoC2C3 (autSwapXY gx) = actA * rhoC2C3 gx * actA⁻¹
      rw [autSwapXY_gx, rhoC2C3_gy, rhoC2C3_gx, actA_conj_permX]
    · change rhoC2C3 (autSwapXY gy) = actA * rhoC2C3 gy * actA⁻¹
      rw [autSwapXY_gy, rhoC2C3_gx, rhoC2C3_gy, actA_conj_permY]
  exact congrFun (congrArg DFunLike.coe heq) u

theorem rhoC2C3_delta_eq_actA : rhoC2C3 (gx * gy * gx) = actA := by
  simp only [map_mul, rhoC2C3_gx, rhoC2C3_gy]
  unfold permX permY
  calc actC ^ 2 * actA * (actA * actC ^ 2) * (actC ^ 2 * actA)
      = actC ^ 2 * (actA * actA) * (actC ^ 2 * actC ^ 2) * actA := by group
    _ = (actC ^ 3) * (actC ^ 3) * actA := by rw [actA_sq, mul_one]; group
    _ = actA := by rw [actC_cube, one_mul, one_mul]

private def autShearRightY : Word 2 ≃* Word 2 :=
  buildAut (gx * gy) gy (gx * gy⁻¹) gy
    (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

private def autShearLeftX : Word 2 ≃* Word 2 :=
  buildAut gx (gx * gy) gx (gx⁻¹ * gy)
    (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

private def autUV : Word 2 ≃* Word 2 :=
  buildAut (gx * gy⁻¹) gy⁻¹ (gx * gy⁻¹) gy⁻¹
    (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

@[simp] private theorem autShearRightY_gx : autShearRightY gx = gx * gy := by
  simp [autShearRightY, buildAut, gx]
@[simp] private theorem autShearRightY_gy : autShearRightY gy = gy := by
  simp [autShearRightY, buildAut, gy]

@[simp] private theorem autShearLeftX_gx : autShearLeftX gx = gx := by
  simp [autShearLeftX, buildAut, gx]
@[simp] private theorem autShearLeftX_gy : autShearLeftX gy = gx * gy := by
  simp [autShearLeftX, buildAut, gy]

@[simp] private theorem autUV_gx : autUV gx = gx * gy⁻¹ := by
  simp [autUV, buildAut, gx]
@[simp] private theorem autUV_gy : autUV gy = gy⁻¹ := by
  simp [autUV, buildAut, gy]

private def iterShearX : ℕ → (Word 2 ≃* Word 2)
  | 0 => MulEquiv.refl (Word 2)
  | k + 1 => (iterShearX k).trans autShearLeftX

private theorem iterShearX_apply (k : ℕ) :
    iterShearX k gx = gx ∧ iterShearX k gy = gx ^ k * gy := by
  induction k with
  | zero => simp [iterShearX]
  | succ m ih =>
      simp only [iterShearX, MulEquiv.trans_apply, ih.1, ih.2, map_mul, map_pow,
        autShearLeftX_gx, autShearLeftX_gy, true_and]
      rw [pow_succ, mul_assoc]

theorem isPrimitive_gx_mul_gy : IsPrimitive (gx * gy) :=
  ⟨autShearRightY, autShearRightY_gx⟩

theorem isPrimitive_gx_mul_gyInv : IsPrimitive (gx * gy⁻¹) :=
  ⟨autUV, autUV_gx⟩

theorem isPrimitive_christoffel_B1 (m : ℕ) : IsPrimitive ((gx * gy⁻¹) ^ m * gy⁻¹) := by
  refine ⟨autSwapXY.trans ((iterShearX m).trans autUV), ?_⟩
  simp only [MulEquiv.trans_apply, autSwapXY_gx, (iterShearX_apply m).2,
    map_mul, map_pow, autUV_gx, autUV_gy]

def wPos (k : ℕ) : Word 2 :=
  (gx * gy⁻¹) ^ (k + 1) * gy⁻¹ * (gx * gy⁻¹) ^ k * gy⁻¹

theorem isPrimitive_wPos (k : ℕ) : IsPrimitive (wPos k) := by
  let φ := autShearRightY.trans (autShearRightY.trans ((iterShearX k).trans autUV))
  refine ⟨φ, ?_⟩
  change autUV ((iterShearX k) (autShearRightY (autShearRightY gx))) = wPos k
  unfold wPos
  simp only [autShearRightY_gx, autShearRightY_gy, map_mul,
    (iterShearX_apply k).1, (iterShearX_apply k).2, map_pow, autUV_gx, autUV_gy]
  rw [pow_succ']
  group

theorem expSum_wPos (k : ℕ) :
    expSum 0 (wPos k) = 2 * (k : ℤ) + 1 ∧
    expSum 1 (wPos k) = -(2 * (k : ℤ) + 3) := by
  unfold wPos
  simp [expSum_mul, expSum_pow_nat, expSum_inv, expSum_of, gx, gy]
  constructor <;> ring

private theorem isConj_map_hom {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) {a b : G₁} (h : IsConj a b) : IsConj (f a) (f b) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact isConj_iff.mpr ⟨f c, by simp⟩

theorem theoremB0 (n : ℕ) (w : Word 2) (E : ColoredExpr)
    (hw : IsPrimitive w) (hE : evalColored n E = w) (h0 : tCount E = 0) : False := by
  have hfilt : E.filter (fun f => f.isT) = [] := List.eq_nil_of_length_eq_zero h0
  have ht_sum : tSignedSum E = 0 := by
    rw [tSignedSum_eq_signsSum, tSigns, hfilt]; rfl
  have hexp := expSum_evalColored n E
  rw [hE, ht_sum] at hexp
  simp only [mul_zero, add_zero, sub_zero] at hexp
  obtain ⟨b, d, hbez⟩ := isPrimitive_bezout hw
  rw [hexp.1, hexp.2] at hbez
  have hr_unit : rSignedSum E = 1 ∨ rSignedSum E = -1 := by
    have h1 : (d + b) * rSignedSum E = 1 ∨ (-d - b) * rSignedSum E = 1 := by
      rcases hbez with h | h
      · left; linarith
      · right; linarith
    rcases h1 with h | h
    · exact int_unit_of_mul_eq_one h
    · exact int_unit_of_mul_eq_one h
  have hrho_one : rhoC2C3 w = 1 := by
    rw [← hE, rhoC2C3_evalColored_filter_T, hfilt]; rfl
  have hne_xy : rhoC2C3 (gx * gy⁻¹) ≠ 1 := by
    intro heq
    have hval := congrArg (fun p : Equiv.Perm RedC2C3 => (p emptyRed).1) heq
    have hlhs : ((rhoC2C3 (gx * gy⁻¹)) emptyRed).1 = [.c2, .a, .c1, .a] := by
      simp only [map_mul, map_inv, rhoC2C3_gx, rhoC2C3_gy]
      change (permX (permY⁻¹ emptyRed)).1 = _
      have hy : (permY⁻¹ emptyRed).1 = [.c1, .a] := pow_permYInv_emptyRed 1
      have hnot : ∀ rest, (permY⁻¹ emptyRed).1 ≠ .a :: rest := by intro rest h; rw [hy] at h; cases h
      rw [actX_prepend _ hnot, hy]
    dsimp at hval
    rw [hlhs] at hval
    cases hval
  rcases hr_unit with hr | hr
  · have hc : IsConj w (gx * gy⁻¹) := by
      apply primitive_conj_of_expSum w (gx * gy⁻¹) hw isPrimitive_gx_mul_gyInv
      · rw [hexp.1, hr]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
      · rw [hexp.2, hr]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_map_hom rhoC2C3 hc)
    rw [hrho_one, mul_one, mul_inv_cancel] at hg
    exact hne_xy hg.symm
  · have hc : IsConj w⁻¹ (gx * gy⁻¹) := by
      apply primitive_conj_of_expSum w⁻¹ (gx * gy⁻¹) (isPrimitive_inv hw) isPrimitive_gx_mul_gyInv
      · rw [expSum_inv, hexp.1, hr]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
      · rw [expSum_inv, hexp.2, hr]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
    obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_map_hom rhoC2C3 hc)
    rw [map_inv, hrho_one, inv_one, mul_one, mul_inv_cancel] at hg
    exact hne_xy hg.symm

private theorem theoremB1_pos_sign {n : ℕ} (hn : 2 ≤ n) (w : Word 2) (c_f : Word 2)
    (hw : IsPrimitive w)
    (he01 : expSum 0 w + expSum 1 w = -1)
    (hrho : rhoC2C3 w = rhoC2C3 c_f * rhoC2C3 (TnWord n) * (rhoC2C3 c_f)⁻¹) : False := by
  by_cases hk : 0 ≤ expSum 0 w
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, expSum 0 w = (m : ℤ) := ⟨(expSum 0 w).toNat, by omega⟩
    have hc : IsConj w ((gx * gy⁻¹) ^ m * gy⁻¹) := by
      apply primitive_conj_of_expSum w _ hw (isPrimitive_christoffel_B1 m)
      · simp [expSum_mul, expSum_pow_nat, expSum_inv, expSum_of, gx, gy, hm]
      · simp [expSum_mul, expSum_pow_nat, expSum_inv, expSum_of, gx, gy]; omega
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    have h1 : rhoC2C3 g * rhoC2C3 w * (rhoC2C3 g)⁻¹ = rhoC2C3 ((gx * gy⁻¹) ^ m * gy⁻¹) := by
      have := congrArg rhoC2C3 hg
      rwa [map_mul, map_mul, map_inv] at this
    have hgoal : rhoC2C3 (c_f⁻¹ * g⁻¹) * rhoC2C3 ((gx * gy⁻¹) ^ m * gy⁻¹) *
        (rhoC2C3 (c_f⁻¹ * g⁻¹))⁻¹ = rhoC2C3 (gx ^ n * (gy⁻¹) ^ (n + 1)) := by
      have hcf : rhoC2C3 (c_f⁻¹ * g⁻¹) = (rhoC2C3 c_f)⁻¹ * (rhoC2C3 g)⁻¹ := by simp
      rw [hcf, ← h1, hrho]
      change _ = rhoC2C3 (TnWord n)
      group
    exact AK41_B1_necklace_obstruction_all_ge2 hn m (c_f⁻¹ * g⁻¹) hgoal
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, expSum 0 w = -((m : ℤ) + 1) :=
      ⟨(-expSum 0 w - 1).toNat, by omega⟩
    have hc : IsConj w (autSwapXY ((gx * gy⁻¹) ^ m * gy⁻¹)) := by
      apply primitive_conj_of_expSum w _ hw (isPrimitive_autSwapXY (isPrimitive_christoffel_B1 m))
      · rw [(expSum_autSwapXY _).1]
        simp [expSum_mul, expSum_pow_nat, expSum_inv, expSum_of, gx, gy]; omega
      · rw [(expSum_autSwapXY _).2]
        simp [expSum_mul, expSum_pow_nat, expSum_inv, expSum_of, gx, gy]; omega
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    let dlt : Word 2 := gx * gy * gx
    have h1 : rhoC2C3 g * rhoC2C3 w * (rhoC2C3 g)⁻¹ =
        rhoC2C3 dlt * rhoC2C3 ((gx * gy⁻¹) ^ m * gy⁻¹) * (rhoC2C3 dlt)⁻¹ := by
      have h := congrArg rhoC2C3 hg
      rw [map_mul, map_mul, map_inv, rhoC2C3_autSwapXY, ← rhoC2C3_delta_eq_actA] at h
      exact h
    have hgoal : rhoC2C3 (c_f⁻¹ * g⁻¹ * dlt) * rhoC2C3 ((gx * gy⁻¹) ^ m * gy⁻¹) *
        (rhoC2C3 (c_f⁻¹ * g⁻¹ * dlt))⁻¹ = rhoC2C3 (gx ^ n * (gy⁻¹) ^ (n + 1)) := by
      have hcf : rhoC2C3 (c_f⁻¹ * g⁻¹ * dlt) =
          (rhoC2C3 c_f)⁻¹ * (rhoC2C3 g)⁻¹ * rhoC2C3 dlt := by simp
      calc rhoC2C3 (c_f⁻¹ * g⁻¹ * dlt) * rhoC2C3 ((gx * gy⁻¹) ^ m * gy⁻¹) *
            (rhoC2C3 (c_f⁻¹ * g⁻¹ * dlt))⁻¹
          = (rhoC2C3 c_f)⁻¹ * (rhoC2C3 g)⁻¹ *
              (rhoC2C3 dlt * rhoC2C3 ((gx * gy⁻¹) ^ m * gy⁻¹) * (rhoC2C3 dlt)⁻¹) *
              rhoC2C3 g * rhoC2C3 c_f := by rw [hcf]; group
        _ = (rhoC2C3 c_f)⁻¹ * (rhoC2C3 g)⁻¹ *
              (rhoC2C3 g * rhoC2C3 w * (rhoC2C3 g)⁻¹) *
              rhoC2C3 g * rhoC2C3 c_f := by rw [← h1]
        _ = rhoC2C3 (gx ^ n * (gy⁻¹) ^ (n + 1)) := by
            rw [hrho]; change _ = rhoC2C3 (TnWord n); group
    exact AK41_B1_necklace_obstruction_all_ge2 hn m (c_f⁻¹ * g⁻¹ * dlt) hgoal

theorem theoremB1 {n : ℕ} (hn : 2 ≤ n) (w : Word 2) (E : ColoredExpr)
    (hw : IsPrimitive w) (hE : evalColored n E = w) (h1 : tCount E = 1) : False := by
  rcases hfilt : E.filter (fun f => f.isT) with _ | ⟨f0, _ | ⟨f1, tail⟩⟩
  · unfold tCount at h1; rw [hfilt] at h1; cases h1
  · have hf0_T : f0.isT = true := by
      have hm : f0 ∈ E.filter (fun f => f.isT) := by rw [hfilt]; simp
      simpa using (List.mem_filter.mp hm).2
    have ht_sum : tSignedSum E = signInt f0.pos := by
      rw [tSignedSum_eq_signsSum, tSigns, hfilt]
      simp [signsSum]
    have hexp := expSum_evalColored n E
    rw [hE, ht_sum] at hexp
    have hrho := rhoC2C3_evalColored_filter_T n E
    rw [hE, hfilt] at hrho
    simp only [evalColored, mul_one, evalFactor, baseRelator, hf0_T, if_true] at hrho
    cases hpos : f0.pos
    · rw [hpos] at hrho hexp
      have hrho' : rhoC2C3 w = rhoC2C3 f0.conj * (rhoC2C3 (TnWord n))⁻¹ * (rhoC2C3 f0.conj)⁻¹ := by
        simpa [map_mul, map_inv] using hrho
      have hrho_inv : rhoC2C3 w⁻¹ = rhoC2C3 f0.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f0.conj)⁻¹ := by
        rw [map_inv, hrho']; group
      have hexp0 : expSum 0 w = rSignedSum E + (n : ℤ) * (-1) := by simpa [signInt] using hexp.1
      have hexp1 : expSum 1 w = -rSignedSum E - ((n : ℤ) + 1) * (-1) := by simpa [signInt] using hexp.2
      exact theoremB1_pos_sign hn w⁻¹ f0.conj (isPrimitive_inv hw)
        (by rw [expSum_inv, expSum_inv, hexp0, hexp1]; ring) hrho_inv
    · rw [hpos] at hrho hexp
      have hrho' : rhoC2C3 w = rhoC2C3 f0.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f0.conj)⁻¹ := by
        simpa [map_mul, map_inv] using hrho
      have hexp0 : expSum 0 w = rSignedSum E + (n : ℤ) * 1 := by simpa [signInt] using hexp.1
      have hexp1 : expSum 1 w = -rSignedSum E - ((n : ℤ) + 1) * 1 := by simpa [signInt] using hexp.2
      exact theoremB1_pos_sign hn w f0.conj hw (by rw [hexp0, hexp1]; ring) hrho'
  · unfold tCount at h1; rw [hfilt] at h1; simp at h1

-- ============================================================================
-- Section 3a: `C₂ * C₃` Exact List Algebra (`evalSyl`, `wordB`, `cycRun3`)
-- ============================================================================

def sylPerm : C2C3Syl → Equiv.Perm RedC2C3
  | .a  => actA
  | .c1 => actC
  | .c2 => actC ^ 2

def evalSyl : List C2C3Syl → Equiv.Perm RedC2C3
  | [] => 1
  | x :: xs => sylPerm x * evalSyl xs

theorem evalSyl_append (A B : List C2C3Syl) :
    evalSyl (A ++ B) = evalSyl A * evalSyl B := by
  induction A with
  | nil => simp [evalSyl]
  | cons x xs ih => simp [evalSyl, ih, mul_assoc]

theorem sylPerm_revInvSyl (x : C2C3Syl) :
    sylPerm (revInvSyl x) = (sylPerm x)⁻¹ := by
  cases x
  · simp [revInvSyl, sylPerm, actA_inv_eq]
  · simp [revInvSyl, sylPerm, actC_inv_eq]
  · simp [revInvSyl, sylPerm, actC2_inv_eq]

theorem evalSyl_revInvList (L : List C2C3Syl) :
    evalSyl (revInvList L) = (evalSyl L)⁻¹ := by
  induction L with
  | nil => simp [revInvList, evalSyl]
  | cons x xs ih =>
      unfold revInvList at ih ⊢
      rw [List.map_cons, List.reverse_cons, evalSyl_append]
      simp only [evalSyl, mul_one, ih, sylPerm_revInvSyl, mul_inv_rev]

theorem sylPerm_mem_closure (x : C2C3Syl) :
    sylPerm x ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)) := by
  let H := Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))
  have ha : actA ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hc : actC ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  cases x
  · exact ha
  · exact hc
  · exact H.pow_mem hc 2

theorem evalSyl_mem_closure (L : List C2C3Syl) :
    evalSyl L ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)) := by
  let H := Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))
  induction L with
  | nil => exact H.one_mem
  | cons x xs ih => exact H.mul_mem (sylPerm_mem_closure x) ih

theorem evalWord_evalSyl {L : List C2C3Syl} (hL : isRedC2C3 L = true) :
    evalWord (evalSyl L) = L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      rcases xs with _ | ⟨y, rest⟩
      · cases x <;> rfl
      · simp only [isRedC2C3, Bool.and_eq_true, bne_iff_ne] at hL
        have hval : (evalSyl (y :: rest) emptyRed).1 = y :: rest := ih hL.2
        unfold evalWord
        simp only [evalSyl]
        cases x
        · change actAList (evalSyl (y :: rest) emptyRed).1 = .a :: y :: rest
          rw [hval]
          cases y
          · exact absurd rfl hL.1
          · rfl
          · rfl
        · change actCList (evalSyl (y :: rest) emptyRed).1 = .c1 :: y :: rest
          rw [hval]
          cases y
          · rfl
          · exact absurd rfl hL.1
          · exact absurd rfl hL.1
        · change actCList (actCList (evalSyl (y :: rest) emptyRed).1) = .c2 :: y :: rest
          rw [hval]
          cases y
          · rfl
          · exact absurd rfl hL.1
          · exact absurd rfl hL.1

theorem evalSyl_actAList {L : List C2C3Syl} (_hL : isRedC2C3 L = true) :
    evalSyl (actAList L) = actA * evalSyl L := by
  rcases L with _ | ⟨x, rest⟩
  · rfl
  · cases x
    · simp only [actAList, evalSyl, sylPerm]
      calc evalSyl rest = (actA * actA) * evalSyl rest := by rw [actA_sq, one_mul]
        _ = actA * (actA * evalSyl rest) := by group
    · rfl
    · rfl

theorem evalSyl_actCList {L : List C2C3Syl} (_hL : isRedC2C3 L = true) :
    evalSyl (actCList L) = actC * evalSyl L := by
  rcases L with _ | ⟨x, rest⟩
  · rfl
  · cases x
    · rfl
    · simp only [actCList, evalSyl, sylPerm, sq, mul_assoc]
    · simp only [actCList, evalSyl, sylPerm]
      calc evalSyl rest = actC ^ 3 * evalSyl rest := by rw [actC_cube, one_mul]
        _ = actC * (actC ^ 2 * evalSyl rest) := by group

private theorem evalSyl_apply_closure {u : Equiv.Perm RedC2C3}
    (hu : u ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))) :
    ∀ s : RedC2C3, evalSyl (u s).1 = u * evalSyl s.1 := by
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hu
  · intro g hg s
    rcases Set.mem_insert_iff.mp hg with rfl | hg2
    · exact evalSyl_actAList s.2
    · have hgc : g = actC := Set.mem_singleton_iff.mp hg2
      subst hgc
      exact evalSyl_actCList s.2
  · intro s; simp
  · intro g1 g2 _ _ ih1 ih2 s
    change evalSyl (g1 (g2 s)).1 = (g1 * g2) * evalSyl s.1
    rw [ih1 (g2 s), ih2 s, mul_assoc]
  · intro g _ ih s
    have h1 := ih (g⁻¹ s)
    have hgg : g (g⁻¹ s) = s := by change (g * g⁻¹) s = s; rw [mul_inv_cancel]; rfl
    rw [hgg] at h1
    calc evalSyl (g⁻¹ s).1 = g⁻¹ * (g * evalSyl (g⁻¹ s).1) := by group
      _ = g⁻¹ * evalSyl s.1 := by rw [← h1]

theorem evalSyl_evalWord {u : Equiv.Perm RedC2C3}
    (hu : u ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))) :
    evalSyl (evalWord u) = u := by
  simpa [evalWord, evalSyl] using evalSyl_apply_closure hu emptyRed

def cSyl (b : Bool) : C2C3Syl := if b then .c2 else .c1

def wordB : List Bool → List C2C3Syl
  | [] => []
  | b :: bs => cSyl b :: .a :: wordB bs

theorem wordB_append (E₁ E₂ : List Bool) :
    wordB (E₁ ++ E₂) = wordB E₁ ++ wordB E₂ := by
  induction E₁ with
  | nil => rfl
  | cons b bs ih => simp [wordB, ih]

theorem isRedC2C3_wordB : ∀ E : List Bool, isRedC2C3 (wordB E) = true
  | [] => rfl
  | [b] => by cases b <;> rfl
  | b₁ :: b₂ :: bs => by
      have ih := isRedC2C3_wordB (b₂ :: bs)
      cases b₁ <;> cases b₂ <;> simpa [wordB, cSyl, isRedC2C3, isASyl] using ih

theorem cResidues_wordB : ∀ E : List Bool, cResidues (wordB E) = E
  | [] => rfl
  | b :: bs => by cases b <;> simp [wordB, cSyl, cResidues, cResidues_wordB bs]

private theorem wordB_cons_snoc (b₀ : Bool) (bs : List Bool) :
    ∃ mid, wordB (b₀ :: bs) = cSyl b₀ :: (mid ++ [.a]) := by
  induction bs generalizing b₀ with
  | nil => exact ⟨[], rfl⟩
  | cons b₁ bs' ih =>
      obtain ⟨m', hm'⟩ := ih b₁
      refine ⟨.a :: cSyl b₁ :: m', ?_⟩
      simp only [wordB] at hm' ⊢
      rw [hm']
      simp

theorem cycRedC2C3_wordB {E : List Bool} (hE : E ≠ []) :
    cycRedC2C3 (wordB E) = E := by
  rcases E with _ | ⟨b₀, bs⟩
  · exact absurd rfl hE
  · obtain ⟨mid, hmid⟩ := wordB_cons_snoc b₀ bs
    have hnone : cycRedC2C3 (wordB (b₀ :: bs)) = cResidues (wordB (b₀ :: bs)) := by
      cases b₀
      · exact cycRedC2C3_step_none (by rw [hmid, cycStepC2C3_snoc]; rfl)
      · exact cycRedC2C3_step_none (by rw [hmid, cycStepC2C3_snoc]; rfl)
    rw [hnone, cResidues_wordB]

def run3Chain : List Bool → ℕ
  | x :: y :: z :: rest => (if x == y && y == z then 1 else 0) + run3Chain (y :: z :: rest)
  | _ => 0

def cycRun3 : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | [_, _] => 0
  | a :: b :: c :: rest => run3Chain (a :: b :: c :: rest ++ [a, b])

theorem run3Chain_split (u : List Bool) (x y : Bool) (v : List Bool) :
    run3Chain (u ++ x :: y :: v) = run3Chain (u ++ [x, y]) + run3Chain (x :: y :: v) := by
  induction u with
  | nil => simp [run3Chain]
  | cons a us ih =>
      rcases us with _ | ⟨a2, us'⟩
      · rcases v with _ | ⟨z, vs⟩ <;> simp [run3Chain]
      · rcases us' with _ | ⟨a3, tl⟩
        · simp only [List.cons_append, List.nil_append, run3Chain] at ih ⊢
          omega
        · simp only [List.cons_append, run3Chain] at ih ⊢
          omega

theorem cycRun3_rot_one (a : Bool) (bs : List Bool) :
    cycRun3 (bs ++ [a]) = cycRun3 (a :: bs) := by
  rcases bs with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · rfl
  · rfl
  · have hL : cycRun3 (b :: c :: rest ++ [a]) = run3Chain ((b :: c :: rest) ++ a :: [b, c]) := by
      rcases rest with _ | ⟨d, rs⟩ <;> simp [cycRun3, List.append_assoc]
    have hR : run3Chain ([a] ++ b :: c :: (rest ++ [a, b])) = cycRun3 (a :: b :: c :: rest) := by
      simp [cycRun3]
    calc cycRun3 (b :: c :: rest ++ [a])
        = run3Chain ((b :: c :: rest) ++ a :: [b, c]) := hL
      _ = run3Chain ((b :: c :: rest) ++ [a, b]) + run3Chain [a, b, c] :=
          run3Chain_split (b :: c :: rest) a b [c]
      _ = run3Chain [a, b, c] + run3Chain (b :: c :: (rest ++ [a, b])) := by
          simp only [List.cons_append]; omega
      _ = run3Chain ([a] ++ b :: c :: (rest ++ [a, b])) :=
          (run3Chain_split [a] b c (rest ++ [a, b])).symm
      _ = cycRun3 (a :: b :: c :: rest) := hR

theorem cycRun3_append_rot (p s : List Bool) :
    cycRun3 (s ++ p) = cycRun3 (p ++ s) := by
  induction p generalizing s with
  | nil => simp
  | cons a as ih =>
      have h1 : s ++ a :: as = (s ++ [a]) ++ as := by simp
      rw [h1, ih (s ++ [a])]
      simpa [List.append_assoc] using cycRun3_rot_one a (as ++ s)

theorem cycRun3_of_isRotEqv {u v : List Bool} (h : IsRotEqv u v) :
    cycRun3 u = cycRun3 v := by
  induction h with
  | rel _ _ hr =>
      obtain ⟨p, s, rfl, rfl⟩ := hr
      exact (cycRun3_append_rot p s).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem isRotEqv_length {α : Type*} {u v : List α} (h : IsRotEqv u v) :
    u.length = v.length := by
  induction h with
  | rel _ _ hr =>
      obtain ⟨p, s, rfl, rfl⟩ := hr
      simp [Nat.add_comm]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem run3Chain_ge_of_infix_triple (u v : List Bool) (x : Bool) :
    1 ≤ run3Chain (u ++ [x, x, x] ++ v) := by
  induction u with
  | nil => cases x <;> simp [run3Chain]
  | cons a us ih =>
      rcases us with _ | ⟨b, us'⟩
      · cases a <;> cases x <;> simp [run3Chain]
      · rcases us' with _ | ⟨c, tl⟩
        · simp only [List.cons_append, List.nil_append, run3Chain] at ih ⊢
          omega
        · simp only [List.cons_append, run3Chain] at ih ⊢
          omega

theorem cycRun3_pos_of_triple (u v : List Bool) (x : Bool) :
    1 ≤ cycRun3 (u ++ [x, x, x] ++ v) := by
  rcases hL : (u ++ [x, x, x] ++ v) with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · have hl := congrArg List.length hL; simp at hl
  · have hl := congrArg List.length hL; simp at hl; omega
  · have hl := congrArg List.length hL; simp at hl; omega
  · rw [cycRun3, ← hL]
    simpa [List.append_assoc] using run3Chain_ge_of_infix_triple u (v ++ [a, b]) x

theorem run3Chain_rep_true_false :
    ∀ (k : ℕ) (tail : List Bool),
      run3Chain (repL k [true, false] ++ (false :: true :: tail)) =
        run3Chain (false :: true :: tail)
  | 0, _ => rfl
  | k + 1, tail => by
      have ih := run3Chain_rep_true_false k tail
      have hstep : run3Chain (repL (k + 1) [true, false] ++ (false :: true :: tail)) =
          run3Chain (repL k [true, false] ++ (false :: true :: tail)) := by
        rcases k with _ | k' <;> simp [repL, run3Chain]
      rw [hstep, ih]

theorem cycRun3_wPos_succ_zero (m : ℕ) :
    cycRun3 (repL (m + 2) [true, false] ++ [false] ++ repL (m + 1) [true, false] ++ [false]) = 0 := by
  have hhead : repL (m + 2) [true, false] ++ [false] ++ repL (m + 1) [true, false] ++ [false] =
      true :: false :: true ::
        (false :: repL m [true, false] ++ [false] ++ repL (m + 1) [true, false] ++ [false]) := by
    simp [repL, List.append_assoc]
  rw [hhead, cycRun3]
  have hbody : (true :: false :: true ::
        (false :: repL m [true, false] ++ [false] ++ repL (m + 1) [true, false] ++ [false])) ++
        [true, false] =
      repL (m + 2) [true, false] ++
        (false :: true :: (false :: repL m [true, false] ++ [false, true, false])) := by
    simp [repL, List.append_assoc]
  rw [hbody, run3Chain_rep_true_false (m + 2)]
  have hmid : false :: true :: (false :: repL m [true, false] ++ [false, true, false]) =
      false :: (repL (m + 1) [true, false] ++ (false :: true :: [false])) := by
    simp [repL]
  rw [hmid]
  rcases m with _ | m'
  · rfl
  · have hstep : run3Chain (false :: (repL (m' + 2) [true, false] ++ [false, true, false])) =
        run3Chain (repL (m' + 2) [true, false] ++ (false :: true :: [false])) := by
      simp [repL, run3Chain]
    rw [hstep, run3Chain_rep_true_false (m' + 2)]
    rfl



-- ============================================================================
-- Section 3b: `cSyl` Group Algebra, `dualNecklace`, `IsRot1`, and `bridge_trichotomy`
-- ============================================================================

theorem actC_mul_actC2 : actC * actC ^ 2 = 1 := by
  calc actC * actC ^ 2 = actC ^ 3 := by group
    _ = 1 := actC_cube

theorem actC2_mul_actC : actC ^ 2 * actC = 1 := by
  calc actC ^ 2 * actC = actC ^ 3 := by group
    _ = 1 := actC_cube

theorem actC_mul_actC : actC * actC = actC ^ 2 := sq actC

theorem actC2_mul_actC2 : actC ^ 2 * actC ^ 2 = actC := by
  calc actC ^ 2 * actC ^ 2 = actC ^ 3 * actC := by group
    _ = actC := by rw [actC_cube, one_mul]

theorem cSyl_mul_not (b : Bool) :
    sylPerm (cSyl b) * sylPerm (cSyl (!b)) = 1 := by
  cases b
  · exact actC_mul_actC2
  · exact actC2_mul_actC

theorem cSyl_mul_self (b : Bool) :
    sylPerm (cSyl b) * sylPerm (cSyl b) = sylPerm (cSyl (!b)) := by
  cases b
  · exact actC_mul_actC
  · exact actC2_mul_actC2

theorem cSyl_inv (b : Bool) :
    (sylPerm (cSyl b))⁻¹ = sylPerm (cSyl (!b)) :=
  inv_eq_of_mul_eq_one_right (cSyl_mul_not b)

theorem revInvSyl_cSyl (b : Bool) :
    revInvSyl (cSyl b) = cSyl (!b) := by
  cases b <;> rfl

@[simp] theorem sylPerm_a : sylPerm .a = actA := rfl

theorem evalSyl_wordB_singleton (b : Bool) :
    evalSyl (wordB [b]) = sylPerm (cSyl b) * actA := by
  simp [wordB, evalSyl]

def dualNecklace (E : List Bool) : List Bool :=
  (E.reverse).map (!·)

theorem dualNecklace_length (E : List Bool) :
    (dualNecklace E).length = E.length := by
  simp [dualNecklace]

theorem dualNecklace_append (E₁ E₂ : List Bool) :
    dualNecklace (E₁ ++ E₂) = dualNecklace E₂ ++ dualNecklace E₁ := by
  simp [dualNecklace, List.map_append]

theorem dualNecklace_involutive (E : List Bool) :
    dualNecklace (dualNecklace E) = E := by
  unfold dualNecklace
  rw [← List.map_reverse, List.reverse_reverse, List.map_map]
  have hid : ((!·) ∘ (!·) : Bool → Bool) = id := by funext b; cases b <;> rfl
  rw [hid, List.map_id]

theorem actA_conj_wordB (E : List Bool) :
    actA * evalSyl (wordB E) * actA⁻¹ = (evalSyl (wordB (dualNecklace E)))⁻¹ := by
  induction E with
  | nil => simp [wordB, evalSyl, dualNecklace]
  | cons b bs ih =>
      have hd : dualNecklace (b :: bs) = dualNecklace bs ++ [!b] := by
        simp [dualNecklace]
      rw [hd, wordB_append, evalSyl_append, mul_inv_rev, ← ih]
      rw [evalSyl_wordB_singleton, mul_inv_rev, actA_inv_eq, cSyl_inv]
      simp only [Bool.not_not, wordB, evalSyl, sylPerm]
      calc actA * (sylPerm (cSyl b) * (actA * evalSyl (wordB bs))) * actA
          = (actA * sylPerm (cSyl b)) * (actA * evalSyl (wordB bs) * actA) := by group

theorem evalSyl_wordB_rep_true (k : ℕ) :
    evalSyl (wordB (List.replicate k true)) = permX ^ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, pow_succ']
      change sylPerm .c2 * (actA * evalSyl (wordB (List.replicate m true))) =
        permX * permX ^ m
      rw [ih]
      unfold sylPerm permX
      group

theorem evalSyl_wordB_rep_false (k : ℕ) :
    evalSyl (wordB (List.replicate k false)) = (permY⁻¹) ^ k := by
  have hy_inv : permY⁻¹ = actC * actA := by
    unfold permY
    apply inv_eq_of_mul_eq_one_right
    calc (actA * actC ^ 2) * (actC * actA)
        = actA * actC ^ 3 * actA := by group
      _ = actA * actA := by rw [actC_cube, mul_one]
      _ = 1 := actA_sq
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [List.replicate_succ, pow_succ']
      change sylPerm .c1 * (actA * evalSyl (wordB (List.replicate m false))) =
        permY⁻¹ * (permY⁻¹) ^ m
      rw [ih, hy_inv]
      unfold sylPerm
      group

theorem rhoC2C3_TnWord_wordB (n : ℕ) :
    rhoC2C3 (TnWord n) =
      evalSyl (wordB (List.replicate n true ++ List.replicate (n + 1) false)) := by
  unfold TnWord
  rw [wordB_append, evalSyl_append, evalSyl_wordB_rep_true, evalSyl_wordB_rep_false]
  simp [map_mul, map_pow, map_inv, rhoC2C3_gx, rhoC2C3_gy]

theorem dualNecklace_rep_append (a b : ℕ) :
    dualNecklace (List.replicate a true ++ List.replicate b false) =
      List.replicate b true ++ List.replicate a false := by
  unfold dualNecklace
  rw [List.reverse_append, List.reverse_replicate, List.reverse_replicate,
    List.map_append, List.map_replicate, List.map_replicate]
  rfl

theorem rhoC2C3_TnWord_inv_wordB (n : ℕ) :
    (rhoC2C3 (TnWord n))⁻¹ =
      actA * evalSyl (wordB (List.replicate (n + 1) true ++ List.replicate n false)) * actA⁻¹ := by
  rw [actA_conj_wordB, dualNecklace_rep_append, ← rhoC2C3_TnWord_wordB]

def evalList : List C2C3Syl → List C2C3Syl
  | [] => []
  | .a  :: xs => actAList (evalList xs)
  | .c1 :: xs => actCList (evalList xs)
  | .c2 :: xs => actCList (actCList (evalList xs))

theorem evalWord_evalSyl_eq_evalList (L : List C2C3Syl) :
    evalWord (evalSyl L) = evalList L := by
  unfold evalWord
  induction L with
  | nil => rfl
  | cons x xs ih =>
      cases x
      · change actAList (evalSyl xs emptyRed).1 = actAList (evalList xs)
        rw [ih]
      · change actCList (evalSyl xs emptyRed).1 = actCList (evalList xs)
        rw [ih]
      · change actCList (actCList (evalSyl xs emptyRed).1) = actCList (actCList (evalList xs))
        rw [ih]

def IsRot1 {α : Type*} (u v : List α) : Prop :=
  ∃ p s : List α, u = p ++ s ∧ v = s ++ p

theorem IsRot1.refl {α : Type*} (u : List α) : IsRot1 u u :=
  ⟨[], u, rfl, by simp⟩

theorem IsRot1.symm {α : Type*} {u v : List α} (h : IsRot1 u v) : IsRot1 v u := by
  obtain ⟨p, s, h1, h2⟩ := h
  exact ⟨s, p, h2, h1⟩

theorem IsRot1.trans {α : Type*} {u v w : List α} (h1 : IsRot1 u v) (h2 : IsRot1 v w) :
    IsRot1 u w := by
  obtain ⟨p, s, rfl, heq1⟩ := h1
  obtain ⟨q, t, heq2, rfl⟩ := h2
  have hsp : s ++ p = q ++ t := heq1.symm.trans heq2
  rcases List.append_eq_append_iff.mp hsp with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact ⟨m, t ++ s, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · exact ⟨p ++ q, m, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem IsRot1.length_eq {α : Type*} {u v : List α} (h : IsRot1 u v) :
    u.length = v.length := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  simp [Nat.add_comm]

theorem IsRot1.ne_nil {α : Type*} {u v : List α} (h : IsRot1 u v) (hv : v ≠ []) : u ≠ [] := by
  intro hu
  have hl := h.length_eq
  rw [hu] at hl
  exact hv (List.eq_nil_of_length_eq_zero hl.symm)

theorem IsRot1.to_isRotEqv {α : Type*} {u v : List α} (h : IsRot1 u v) : IsRotEqv u v :=
  Relation.EqvGen.rel _ _ h

theorem IsRot1.dualNecklace_rot {u v : List Bool} (h : IsRot1 u v) :
    IsRot1 (dualNecklace u) (dualNecklace v) := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact ⟨dualNecklace s, dualNecklace p, dualNecklace_append p s, dualNecklace_append s p⟩

def splitSnoc {α : Type*} : List α → Option (List α × α)
  | [] => none
  | [x] => some ([], x)
  | x :: y :: xs =>
      match splitSnoc (y :: xs) with
      | none => none
      | some (init, last) => some (x :: init, last)

theorem splitSnoc_spec {α : Type*} :
    ∀ (L : List α), L ≠ [] → ∃ init last, splitSnoc L = some (init, last) ∧ L = init ++ [last]
  | [], h => absurd rfl h
  | [x], _ => ⟨[], x, rfl, rfl⟩
  | x :: y :: xs, _ => by
      obtain ⟨init, last, hs, heq⟩ := splitSnoc_spec (y :: xs) (by simp)
      refine ⟨x :: init, last, ?_, ?_⟩
      · simp [splitSnoc, hs]
      · simp [heq]

def evalAlt (p : Bool) (E : List Bool) : Equiv.Perm RedC2C3 :=
  if p then actA * evalSyl (wordB E) * actA⁻¹ else evalSyl (wordB E)

theorem evalAlt_mem_closure (p : Bool) (E : List Bool) :
    evalAlt p E ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)) := by
  let H := Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))
  have ha : actA ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  unfold evalAlt
  cases p
  · exact evalSyl_mem_closure _
  · exact H.mul_mem (H.mul_mem ha (evalSyl_mem_closure _)) (H.inv_mem ha)

def rotStepRight (p : Bool) (E : List Bool) (g : C2C3Syl) : Option (Bool × List Bool) :=
  match g with
  | .a => some (!p, E)
  | .c1 =>
      if p then
        match splitSnoc E with
        | some (init, false) => some (false, false :: init)
        | _ => none
      else
        match E with
        | true :: erest => some (true, erest ++ [true])
        | _ => none
  | .c2 =>
      if p then
        match splitSnoc E with
        | some (init, true) => some (false, true :: init)
        | _ => none
      else
        match E with
        | false :: erest => some (true, erest ++ [false])
        | _ => none

theorem rotStepRight_some {p p' : Bool} {E E' : List Bool} {g : C2C3Syl}
    (hE : E ≠ []) (hs : rotStepRight p E g = some (p', E')) :
    IsRot1 E' E ∧ E' ≠ [] ∧
      sylPerm g * evalAlt p E * (sylPerm g)⁻¹ = evalAlt p' E' := by
  cases g
  · simp only [rotStepRight, Option.some.injEq, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    refine ⟨IsRot1.refl E, hE, ?_⟩
    cases p <;> simp only [evalAlt, sylPerm, actA_inv_eq, Bool.not_false, Bool.not_true]
    · rfl
    · calc actA * (actA * evalSyl (wordB E) * actA) * actA
          = (actA * actA) * evalSyl (wordB E) * (actA * actA) := by group
        _ = evalSyl (wordB E) := by rw [actA_sq, one_mul, mul_one]
  · -- g = .c1
    cases p
    · rcases E with _ | ⟨_ | _, erest⟩ <;> simp [rotStepRight] at hs
      rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨erest, [true], rfl, rfl⟩, by simp, ?_⟩
      simp only [evalAlt, wordB_append, wordB, evalSyl_append, evalSyl, cSyl, sylPerm,
        actA_inv_eq, actC_inv_eq, mul_one]
      calc actC * (actC ^ 2 * (actA * evalSyl (wordB erest))) * actC ^ 2
          = (actC * actC ^ 2) * actA * evalSyl (wordB erest) * actC ^ 2 * (actA * actA) := by
              rw [actA_sq]; group
        _ = actA * (evalSyl (wordB erest) * (actC ^ 2 * actA)) * actA := by
              rw [actC_mul_actC2]; group
    · obtain ⟨init, last, hsp, heqE⟩ := splitSnoc_spec E hE
      cases last <;> simp [rotStepRight, hsp] at hs
      rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨[false], init, rfl, heqE⟩, by simp, ?_⟩
      rw [heqE]
      simp only [evalAlt, wordB_append, wordB, evalSyl_append, evalSyl, cSyl, sylPerm,
        actA_inv_eq, actC_inv_eq, mul_one]
      calc actC * (actA * (evalSyl (wordB init) * (actC * actA)) * actA) * actC ^ 2
          = actC * actA * evalSyl (wordB init) * actC * (actA * actA) * actC ^ 2 := by group
        _ = actC * (actA * evalSyl (wordB init)) * (actC * actC ^ 2) := by rw [actA_sq]; group
        _ = actC * (actA * evalSyl (wordB init)) := by rw [actC_mul_actC2, mul_one]
  · -- g = .c2
    cases p
    · rcases E with _ | ⟨_ | _, erest⟩ <;> simp [rotStepRight] at hs
      rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨erest, [false], rfl, rfl⟩, by simp, ?_⟩
      simp only [evalAlt, wordB_append, wordB, evalSyl_append, evalSyl, cSyl, sylPerm,
        actA_inv_eq, actC2_inv_eq, mul_one]
      calc actC ^ 2 * (actC * (actA * evalSyl (wordB erest))) * actC
          = (actC ^ 2 * actC) * actA * evalSyl (wordB erest) * actC * (actA * actA) := by
              rw [actA_sq]; group
        _ = actA * (evalSyl (wordB erest) * (actC * actA)) * actA := by
              rw [actC2_mul_actC]; group
    · obtain ⟨init, last, hsp, heqE⟩ := splitSnoc_spec E hE
      cases last <;> simp [rotStepRight, hsp] at hs
      rcases hs with ⟨rfl, rfl⟩
      refine ⟨⟨[true], init, rfl, heqE⟩, by simp, ?_⟩
      rw [heqE]
      simp only [evalAlt, wordB_append, wordB, evalSyl_append, evalSyl, cSyl, sylPerm,
        actA_inv_eq, actC2_inv_eq, mul_one]
      calc actC ^ 2 * (actA * (evalSyl (wordB init) * (actC ^ 2 * actA)) * actA) * actC
          = actC ^ 2 * actA * evalSyl (wordB init) * actC ^ 2 * (actA * actA) * actC := by group
        _ = actC ^ 2 * (actA * evalSyl (wordB init)) * (actC ^ 2 * actC) := by
              rw [actA_sq]; group
        _ = actC ^ 2 * (actA * evalSyl (wordB init)) := by rw [actC2_mul_actC, mul_one]

theorem rotStepRight_none_false {E : List Bool} {bg : Bool}
    (hE : E ≠ []) (hnone : rotStepRight false E (cSyl bg) = none) :
    ∃ erest, E = bg :: erest ∧
      sylPerm (cSyl bg) * evalAlt false E * (sylPerm (cSyl bg))⁻¹ =
        evalSyl ([cSyl (!bg), .a] ++ wordB erest ++ [cSyl (!bg)]) := by
  rcases E with _ | ⟨e0, erest⟩
  · exact absurd rfl hE
  · have he0 : bg = e0 := by
      cases bg <;> cases e0 <;> simp [cSyl, rotStepRight] at hnone ⊢
    subst he0
    refine ⟨erest, rfl, ?_⟩
    simp only [evalAlt, Bool.false_eq_true, if_false, evalSyl_append, evalSyl, wordB,
      sylPerm_a, cSyl_inv, mul_one]
    calc sylPerm (cSyl bg) * (sylPerm (cSyl bg) * (actA * evalSyl (wordB erest))) *
          sylPerm (cSyl (!bg))
        = (sylPerm (cSyl bg) * sylPerm (cSyl bg)) *
            (actA * (evalSyl (wordB erest) * sylPerm (cSyl (!bg)))) := by group
      _ = sylPerm (cSyl (!bg)) * (actA * (evalSyl (wordB erest) * sylPerm (cSyl (!bg)))) := by
          rw [cSyl_mul_self]

theorem rotStepRight_none_true {E : List Bool} {bg : Bool}
    (hE : E ≠ []) (hnone : rotStepRight true E (cSyl bg) = none) :
    ∃ init, E = init ++ [!bg] ∧
      sylPerm (cSyl bg) * evalAlt true E * (sylPerm (cSyl bg))⁻¹ =
        evalSyl ([cSyl bg, .a] ++ wordB init ++ [cSyl bg]) := by
  obtain ⟨init, last, hsp, heqE⟩ := splitSnoc_spec E hE
  have hlast : last = !bg := by
    cases bg <;> cases last <;> simp [cSyl, rotStepRight, hsp] at hnone ⊢
  subst hlast
  refine ⟨init, heqE, ?_⟩
  rw [heqE]
  simp only [evalAlt, if_true, wordB_append, wordB, evalSyl_append, evalSyl, sylPerm_a,
    actA_inv_eq, cSyl_inv, mul_one]
  calc sylPerm (cSyl bg) *
        (actA * (evalSyl (wordB init) * (sylPerm (cSyl (!bg)) * actA)) * actA) *
        sylPerm (cSyl (!bg))
      = sylPerm (cSyl bg) * actA * evalSyl (wordB init) * sylPerm (cSyl (!bg)) *
          (actA * actA) * sylPerm (cSyl (!bg)) := by group
    _ = sylPerm (cSyl bg) * (actA * (evalSyl (wordB init) *
          (sylPerm (cSyl (!bg)) * sylPerm (cSyl (!bg))))) := by rw [actA_sq]; group
    _ = sylPerm (cSyl bg) * (actA * (evalSyl (wordB init) * sylPerm (cSyl bg))) := by
        rw [cSyl_mul_self (!bg), Bool.not_not]

private theorem cSyl_not_mul (b : Bool) :
    sylPerm (cSyl (!b)) * sylPerm (cSyl b) = 1 := by
  cases b
  · exact actC2_mul_actC
  · exact actC_mul_actC2

private theorem one_cSyl_bridge (p q bg : Bool) (EU EV : List Bool)
    (hEU : EU ≠ []) (hEV : EV ≠ [])
    (hnU : rotStepRight p EU (cSyl (!bg)) = none)
    (hnV : rotStepRight q EV (cSyl bg) = none) :
    ∃ (K : Equiv.Perm RedC2C3) (EU' EV' : List Bool),
      K ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)) ∧
      IsRot1 EU' EU ∧ IsRot1 EV' EV ∧
      (K * (evalAlt p EU * sylPerm (cSyl bg) * evalAlt q EV * (sylPerm (cSyl bg))⁻¹) * K⁻¹ =
         evalSyl (wordB (EU' ++ EV')) ∨
       K * (evalAlt p EU * sylPerm (cSyl bg) * evalAlt q EV * (sylPerm (cSyl bg))⁻¹) * K⁻¹ =
         evalSyl (wordB EU') * actA * evalSyl (wordB EV') * actA⁻¹) := by
  let H := Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))
  have ha : actA ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  cases p <;> cases q
  · -- (false, false)
    obtain ⟨u_rest, rfl, _⟩ := rotStepRight_none_false hEU hnU
    obtain ⟨v_rest, rfl, _⟩ := rotStepRight_none_false hEV hnV
    refine ⟨actA * sylPerm (cSyl bg), u_rest ++ [!bg], v_rest ++ [bg],
      H.mul_mem ha (sylPerm_mem_closure _),
      ⟨u_rest, [!bg], rfl, rfl⟩, ⟨v_rest, [bg], rfl, rfl⟩, Or.inl ?_⟩
    simp only [evalAlt, Bool.false_eq_true, if_false, wordB_append, wordB, evalSyl_append,
      evalSyl, sylPerm_a, mul_inv_rev, actA_inv_eq, cSyl_inv, mul_one]
    calc (actA * sylPerm (cSyl bg)) *
          (sylPerm (cSyl (!bg)) * (actA * evalSyl (wordB u_rest)) * sylPerm (cSyl bg) *
            (sylPerm (cSyl bg) * (actA * evalSyl (wordB v_rest))) * sylPerm (cSyl (!bg))) *
          (sylPerm (cSyl (!bg)) * actA)
        = actA * (sylPerm (cSyl bg) * sylPerm (cSyl (!bg))) * actA * evalSyl (wordB u_rest) *
            (sylPerm (cSyl bg) * sylPerm (cSyl bg)) * actA * evalSyl (wordB v_rest) *
            (sylPerm (cSyl (!bg)) * sylPerm (cSyl (!bg))) * actA := by group
      _ = (actA * actA) * evalSyl (wordB u_rest) * sylPerm (cSyl (!bg)) * actA *
            (evalSyl (wordB v_rest) * (sylPerm (cSyl bg) * actA)) := by
          rw [cSyl_mul_not bg, cSyl_mul_self bg, cSyl_mul_self (!bg), Bool.not_not]; group
      _ = evalSyl (wordB u_rest) * (sylPerm (cSyl (!bg)) * actA) *
            (evalSyl (wordB v_rest) * (sylPerm (cSyl bg) * actA)) := by rw [actA_sq]; group
  · -- (false, true)
    obtain ⟨u_rest, rfl, _⟩ := rotStepRight_none_false hEU hnU
    obtain ⟨v_init, rfl, _⟩ := rotStepRight_none_true hEV hnV
    refine ⟨actA * sylPerm (cSyl bg), u_rest ++ [!bg], (!bg) :: v_init,
      H.mul_mem ha (sylPerm_mem_closure _),
      ⟨u_rest, [!bg], rfl, rfl⟩, ⟨[!bg], v_init, rfl, rfl⟩, Or.inr ?_⟩
    simp only [evalAlt, Bool.false_eq_true, if_false, if_true, wordB_append, wordB,
      evalSyl_append, evalSyl, sylPerm_a, mul_inv_rev, actA_inv_eq, cSyl_inv, mul_one]
    calc (actA * sylPerm (cSyl bg)) *
          (sylPerm (cSyl (!bg)) * (actA * evalSyl (wordB u_rest)) * sylPerm (cSyl bg) *
            (actA * (evalSyl (wordB v_init) * (sylPerm (cSyl (!bg)) * actA)) * actA) *
            sylPerm (cSyl (!bg))) *
          (sylPerm (cSyl (!bg)) * actA)
        = actA * (sylPerm (cSyl bg) * sylPerm (cSyl (!bg))) * actA * evalSyl (wordB u_rest) *
            sylPerm (cSyl bg) * actA * evalSyl (wordB v_init) * sylPerm (cSyl (!bg)) *
            (actA * actA) * (sylPerm (cSyl (!bg)) * sylPerm (cSyl (!bg))) * actA := by group
      _ = (actA * actA) * evalSyl (wordB u_rest) * sylPerm (cSyl bg) * actA *
            evalSyl (wordB v_init) * (sylPerm (cSyl (!bg)) * sylPerm (cSyl bg)) * actA := by
          rw [cSyl_mul_not bg, cSyl_mul_self (!bg), Bool.not_not]
          calc actA * 1 * actA * evalSyl (wordB u_rest) * sylPerm (cSyl bg) * actA *
                evalSyl (wordB v_init) * sylPerm (cSyl (!bg)) * (actA * actA) *
                sylPerm (cSyl bg) * actA
              = actA * actA * evalSyl (wordB u_rest) * sylPerm (cSyl bg) * actA *
                  evalSyl (wordB v_init) * sylPerm (cSyl (!bg)) * 1 *
                  sylPerm (cSyl bg) * actA := by rw [mul_one, actA_sq]
            _ = _ := by group
      _ = evalSyl (wordB u_rest) * sylPerm (cSyl bg) * actA * evalSyl (wordB v_init) * actA := by
          rw [actA_sq, cSyl_not_mul bg]; group
      _ = evalSyl (wordB u_rest) * (sylPerm (cSyl (!bg)) * sylPerm (cSyl (!bg))) *
            actA * evalSyl (wordB v_init) * actA := by
          rw [cSyl_mul_self (!bg), Bool.not_not]
      _ = evalSyl (wordB u_rest) * sylPerm (cSyl (!bg)) * (actA * actA) *
            sylPerm (cSyl (!bg)) * actA * evalSyl (wordB v_init) * actA := by
          rw [actA_sq]; group
      _ = evalSyl (wordB u_rest) * (sylPerm (cSyl (!bg)) * actA) * actA *
            (sylPerm (cSyl (!bg)) * (actA * evalSyl (wordB v_init))) * actA := by group
  · -- (true, false)
    obtain ⟨u_init, heqU, _⟩ := rotStepRight_none_true hEU hnU
    rw [Bool.not_not] at heqU; subst heqU
    obtain ⟨v_rest, rfl, _⟩ := rotStepRight_none_false hEV hnV
    refine ⟨sylPerm (cSyl bg), bg :: u_init, v_rest ++ [bg],
      sylPerm_mem_closure _,
      ⟨[bg], u_init, rfl, rfl⟩, ⟨v_rest, [bg], rfl, rfl⟩, Or.inr ?_⟩
    simp only [evalAlt, Bool.false_eq_true, if_false, if_true, wordB_append, wordB,
      evalSyl_append, evalSyl, sylPerm_a, actA_inv_eq, cSyl_inv, mul_one]
    calc sylPerm (cSyl bg) *
          ((actA * (evalSyl (wordB u_init) * (sylPerm (cSyl bg) * actA)) * actA) *
            sylPerm (cSyl bg) * (sylPerm (cSyl bg) * (actA * evalSyl (wordB v_rest))) *
            sylPerm (cSyl (!bg))) *
          sylPerm (cSyl (!bg))
        = sylPerm (cSyl bg) * actA * evalSyl (wordB u_init) * sylPerm (cSyl bg) *
            (actA * actA) * (sylPerm (cSyl bg) * sylPerm (cSyl bg)) * actA *
            evalSyl (wordB v_rest) * (sylPerm (cSyl (!bg)) * sylPerm (cSyl (!bg))) := by group
      _ = sylPerm (cSyl bg) * actA * evalSyl (wordB u_init) *
            (sylPerm (cSyl bg) * sylPerm (cSyl (!bg))) * actA *
            evalSyl (wordB v_rest) * sylPerm (cSyl bg) * 1 := by
          rw [actA_sq, cSyl_mul_self bg, cSyl_mul_self (!bg), Bool.not_not]; group
      _ = sylPerm (cSyl bg) * actA * evalSyl (wordB u_init) * actA *
            evalSyl (wordB v_rest) * sylPerm (cSyl bg) * 1 := by
          rw [cSyl_mul_not bg]; group
      _ = sylPerm (cSyl bg) * actA * evalSyl (wordB u_init) * actA *
            evalSyl (wordB v_rest) * sylPerm (cSyl bg) * (actA * actA) := by
          rw [actA_sq]
      _ = sylPerm (cSyl bg) * (actA * evalSyl (wordB u_init)) * actA *
            (evalSyl (wordB v_rest) * (sylPerm (cSyl bg) * actA)) * actA := by group
  · -- (true, true)
    obtain ⟨u_init, heqU, _⟩ := rotStepRight_none_true hEU hnU
    rw [Bool.not_not] at heqU; subst heqU
    obtain ⟨v_init, rfl, _⟩ := rotStepRight_none_true hEV hnV
    refine ⟨sylPerm (cSyl bg), bg :: u_init, (!bg) :: v_init,
      sylPerm_mem_closure _,
      ⟨[bg], u_init, rfl, rfl⟩, ⟨[!bg], v_init, rfl, rfl⟩, Or.inl ?_⟩
    simp only [evalAlt, if_true, wordB_append, wordB, evalSyl_append, evalSyl, sylPerm_a,
      actA_inv_eq, cSyl_inv, mul_one]
    calc sylPerm (cSyl bg) *
          ((actA * (evalSyl (wordB u_init) * (sylPerm (cSyl bg) * actA)) * actA) *
            sylPerm (cSyl bg) *
            (actA * (evalSyl (wordB v_init) * (sylPerm (cSyl (!bg)) * actA)) * actA) *
            sylPerm (cSyl (!bg))) *
          sylPerm (cSyl (!bg))
        = sylPerm (cSyl bg) * actA * evalSyl (wordB u_init) * sylPerm (cSyl bg) *
            (actA * actA) * sylPerm (cSyl bg) * actA * evalSyl (wordB v_init) *
            sylPerm (cSyl (!bg)) * (actA * actA) *
            (sylPerm (cSyl (!bg)) * sylPerm (cSyl (!bg))) := by group
      _ = sylPerm (cSyl bg) * actA * evalSyl (wordB u_init) *
            (sylPerm (cSyl bg) * sylPerm (cSyl bg)) * actA * evalSyl (wordB v_init) *
            (sylPerm (cSyl (!bg)) * sylPerm (cSyl bg)) := by
          rw [actA_sq, cSyl_mul_self (!bg), Bool.not_not]; group
      _ = sylPerm (cSyl bg) * (actA * (evalSyl (wordB u_init) *
            (sylPerm (cSyl (!bg)) * (actA * evalSyl (wordB v_init))))) := by
          rw [cSyl_mul_self bg, cSyl_not_mul bg]; group

theorem isRedC2C3_append_of_ends {A B : List C2C3Syl}
    (hA : isRedC2C3 A = true) (hB : isRedC2C3 B = true)
    (hsep : ∀ x y, A.getLast? = some x → B.head? = some y → isASyl x ≠ isASyl y) :
    isRedC2C3 (A ++ B) = true := by
  induction A with
  | nil => exact hB
  | cons x xs ih =>
      rcases xs with _ | ⟨x2, xs'⟩
      · rcases B with _ | ⟨y, ys⟩
        · rfl
        · have hne := hsep x y rfl rfl
          simp only [List.cons_append, List.nil_append, isRedC2C3, Bool.and_eq_true, bne_iff_ne]
          exact ⟨hne, hB⟩
      · simp only [isRedC2C3, Bool.and_eq_true] at hA
        have ih' := ih hA.2 (fun z y hz hy => hsep z y (by simpa using hz) hy)
        simp only [List.cons_append, isRedC2C3, Bool.and_eq_true]
        exact ⟨hA.1, ih'⟩

theorem bridge_trichotomy :
    ∀ (len : ℕ) (p : Bool) (EU : List Bool) (q : Bool) (EV : List Bool) (G : List C2C3Syl),
      G.length = len →
      isRedC2C3 G = true →
      EU ≠ [] →
      EV ≠ [] →
      ∃ (K : Equiv.Perm RedC2C3) (EU' EV' : List Bool),
        K ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)) ∧
        IsRot1 EU' EU ∧ IsRot1 EV' EV ∧
        (K * (evalAlt p EU * evalSyl G * evalAlt q EV * (evalSyl G)⁻¹) * K⁻¹ =
           evalSyl (wordB (EU' ++ EV')) ∨
         K * (evalAlt p EU * evalSyl G * evalAlt q EV * (evalSyl G)⁻¹) * K⁻¹ =
           evalSyl (wordB EU') * actA * evalSyl (wordB EV') * actA⁻¹ ∨
         ∃ (b_u b_v b_du b_dv : Bool) (EU_sub EV_sub : List Bool) (G_mid : List C2C3Syl),
           (EU' = b_du :: EU_sub ∨ EU' = EU_sub ++ [b_du]) ∧
           (EV' = b_dv :: EV_sub ∨ EV' = EV_sub ++ [b_dv]) ∧
           G_mid ≠ [] ∧ isRedC2C3 G_mid = true ∧
           G_mid.head? = some .a ∧ G_mid.getLast? = some .a ∧
           K * (evalAlt p EU * evalSyl G * evalAlt q EV * (evalSyl G)⁻¹) * K⁻¹ =
             evalSyl (([cSyl b_u, .a] ++ wordB EU_sub ++ [cSyl b_u]) ++ G_mid ++
               ([cSyl b_v, .a] ++ wordB EV_sub ++ [cSyl b_v]) ++ revInvList G_mid)) := by
  intro len
  refine Nat.strongRecOn len (fun len ih p EU q EV G hlen hG_red hEU hEV => ?_)
  let H := Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))
  have ha : actA ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  rcases hsnoc : splitSnoc G with _ | ⟨⟨g_init, g_last⟩⟩
  · have hG_nil : G = [] := by
      by_contra hne
      obtain ⟨i0, l0, hs0, _⟩ := splitSnoc_spec G hne
      rw [hsnoc] at hs0; cases hs0
    subst hG_nil
    simp only [evalSyl, mul_one, inv_one]
    cases p <;> cases q
    · exact ⟨1, EU, EV, H.one_mem, IsRot1.refl _, IsRot1.refl _,
        Or.inl (by simp [evalAlt, wordB_append, evalSyl_append])⟩
    · exact ⟨1, EU, EV, H.one_mem, IsRot1.refl _, IsRot1.refl _,
        Or.inr (Or.inl (by simp [evalAlt, mul_assoc]))⟩
    · refine ⟨actA, EU, EV, ha, IsRot1.refl _, IsRot1.refl _, Or.inr (Or.inl ?_)⟩
      simp only [evalAlt, actA_inv_eq]
      calc actA * ((actA * evalSyl (wordB EU) * actA) * evalSyl (wordB EV)) * actA
          = (actA * actA) * evalSyl (wordB EU) * actA * evalSyl (wordB EV) * actA := by group
        _ = evalSyl (wordB EU) * actA * evalSyl (wordB EV) * actA := by rw [actA_sq]; group
    · refine ⟨actA, EU, EV, ha, IsRot1.refl _, IsRot1.refl _, Or.inl ?_⟩
      simp only [evalAlt, wordB_append, evalSyl_append, actA_inv_eq]
      calc actA * ((actA * evalSyl (wordB EU) * actA) * (actA * evalSyl (wordB EV) * actA)) * actA
          = (actA * actA) * evalSyl (wordB EU) * (actA * actA) *
              evalSyl (wordB EV) * (actA * actA) := by group
        _ = evalSyl (wordB EU) * evalSyl (wordB EV) := by rw [actA_sq]; group
  · have hG_ne : G ≠ [] := by
      intro h0; subst h0; cases hsnoc
    obtain ⟨g_init', g_last', hsp', hG_eq⟩ := splitSnoc_spec G hG_ne
    rw [hsnoc] at hsp'
    simp only [Option.some.injEq, Prod.mk.injEq] at hsp'
    rcases hsp' with ⟨rfl, rfl⟩
    cases hrV : rotStepRight q EV g_last with
    | some qEV' =>
        rcases qEV' with ⟨q', EV'⟩
        obtain ⟨hrotV, hEV'_ne, heqV⟩ := rotStepRight_some hEV hrV
        have hg_init_red : isRedC2C3 g_init = true := by
          rw [hG_eq, isRedC2C3_append_singleton] at hG_red
          simp only [Bool.and_eq_true] at hG_red
          exact hG_red.1
        have hlt : g_init.length < len := by
          rw [← hlen, hG_eq, List.length_append]; simp
        have hrew : evalAlt p EU * evalSyl G * evalAlt q EV * (evalSyl G)⁻¹ =
            evalAlt p EU * evalSyl g_init * evalAlt q' EV' * (evalSyl g_init)⁻¹ := by
          rw [hG_eq, evalSyl_append]
          simp only [evalSyl, mul_one, mul_inv_rev]
          calc evalAlt p EU * (evalSyl g_init * sylPerm g_last) * evalAlt q EV *
                ((sylPerm g_last)⁻¹ * (evalSyl g_init)⁻¹)
              = evalAlt p EU * evalSyl g_init *
                  (sylPerm g_last * evalAlt q EV * (sylPerm g_last)⁻¹) *
                  (evalSyl g_init)⁻¹ := by group
            _ = evalAlt p EU * evalSyl g_init * evalAlt q' EV' * (evalSyl g_init)⁻¹ := by
                rw [heqV]
        rw [hrew]
        obtain ⟨K, EU1, EV1, hK, hrotU1, hrotV1, hout⟩ :=
          ih g_init.length hlt p EU q' EV' g_init rfl hg_init_red hEU hEV'_ne
        exact ⟨K, EU1, EV1, hK, hrotU1, hrotV1.trans hrotV, hout⟩
    | none =>
        rcases hG_cons : G with _ | ⟨g_first, g_tail⟩
        · exact absurd hG_cons hG_ne
        · rw [hG_cons] at hG_red hlen hG_eq
          cases hrU : rotStepRight p EU (revInvSyl g_first) with
          | some pEU' =>
              rcases pEU' with ⟨p', EU'⟩
              obtain ⟨hrotU, hEU'_ne, heqU⟩ := rotStepRight_some hEU hrU
              have hg_tail_red : isRedC2C3 g_tail = true := by
                rcases g_tail with _ | ⟨x2, xs⟩
                · rfl
                · simp only [isRedC2C3, Bool.and_eq_true] at hG_red
                  exact hG_red.2
              have hlt : g_tail.length < len := by
                rw [← hlen]; simp
              have hconj_step :
                  sylPerm (revInvSyl g_first) *
                    (evalAlt p EU * evalSyl (g_first :: g_tail) * evalAlt q EV *
                      (evalSyl (g_first :: g_tail))⁻¹) *
                    (sylPerm (revInvSyl g_first))⁻¹ =
                  evalAlt p' EU' * evalSyl g_tail * evalAlt q EV * (evalSyl g_tail)⁻¹ := by
                simp only [evalSyl, mul_inv_rev, sylPerm_revInvSyl, inv_inv]
                calc (sylPerm g_first)⁻¹ *
                      (evalAlt p EU * (sylPerm g_first * evalSyl g_tail) * evalAlt q EV *
                        ((evalSyl g_tail)⁻¹ * (sylPerm g_first)⁻¹)) *
                      sylPerm g_first
                    = ((sylPerm g_first)⁻¹ * evalAlt p EU * sylPerm g_first) *
                        evalSyl g_tail * evalAlt q EV * (evalSyl g_tail)⁻¹ := by group
                  _ = evalAlt p' EU' * evalSyl g_tail * evalAlt q EV * (evalSyl g_tail)⁻¹ := by
                      have heqU' : (sylPerm g_first)⁻¹ * evalAlt p EU * sylPerm g_first =
                          evalAlt p' EU' := by
                        simpa [sylPerm_revInvSyl] using heqU
                      rw [heqU']
              obtain ⟨K, EU1, EV1, hK, hrotU1, hrotV1, hout⟩ :=
                ih g_tail.length hlt p' EU' q EV g_tail rfl hg_tail_red hEU'_ne hEV
              refine ⟨K * sylPerm (revInvSyl g_first), EU1, EV1,
                H.mul_mem hK (sylPerm_mem_closure _),
                hrotU1.trans hrotU, hrotV1, ?_⟩
              have hassoc :
                  (K * sylPerm (revInvSyl g_first)) *
                    (evalAlt p EU * evalSyl (g_first :: g_tail) * evalAlt q EV *
                      (evalSyl (g_first :: g_tail))⁻¹) *
                    (K * sylPerm (revInvSyl g_first))⁻¹ =
                  K * (evalAlt p' EU' * evalSyl g_tail * evalAlt q EV * (evalSyl g_tail)⁻¹) *
                    K⁻¹ := by
                rw [← hconj_step]; group
              rw [hassoc]
              exact hout
          | none =>
              have hlast_not_a : g_last ≠ .a := by
                intro ha0; subst ha0; simp [rotStepRight] at hrV
              have hfirst_not_a : g_first ≠ .a := by
                intro ha0; subst ha0; simp [revInvSyl, rotStepRight] at hrU
              obtain ⟨bg_last, rfl⟩ : ∃ b, g_last = cSyl b := by
                cases g_last
                · exact absurd rfl hlast_not_a
                · exact ⟨false, rfl⟩
                · exact ⟨true, rfl⟩
              obtain ⟨bg_first, rfl⟩ : ∃ b, g_first = cSyl b := by
                cases g_first
                · exact absurd rfl hfirst_not_a
                · exact ⟨false, rfl⟩
                · exact ⟨true, rfl⟩
              rw [revInvSyl_cSyl] at hrU
              rcases g_tail with _ | ⟨g2, g_rest⟩
              · simp only [evalSyl, mul_one]
                obtain ⟨K, EU', EV', hK, hrotU, hrotV, h12⟩ :=
                  one_cSyl_bridge p q bg_first EU EV hEU hEV hrU (by
                    have h1 : [cSyl bg_first] = g_init ++ [cSyl bg_last] := hG_eq
                    have hbg_eq : bg_first = bg_last := by
                      have hc : cSyl bg_first = cSyl bg_last := by
                        rcases g_init with _ | ⟨_, _ | _⟩ <;> simp at h1
                        exact h1
                      cases bg_first <;> cases bg_last <;> simp [cSyl] at hc ⊢
                    rwa [hbg_eq])
                refine ⟨K, EU', EV', hK, hrotU, hrotV, ?_⟩
                rcases h12 with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
              · rcases g_rest with _ | ⟨g3, g_more⟩
                · exfalso
                  have h2 : [cSyl bg_first, g2] = g_init ++ [cSyl bg_last] := hG_eq
                  have hg2_eq : g2 = cSyl bg_last := by
                    rcases g_init with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> simp at h2
                    exact h2.2
                  subst hg2_eq
                  cases bg_first <;> cases bg_last <;> simp [cSyl, isRedC2C3, isASyl] at hG_red
                · obtain ⟨G_mid, gl', hsp_m, hmid_eq⟩ :=
                    splitSnoc_spec (g2 :: g3 :: g_more) (by simp)
                  have hgl_eq : gl' = cSyl bg_last := by
                    have hcat : (cSyl bg_first :: G_mid) ++ [gl'] = g_init ++ [cSyl bg_last] := by
                      simpa [List.cons_append, hmid_eq] using hG_eq
                    have := List.append_inj_right' hcat rfl
                    simpa using this
                  subst hgl_eq
                  have hGmid_ne : G_mid ≠ [] := by
                    intro hnil; rw [hnil] at hmid_eq; simp at hmid_eq
                  have hG_red' := hG_red
                  rw [hmid_eq] at hG_red'
                  have hGmid_head : G_mid.head? = some .a := by
                    rcases G_mid with _ | ⟨m0, ms⟩
                    · exact absurd rfl hGmid_ne
                    · simp only [List.cons_append, isRedC2C3, Bool.and_eq_true, bne_iff_ne] at hG_red'
                      have hm0 : isASyl m0 = true := by
                        cases bg_first <;> cases m0 <;> simp [cSyl, isASyl] at hG_red' ⊢
                      cases m0 <;> simp [isASyl] at hm0 ⊢
                  have hGmid_last : G_mid.getLast? = some .a := by
                    obtain ⟨mi, ml, _, hmeq⟩ := splitSnoc_spec G_mid hGmid_ne
                    have hcat2 : cSyl bg_first :: (G_mid ++ [cSyl bg_last]) =
                        (cSyl bg_first :: mi ++ [ml]) ++ [cSyl bg_last] := by
                      rw [hmeq]; simp [List.append_assoc]
                    rw [hcat2, isRedC2C3_append_singleton] at hG_red'
                    have hlast_ml : (cSyl bg_first :: mi ++ [ml]).getLast? = some ml := by
                      rw [List.getLast?_concat]
                    rw [hlast_ml] at hG_red'
                    simp only [Bool.and_eq_true, bne_iff_ne] at hG_red'
                    have hml : isASyl ml = true := by
                      cases bg_last <;> cases ml <;> simp [cSyl, isASyl] at hG_red' ⊢
                    rw [hmeq, List.getLast?_concat]
                    cases ml <;> simp [isASyl] at hml ⊢
                  have hGmid_red : isRedC2C3 G_mid = true := by
                    rcases G_mid with _ | ⟨m0, ms⟩
                    · exact absurd rfl hGmid_ne
                    · simp only [List.cons_append, isRedC2C3, Bool.and_eq_true] at hG_red'
                      have hcat3 : isRedC2C3 ((m0 :: ms) ++ [cSyl bg_last]) = true := hG_red'.2
                      rw [isRedC2C3_append_singleton] at hcat3
                      simp only [Bool.and_eq_true] at hcat3
                      exact hcat3.1
                  have hCoreU : ∃ b_u b_du EU_sub,
                      (EU = b_du :: EU_sub ∨ EU = EU_sub ++ [b_du]) ∧
                      sylPerm (cSyl (!bg_first)) * evalAlt p EU *
                        (sylPerm (cSyl (!bg_first)))⁻¹ =
                        evalSyl ([cSyl b_u, .a] ++ wordB EU_sub ++ [cSyl b_u]) := by
                    cases p
                    · obtain ⟨usub, heq, hc⟩ := rotStepRight_none_false hEU hrU
                      exact ⟨!(!bg_first), !bg_first, usub, Or.inl heq, hc⟩
                    · obtain ⟨usub, heq, hc⟩ := rotStepRight_none_true hEU hrU
                      exact ⟨!bg_first, !(!bg_first), usub, Or.inr heq, hc⟩
                  have hCoreV : ∃ b_v b_dv EV_sub,
                      (EV = b_dv :: EV_sub ∨ EV = EV_sub ++ [b_dv]) ∧
                      sylPerm (cSyl bg_last) * evalAlt q EV *
                        (sylPerm (cSyl bg_last))⁻¹ =
                        evalSyl ([cSyl b_v, .a] ++ wordB EV_sub ++ [cSyl b_v]) := by
                    cases q
                    · obtain ⟨vsub, heq, hc⟩ := rotStepRight_none_false hEV hrV
                      exact ⟨!bg_last, bg_last, vsub, Or.inl heq, hc⟩
                    · obtain ⟨vsub, heq, hc⟩ := rotStepRight_none_true hEV hrV
                      exact ⟨bg_last, !bg_last, vsub, Or.inr heq, hc⟩
                  obtain ⟨b_u, b_du, EU_sub, hEU_sub, hcU⟩ := hCoreU
                  obtain ⟨b_v, b_dv, EV_sub, hEV_sub, hcV⟩ := hCoreV
                  refine ⟨sylPerm (cSyl (!bg_first)), EU, EV,
                    sylPerm_mem_closure _, IsRot1.refl _, IsRot1.refl _,
                    Or.inr (Or.inr ⟨b_u, b_v, b_du, b_dv, EU_sub, EV_sub, G_mid,
                      hEU_sub, hEV_sub, hGmid_ne, hGmid_red, hGmid_head, hGmid_last, ?_⟩)⟩
                  rw [hmid_eq]
                  simp only [evalSyl_append, evalSyl, sylPerm_a, mul_one, mul_inv_rev,
                    evalSyl_revInvList, cSyl_inv, Bool.not_not] at hcU hcV ⊢
                  calc sylPerm (cSyl (!bg_first)) *
                        (evalAlt p EU *
                          (sylPerm (cSyl bg_first) * (evalSyl G_mid * sylPerm (cSyl bg_last))) *
                          evalAlt q EV *
                          ((sylPerm (cSyl (!bg_last)) * (evalSyl G_mid)⁻¹) *
                            sylPerm (cSyl (!bg_first)))) *
                        sylPerm (cSyl bg_first)
                      = (sylPerm (cSyl (!bg_first)) * evalAlt p EU * sylPerm (cSyl bg_first)) *
                          evalSyl G_mid *
                          (sylPerm (cSyl bg_last) * evalAlt q EV * sylPerm (cSyl (!bg_last))) *
                          (evalSyl G_mid)⁻¹ *
                          (sylPerm (cSyl (!bg_first)) * sylPerm (cSyl bg_first)) := by group
                    _ = (sylPerm (cSyl (!bg_first)) * evalAlt p EU * sylPerm (cSyl bg_first)) *
                          evalSyl G_mid *
                          (sylPerm (cSyl bg_last) * evalAlt q EV * sylPerm (cSyl (!bg_last))) *
                          (evalSyl G_mid)⁻¹ := by rw [cSyl_not_mul bg_first, mul_one]
                    _ = _ := by
                        rw [hcU, hcV]



-- ============================================================================
-- Section 3c: Necklace Invariants of the 3 Canonical Bridge Shapes & `Theorem B2`
-- ============================================================================

private theorem wordB_cons_snoc_local (b₀ : Bool) (bs : List Bool) :
    ∃ mid, wordB (b₀ :: bs) = cSyl b₀ :: (mid ++ [.a]) := by
  induction bs generalizing b₀ with
  | nil => exact ⟨[], rfl⟩
  | cons b₁ bs' ih =>
      obtain ⟨m', hm'⟩ := ih b₁
      refine ⟨.a :: cSyl b₁ :: m', ?_⟩
      simp only [wordB] at hm' ⊢
      rw [hm']
      simp

private theorem int_unit_local {a b : ℤ} (h : a * b = 1) : b = 1 ∨ b = -1 := by
  by_cases hb1 : 2 ≤ b
  · exfalso; by_cases ha : a ≤ 0 <;> nlinarith
  · by_cases hb2 : b ≤ -2
    · exfalso; by_cases ha : 0 ≤ a <;> nlinarith
    · by_cases hb0 : b = 0
      · subst hb0; simp at h
      · omega

@[simp] private theorem cResidues_cons_cSyl (b : Bool) (xs : List C2C3Syl) :
    cResidues (cSyl b :: xs) = b :: cResidues xs := by
  cases b <;> rfl

@[simp] private theorem cResidues_cons_a (xs : List C2C3Syl) :
    cResidues (.a :: xs) = cResidues xs := rfl

private theorem cResidues_revInv_wordB_len (B : List Bool) :
    (cResidues (revInvList (.a :: wordB B))).length = B.length := by
  unfold revInvList
  rw [List.map_cons, List.reverse_cons, cResidues_append]
  simp only [revInvSyl, cResidues, List.append_nil]
  induction B with
  | nil => rfl
  | cons b bs ih =>
      simp only [wordB, List.map_cons, List.reverse_cons, cResidues_append]
      cases b <;> simp [cSyl, revInvSyl, cResidues, ih]

private theorem rep_ge4_split (k : ℕ) (hk : 4 ≤ k) (b : Bool) :
    ∃ r, List.replicate k b = [b, b, b, b] ++ r :=
  ⟨List.replicate (k - 4) b, by
    have hk' : k = 4 + (k - 4) := by omega
    conv_lhs => rw [hk']
    rw [List.replicate_add]; rfl⟩

private theorem rep_ge4_split_right (k : ℕ) (hk : 4 ≤ k) (b : Bool) :
    ∃ l, List.replicate k b = l ++ [b, b, b, b] :=
  ⟨List.replicate (k - 4) b, by
    have hk' : k = (k - 4) + 4 := by omega
    conv_lhs => rw [hk']
    rw [List.replicate_add]; rfl⟩

private theorem rep_ge3_split (k : ℕ) (hk : 3 ≤ k) (b : Bool) :
    ∃ r, List.replicate k b = [b, b, b] ++ r :=
  ⟨List.replicate (k - 3) b, by
    have hk' : k = 3 + (k - 3) := by omega
    conv_lhs => rw [hk']
    rw [List.replicate_add]; rfl⟩

theorem rot_rep_sub_has_triple {n : ℕ} (hn : 3 ≤ n) {E E_sub : List Bool}
    (hrot : IsRot1 E (List.replicate n true ++ List.replicate (n + 1) false))
    (hsub : E_sub = E ∨ (∃ b, E = b :: E_sub) ∨ (∃ b, E = E_sub ++ [b])) :
    ∃ u v x, E_sub = u ++ [x, x, x] ++ v := by
  obtain ⟨p, s, rfl, hsp⟩ := hrot
  rcases List.append_eq_append_iff.mp hsp.symm with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
  · -- `true^n = s ++ m`, `p = m ++ false^(n+1)` => `E = m ++ false^(n+1) ++ s`
    rw [hm2] at hsub
    rcases hsub with rfl | ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨r, hr⟩ := rep_ge4_split (n + 1) (by omega) false
      exact ⟨m, false :: r ++ s, false, by rw [hr]; simp [List.append_assoc]⟩
    · rcases m with _ | ⟨m0, ms⟩
      · obtain ⟨r, hr⟩ := rep_ge4_split (n + 1) (by omega) false
        simp only [List.nil_append] at hb
        rw [hr] at hb
        simp only [List.cons_append, List.cons.injEq] at hb
        exact ⟨[], r ++ s, false, by rw [← hb.2]; simp⟩
      · obtain ⟨r, hr⟩ := rep_ge4_split (n + 1) (by omega) false
        simp only [List.cons_append, List.cons.injEq] at hb
        exact ⟨ms, false :: r ++ s, false, by rw [← hb.2, hr]; simp [List.append_assoc]⟩
    · rcases s with _ | ⟨s0, ss⟩
      · obtain ⟨l, hl⟩ := rep_ge4_split_right (n + 1) (by omega) false
        simp only [List.append_nil] at hb
        rw [hl] at hb
        have hinj : m ++ (l ++ [false, false, false]) = E_sub := by
          have hc : (m ++ (l ++ [false, false, false])) ++ [false] = E_sub ++ [b] := by
            simpa [List.append_assoc] using hb
          exact List.append_inj_left' hc rfl
        exact ⟨m ++ l, [], false, by rw [← hinj]; simp [List.append_assoc]⟩
      · obtain ⟨s_init, s_last, _, hs_eq⟩ := splitSnoc_spec (s0 :: ss) (by simp)
        rw [hs_eq] at hb
        have hinj : m ++ List.replicate (n + 1) false ++ s_init = E_sub := by
          have hc : (m ++ List.replicate (n + 1) false ++ s_init) ++ [s_last] = E_sub ++ [b] := by
            simpa [List.append_assoc] using hb
          exact List.append_inj_left' hc rfl
        obtain ⟨r, hr⟩ := rep_ge4_split (n + 1) (by omega) false
        exact ⟨m, false :: r ++ s_init, false, by rw [← hinj, hr]; simp [List.append_assoc]⟩
  · -- `s = true^n ++ m`, `false^(n+1) = m ++ p` => `E = p ++ true^n ++ m`
    rw [hm1] at hsub
    rcases hsub with rfl | ⟨b, hb⟩ | ⟨b, hb⟩
    · obtain ⟨r, hr⟩ := rep_ge3_split n hn true
      exact ⟨p, r ++ m, true, by rw [hr]; simp [List.append_assoc]⟩
    · rcases p with _ | ⟨p0, ps⟩
      · have hm_eq : m = List.replicate (n + 1) false := by simpa using hm2.symm
        rw [hm_eq] at hb
        obtain ⟨k, hnk⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        rw [hnk] at hb
        simp only [List.nil_append, List.replicate_succ, List.cons_append, List.cons.injEq] at hb
        exact ⟨true :: true :: List.replicate k true, false :: List.replicate k false, false, by
          rw [← hb.2]; simp [List.append_assoc]⟩
      · obtain ⟨r, hr⟩ := rep_ge3_split n hn true
        simp only [List.cons_append, List.cons.injEq] at hb
        exact ⟨ps, r ++ m, true, by rw [← hb.2, hr]; simp [List.append_assoc]⟩
    · rcases m with _ | ⟨m0, ms⟩
      · have hp_eq : p = List.replicate (n + 1) false := by simpa using hm2.symm
        rw [hp_eq] at hb
        obtain ⟨t_init, t_last, _, ht_eq⟩ :=
          splitSnoc_spec (List.replicate n true)
            (by intro h; have := congrArg List.length h; simp at this; omega)
        simp only [List.append_nil] at hb
        rw [ht_eq] at hb
        have hinj : List.replicate (n + 1) false ++ t_init = E_sub := by
          have hc : (List.replicate (n + 1) false ++ t_init) ++ [t_last] = E_sub ++ [b] := by
            simpa [List.append_assoc] using hb
          exact List.append_inj_left' hc rfl
        obtain ⟨r, hr⟩ := rep_ge4_split (n + 1) (by omega) false
        exact ⟨[], false :: r ++ t_init, false, by rw [← hinj, hr]; simp⟩
      · obtain ⟨m_init, m_last, _, hm_eq⟩ := splitSnoc_spec (m0 :: ms) (by simp)
        rw [hm_eq] at hb
        have hinj : p ++ List.replicate n true ++ m_init = E_sub := by
          have hc : (p ++ List.replicate n true ++ m_init) ++ [m_last] = E_sub ++ [b] := by
            simpa [List.append_assoc] using hb
          exact List.append_inj_left' hc rfl
        obtain ⟨r, hr⟩ := rep_ge3_split n hn true
        exact ⟨p, r ++ m_init, true, by rw [← hinj, hr]; simp [List.append_assoc]⟩

private theorem head_getLast_revInvList_a {G : List C2C3Syl}
    (hne : G ≠ []) (hh : G.head? = some .a) (hl : G.getLast? = some .a) :
    (revInvList G).head? = some .a ∧ (revInvList G).getLast? = some .a := by
  constructor
  · obtain ⟨init, last, _, heq⟩ := splitSnoc_spec G hne
    rw [heq, List.getLast?_concat, Option.some.injEq] at hl
    subst hl
    rw [heq, revInvList_append]
    rfl
  · rcases G with _ | ⟨x, xs⟩
    · exact absurd rfl hne
    · simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      unfold revInvList
      rw [List.map_cons, List.reverse_cons, List.getLast?_concat]
      rfl

private theorem isRed_core (b : Bool) (E : List Bool) :
    isRedC2C3 ([cSyl b, .a] ++ wordB E ++ [cSyl b]) = true ∧
    ([cSyl b, .a] ++ wordB E ++ [cSyl b]).head? = some (cSyl b) ∧
    ([cSyl b, .a] ++ wordB E ++ [cSyl b]).getLast? = some (cSyl b) := by
  have h1 : [cSyl b, .a] ++ wordB E = wordB (b :: E) := rfl
  refine ⟨?_, by simp, ?_⟩
  · rw [h1]
    apply isRedC2C3_append_of_ends (isRedC2C3_wordB (b :: E)) rfl
    intro x y hx hy
    obtain ⟨mid, hm⟩ := wordB_cons_snoc_local b E
    have hcat : wordB (b :: E) = (cSyl b :: mid) ++ [.a] := by
      rw [hm]; simp
    rw [hcat, List.getLast?_concat] at hx
    simp only [Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy
    cases b <;> decide
  · rw [List.getLast?_append_of_ne_nil _ (by simp)]
    rfl

theorem cycRedC2C3_longBridge (b_u b_v : Bool) (EU_sub EV_sub : List Bool) (G_mid : List C2C3Syl)
    (hG_ne : G_mid ≠ []) (hG_red : isRedC2C3 G_mid = true)
    (hG_head : G_mid.head? = some .a) (hG_last : G_mid.getLast? = some .a) :
    let Full := ([cSyl b_u, .a] ++ wordB EU_sub ++ [cSyl b_u]) ++ G_mid ++
      ([cSyl b_v, .a] ++ wordB EV_sub ++ [cSyl b_v]) ++ revInvList G_mid
    cycRedC2C3 (evalWord (evalSyl Full)) =
      ([b_u] ++ EU_sub ++ [b_u]) ++ cResidues G_mid ++
        ([b_v] ++ EV_sub ++ [b_v]) ++ cResidues (revInvList G_mid) := by
  intro Full
  have hcU := isRed_core b_u EU_sub
  have hcV := isRed_core b_v EV_sub
  have hrev_ends := head_getLast_revInvList_a hG_ne hG_head hG_last
  have hrev_red : isRedC2C3 (revInvList G_mid) = true := by
    rw [isRedC2C3_revInvList]; exact hG_red
  have hred12 : isRedC2C3 (([cSyl b_u, .a] ++ wordB EU_sub ++ [cSyl b_u]) ++ G_mid) = true := by
    apply isRedC2C3_append_of_ends hcU.1 hG_red
    intro x y hx hy
    rw [hcU.2.2] at hx; rw [hG_head] at hy
    simp only [Option.some.injEq] at hx hy; subst hx; subst hy
    cases b_u <;> decide
  have hlast12 : (([cSyl b_u, .a] ++ wordB EU_sub ++ [cSyl b_u]) ++ G_mid).getLast? = some .a := by
    rw [List.getLast?_append_of_ne_nil _ hG_ne]; exact hG_last
  have hred123 : isRedC2C3 ((([cSyl b_u, .a] ++ wordB EU_sub ++ [cSyl b_u]) ++ G_mid) ++
      ([cSyl b_v, .a] ++ wordB EV_sub ++ [cSyl b_v])) = true := by
    apply isRedC2C3_append_of_ends hred12 hcV.1
    intro x y hx hy
    rw [hlast12] at hx; rw [hcV.2.1] at hy
    simp only [Option.some.injEq] at hx hy; subst hx; subst hy
    cases b_v <;> decide
  have hlast123 : ((([cSyl b_u, .a] ++ wordB EU_sub ++ [cSyl b_u]) ++ G_mid) ++
      ([cSyl b_v, .a] ++ wordB EV_sub ++ [cSyl b_v])).getLast? = some (cSyl b_v) := by
    rw [List.getLast?_append_of_ne_nil _ (by simp)]; exact hcV.2.2
  have hFull_red : isRedC2C3 Full = true := by
    apply isRedC2C3_append_of_ends hred123 hrev_red
    intro x y hx hy
    rw [hlast123] at hx; rw [hrev_ends.1] at hy
    simp only [Option.some.injEq] at hx hy; subst hx; subst hy
    cases b_v <;> decide
  rw [evalWord_evalSyl hFull_red]
  have hrev_ne : revInvList G_mid ≠ [] := by
    intro h0
    have := congrArg revInvList h0
    rw [revInvList_involutive] at this
    exact hG_ne this
  obtain ⟨ri, rl, _, hrev_eq⟩ := splitSnoc_spec (revInvList G_mid) hrev_ne
  have hrl_a : rl = .a := by
    have hl := hrev_ends.2
    rw [hrev_eq, List.getLast?_concat, Option.some.injEq] at hl
    exact hl
  subst hrl_a
  have hFull_snoc : Full = cSyl b_u :: ((.a :: wordB EU_sub ++ [cSyl b_u] ++ G_mid ++
      ([cSyl b_v, .a] ++ wordB EV_sub ++ [cSyl b_v]) ++ ri) ++ [.a]) := by
    dsimp [Full]; rw [hrev_eq]; simp [List.append_assoc]
  have hnone : cycRedC2C3 Full = cResidues Full := by
    cases b_u
    · exact cycRedC2C3_step_none (by rw [hFull_snoc, cycStepC2C3_snoc]; rfl)
    · exact cycRedC2C3_step_none (by rw [hFull_snoc, cycStepC2C3_snoc]; rfl)
  rw [hnone]
  dsimp [Full]
  simp [cResidues_append, cResidues_wordB, cResidues]

-- Odd-Seam (`M = [.a]`) Cancellation Lemmas

theorem wordB_cancel_suffix (A B C : List Bool) :
    evalSyl (wordB (A ++ C)) * (evalSyl (wordB (B ++ C)))⁻¹ =
      evalSyl (wordB A) * (evalSyl (wordB B))⁻¹ := by
  simp only [wordB_append, evalSyl_append]
  group

theorem wordB_cancel_prefix_conj (P A B : List Bool) :
    (evalSyl (wordB P))⁻¹ *
        (evalSyl (wordB (P ++ A)) * (evalSyl (wordB (P ++ B)))⁻¹) *
        evalSyl (wordB P) =
      evalSyl (wordB A) * (evalSyl (wordB B))⁻¹ := by
  simp only [wordB_append, evalSyl_append]
  group

theorem wordB_singleton_mismatch (x : Bool) :
    evalSyl (wordB [x]) * (evalSyl (wordB [!x]))⁻¹ = evalSyl [cSyl (!x)] := by
  simp only [wordB, evalSyl, sylPerm_a, mul_one, mul_inv_rev, actA_inv_eq, cSyl_inv, Bool.not_not]
  calc sylPerm (cSyl x) * actA * (actA * sylPerm (cSyl x))
      = sylPerm (cSyl x) * (actA * actA) * sylPerm (cSyl x) := by group
    _ = sylPerm (cSyl x) * sylPerm (cSyl x) := by rw [actA_sq, mul_one]
    _ = sylPerm (cSyl (!x)) := cSyl_mul_self x

theorem wordB_ends_mismatch (x₀ x_l : Bool) (A_mid B_mid : List Bool) :
    sylPerm (cSyl x₀) *
        (evalSyl (wordB ([x₀] ++ A_mid ++ [x_l])) *
          (evalSyl (wordB ([!x₀] ++ B_mid ++ [!x_l])))⁻¹) *
        (sylPerm (cSyl x₀))⁻¹ =
      evalSyl ([cSyl (!x₀), .a] ++ wordB A_mid ++ [cSyl (!x_l)] ++
        revInvList (.a :: wordB B_mid)) := by
  simp only [wordB_append, wordB, evalSyl_append, evalSyl, sylPerm_a, mul_one,
    mul_inv_rev, evalSyl_revInvList, actA_inv_eq, cSyl_inv, Bool.not_not]
  calc sylPerm (cSyl x₀) *
        ((sylPerm (cSyl x₀) * (actA * (evalSyl (wordB A_mid) * (sylPerm (cSyl x_l) * actA)))) *
          (((actA * sylPerm (cSyl x_l)) * (evalSyl (wordB B_mid))⁻¹) *
            (actA * sylPerm (cSyl x₀)))) *
        sylPerm (cSyl (!x₀))
      = (sylPerm (cSyl x₀) * sylPerm (cSyl x₀)) * actA * evalSyl (wordB A_mid) *
          sylPerm (cSyl x_l) * (actA * actA) * sylPerm (cSyl x_l) *
          (evalSyl (wordB B_mid))⁻¹ * actA *
          (sylPerm (cSyl x₀) * sylPerm (cSyl (!x₀))) := by group
    _ = sylPerm (cSyl (!x₀)) * actA * evalSyl (wordB A_mid) *
          (sylPerm (cSyl x_l) * sylPerm (cSyl x_l)) *
          (evalSyl (wordB B_mid))⁻¹ * actA := by
        rw [cSyl_mul_self x₀, actA_sq, cSyl_mul_not x₀]; group
    _ = sylPerm (cSyl (!x₀)) * (actA * (evalSyl (wordB A_mid) *
          (sylPerm (cSyl (!x_l)) * ((evalSyl (wordB B_mid))⁻¹ * actA)))) := by
        rw [cSyl_mul_self x_l]; group

theorem cycRedC2C3_ends_mismatch (x₀ x_l : Bool) (A_mid B_mid : List Bool) :
    let Out := [cSyl (!x₀), .a] ++ wordB A_mid ++ [cSyl (!x_l)] ++ revInvList (.a :: wordB B_mid)
    cycRedC2C3 (evalWord (evalSyl Out)) =
      [!x₀] ++ A_mid ++ [!x_l] ++ cResidues (revInvList (.a :: wordB B_mid)) ∧
    (cResidues (revInvList (.a :: wordB B_mid))).length = B_mid.length := by
  intro Out
  have haB_red : isRedC2C3 (.a :: wordB B_mid) = true := by
    rcases B_mid with _ | ⟨b0, bs⟩
    · rfl
    · have hw := isRedC2C3_wordB (b0 :: bs)
      cases b0 <;> simpa [wordB, cSyl, isRedC2C3, isASyl] using hw
  have haB_last : (.a :: wordB B_mid).getLast? = some .a := by
    rcases B_mid with _ | ⟨b0, bs⟩
    · rfl
    · obtain ⟨m, hm⟩ := wordB_cons_snoc_local b0 bs
      have hcat : .a :: wordB (b0 :: bs) = (.a :: cSyl b0 :: m) ++ [.a] := by
        rw [hm]; simp
      rw [hcat, List.getLast?_concat]
  have hrev_ends := head_getLast_revInvList_a (by simp) rfl haB_last
  have hrev_red : isRedC2C3 (revInvList (.a :: wordB B_mid)) = true := by
    rw [isRedC2C3_revInvList]; exact haB_red
  have h1_red : isRedC2C3 ([cSyl (!x₀), .a] ++ wordB A_mid) = true :=
    isRedC2C3_wordB ((!x₀) :: A_mid)
  have h1_last : ([cSyl (!x₀), .a] ++ wordB A_mid).getLast? = some .a := by
    obtain ⟨m, hm⟩ := wordB_cons_snoc_local (!x₀) A_mid
    have hcat : [cSyl (!x₀), .a] ++ wordB A_mid = (cSyl (!x₀) :: m) ++ [.a] := by
      change wordB ((!x₀) :: A_mid) = _
      rw [hm]; simp
    rw [hcat, List.getLast?_concat]
  have h12_red : isRedC2C3 (([cSyl (!x₀), .a] ++ wordB A_mid) ++ [cSyl (!x_l)]) = true := by
    apply isRedC2C3_append_of_ends h1_red rfl
    intro x y hx hy
    rw [h1_last] at hx; simp only [Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy; cases x_l <;> decide
  have hOut_red : isRedC2C3 Out = true := by
    apply isRedC2C3_append_of_ends h12_red hrev_red
    intro x y hx hy
    rw [List.getLast?_concat] at hx; rw [hrev_ends.1] at hy
    simp only [Option.some.injEq] at hx hy; subst hx; subst hy; cases x_l <;> decide
  rw [evalWord_evalSyl hOut_red]
  have hrev_ne : revInvList (.a :: wordB B_mid) ≠ [] := by
    intro h0
    have := congrArg revInvList h0
    rw [revInvList_involutive] at this
    cases this
  obtain ⟨ri, rl, _, hrev_eq⟩ := splitSnoc_spec (revInvList (.a :: wordB B_mid)) hrev_ne
  have hrl_a : rl = .a := by
    have hl := hrev_ends.2
    rw [hrev_eq, List.getLast?_concat, Option.some.injEq] at hl
    exact hl
  subst hrl_a
  have hOut_snoc : Out = cSyl (!x₀) :: ((.a :: wordB A_mid ++ [cSyl (!x_l)] ++ ri) ++ [.a]) := by
    dsimp [Out]; rw [hrev_eq]; simp [List.append_assoc]
  have hnone : cycRedC2C3 Out = cResidues Out := by
    cases x₀
    · exact cycRedC2C3_step_none (by rw [hOut_snoc, cycStepC2C3_snoc]; rfl)
    · exact cycRedC2C3_step_none (by rw [hOut_snoc, cycStepC2C3_snoc]; rfl)
  refine ⟨?_, cResidues_revInv_wordB_len B_mid⟩
  rw [hnone]
  dsimp [Out]
  simp [cResidues_append, cResidues_wordB, cResidues]

-- Strip common prefix and suffix on equal-length `List Bool`

def stripPrefix : List Bool → List Bool → List Bool × List Bool × List Bool
  | x :: xs, y :: ys =>
      if x = y then
        let (P, rx, ry) := stripPrefix xs ys
        (x :: P, rx, ry)
      else
        ([], x :: xs, y :: ys)
  | xs, ys => ([], xs, ys)

theorem stripPrefix_spec :
    ∀ (A B : List Bool), A.length = B.length →
      let (P, rA, rB) := stripPrefix A B
      A = P ++ rA ∧ B = P ++ rB ∧ rA.length = rB.length ∧
      (rA = [] ∨ ∃ x₀ tA tB, rA = x₀ :: tA ∧ rB = (!x₀) :: tB)
  | [], [], _ => ⟨rfl, rfl, rfl, Or.inl rfl⟩
  | _ :: _, [], h => by simp at h
  | [], _ :: _, h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.length_cons] at h
      have ih := stripPrefix_spec xs ys (by omega)
      simp only [stripPrefix]
      split_ifs with hxy
      · subst hxy
        rcases hsp : stripPrefix xs ys with ⟨P, rA, rB⟩
        rw [hsp] at ih
        exact ⟨by simp [ih.1], by simp [ih.2.1], ih.2.2.1, ih.2.2.2⟩
      · have hy : y = !x := by cases x <;> cases y <;> simp at hxy ⊢
        subst hy
        exact ⟨rfl, rfl, by simp [h], Or.inr ⟨x, xs, ys, rfl, rfl⟩⟩

theorem stripBoth_exists {A B : List Bool} (hlen : A.length = B.length) :
    ∃ P S rA rB : List Bool,
      A = P ++ rA ++ S ∧ B = P ++ rB ++ S ∧ rA.length = rB.length ∧
      ((rA = [] ∧ rB = []) ∨
       (∃ x₀, rA = [x₀] ∧ rB = [!x₀]) ∨
       (∃ x₀ x_l A_mid B_mid,
         rA = [x₀] ++ A_mid ++ [x_l] ∧
         rB = [!x₀] ++ B_mid ++ [!x_l] ∧
         A_mid.length = B_mid.length)) := by
  have h1 := stripPrefix_spec A B hlen
  rcases hsp1 : stripPrefix A B with ⟨P, rA1, rB1⟩
  rw [hsp1] at h1
  rcases h1.2.2.2 with hr0 | ⟨x₀, tA, tB, hrA1, hrB1⟩
  · have hrB0 : rB1 = [] := List.eq_nil_of_length_eq_zero (by rw [← h1.2.2.1, hr0]; rfl)
    exact ⟨P, [], [], [], by simp [h1.1, hr0], by simp [h1.2.1, hrB0], rfl, Or.inl ⟨rfl, rfl⟩⟩
  · have ht_len : tA.reverse.length = tB.reverse.length := by
      have := h1.2.2.1; rw [hrA1, hrB1] at this; simp at this ⊢; omega
    have h2 := stripPrefix_spec tA.reverse tB.reverse ht_len
    rcases hsp2 : stripPrefix tA.reverse tB.reverse with ⟨S_rev, mA_rev, mB_rev⟩
    rw [hsp2] at h2
    rcases h2.2.2.2 with hm0 | ⟨x_l, uA, uB, hmA, hmB⟩
    · have hmB0 : mB_rev = [] := List.eq_nil_of_length_eq_zero (by rw [← h2.2.2.1, hm0]; rfl)
      have htA_eq : tA = S_rev.reverse := by
        have := congrArg List.reverse h2.1
        simpa [hm0] using this
      have htB_eq : tB = S_rev.reverse := by
        have := congrArg List.reverse h2.2.1
        simpa [hmB0] using this
      refine ⟨P, S_rev.reverse, [x₀], [!x₀], ?_, ?_, rfl, Or.inr (Or.inl ⟨x₀, rfl, rfl⟩)⟩
      · rw [h1.1, hrA1, htA_eq]; simp [List.append_assoc]
      · rw [h1.2.1, hrB1, htB_eq]; simp [List.append_assoc]
    · have htA_eq : tA = uA.reverse ++ [x_l] ++ S_rev.reverse := by
        have := congrArg List.reverse h2.1
        rw [List.reverse_reverse, hmA] at this
        simpa [List.append_assoc] using this
      have htB_eq : tB = uB.reverse ++ [!x_l] ++ S_rev.reverse := by
        have := congrArg List.reverse h2.2.1
        rw [List.reverse_reverse, hmB] at this
        simpa [List.append_assoc] using this
      have hu_len : uA.reverse.length = uB.reverse.length := by
        have := h2.2.2.1; rw [hmA, hmB] at this; simp at this ⊢; omega
      refine ⟨P, S_rev.reverse, [x₀] ++ uA.reverse ++ [x_l], [!x₀] ++ uB.reverse ++ [!x_l],
        ?_, ?_, by simp [hu_len], Or.inr (Or.inr ⟨x₀, x_l, uA.reverse, uB.reverse, rfl, rfl, hu_len⟩)⟩
      · rw [h1.1, hrA1, htA_eq]; simp [List.append_assoc]
      · rw [h1.2.1, hrB1, htB_eq]; simp [List.append_assoc]

-- Total `atB` indexing on `List Bool` and 3-block formula

def atB : List Bool → ℕ → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, i + 1 => atB xs i

theorem atB_append (A B : List Bool) (i : ℕ) :
    atB (A ++ B) i = if i < A.length then atB A i else atB B (i - A.length) := by
  induction A generalizing i with
  | nil => simp
  | cons x xs ih =>
      rcases i with _ | j
      · simp [atB]
      · simp only [List.cons_append, List.length_cons, atB, ih j]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · congr 1; omega

theorem atB_replicate (k : ℕ) (b : Bool) (i : ℕ) :
    atB (List.replicate k b) i = if i < k then b else false := by
  induction k generalizing i with
  | zero => simp [atB]
  | succ m ih =>
      rcases i with _ | j
      · rw [List.replicate_succ]; simp [atB]
      · simp only [List.replicate_succ, atB, ih j]
        split_ifs <;> first | rfl | omega

theorem atB_rep3 (p q r : ℕ) (b₁ b₂ : Bool) (i : ℕ) :
    atB (List.replicate p b₁ ++ List.replicate q b₂ ++ List.replicate r b₁) i =
      if i < p then b₁
      else if i < p + q then b₂
      else if i < p + q + r then b₁
      else false := by
  rw [atB_append, atB_append]
  simp only [List.length_append, List.length_replicate, atB_replicate]
  split_ifs <;> first | rfl | omega

theorem isRot1_rep_two_forms {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {W : List Bool}
    (hrot : IsRot1 W (List.replicate a true ++ List.replicate b false)) :
    (∃ p, 1 ≤ p ∧ p ≤ a ∧
      W = List.replicate p true ++ List.replicate b false ++ List.replicate (a - p) true) ∨
    (∃ q, 1 ≤ q ∧ q ≤ b ∧
      W = List.replicate q false ++ List.replicate a true ++ List.replicate (b - q) false) := by
  obtain ⟨u, v, rfl, huv⟩ := hrot
  rcases List.append_eq_append_iff.mp huv.symm with ⟨m, hm1, hm2⟩ | ⟨m, hm1, hm2⟩
  · -- `true^a = v ++ m`, `u = m ++ false^b` => `W = m ++ false^b ++ v`
    have hvm_len : v.length + m.length = a := by
      have := congrArg List.length hm1; simp at this; omega
    have hpair : v = List.replicate v.length true ∧ m = List.replicate m.length true := by
      have h1 : v ++ m = List.replicate v.length true ++ List.replicate m.length true := by
        rw [← hm1, ← List.replicate_add, hvm_len]
      exact List.append_inj h1 (by simp)
    by_cases hm0 : m.length = 0
    · have hm_nil : m = [] := List.eq_nil_of_length_eq_zero hm0
      have hv_a : v.length = a := by omega
      right
      refine ⟨b, hb, le_rfl, ?_⟩
      rw [hm2, hm_nil, hpair.1, hv_a, Nat.sub_self]
      simp
    · left
      refine ⟨m.length, by omega, by omega, ?_⟩
      have hva : v.length = a - m.length := by omega
      rw [hm2]
      conv_lhs => rw [hpair.1, hva]
      conv_rhs => rw [← hpair.2]
  · -- `v = true^a ++ m`, `false^b = m ++ u` => `W = u ++ true^a ++ m`
    have hmu_len : m.length + u.length = b := by
      have := congrArg List.length hm2; simp at this; omega
    have hpair : m = List.replicate m.length false ∧ u = List.replicate u.length false := by
      have h1 : m ++ u = List.replicate m.length false ++ List.replicate u.length false := by
        rw [← hm2, ← List.replicate_add, hmu_len]
      exact List.append_inj h1 (by simp)
    by_cases hu0 : u.length = 0
    · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0
      have hm_b : m.length = b := by omega
      left
      refine ⟨a, ha, le_rfl, ?_⟩
      rw [hm1, hu_nil, hpair.1, hm_b, Nat.sub_self]
      simp
    · right
      refine ⟨u.length, by omega, by omega, ?_⟩
      have hmb : m.length = b - u.length := by omega
      rw [hm1]
      conv_lhs => rw [hpair.1, hmb]
      conv_rhs => rw [← hpair.2]
      simp [List.append_assoc]

theorem common_prefix_opp {n : ℕ} (hn : 1 ≤ n) {C tU tV : List Bool} {x₀ : Bool}
    (hU : IsRot1 (C ++ (x₀ :: tU)) (List.replicate n true ++ List.replicate (n + 1) false))
    (hV : IsRot1 (C ++ ((!x₀) :: tV)) (List.replicate n true ++ List.replicate (n + 1) false)) :
    C.length ≤ n := by
  have hagree : ∀ i < C.length,
      atB (C ++ (x₀ :: tU)) i = atB (C ++ ((!x₀) :: tV)) i := by
    intro i hi
    rw [atB_append C, atB_append C, if_pos hi, if_pos hi]
  have hdiff_c : atB (C ++ (x₀ :: tU)) C.length ≠
      atB (C ++ ((!x₀) :: tV)) C.length := by
    rw [atB_append C, atB_append C, if_neg (lt_irrefl _), if_neg (lt_irrefl _), Nat.sub_self]
    change x₀ ≠ !x₀
    cases x₀ <;> decide
  rcases isRot1_rep_two_forms hn (by omega) hU with ⟨pu, hpu1, hpu2, heqU⟩ | ⟨qu, hqu1, hqu2, heqU⟩ <;>
  rcases isRot1_rep_two_forms hn (by omega) hV with ⟨pv, hpv1, hpv2, heqV⟩ | ⟨qv, hqv1, hqv2, heqV⟩
  · by_cases hlt : pu < pv
    · by_contra hc; have h0 := hagree pu (by omega)
      rw [heqU, heqV, atB_rep3, atB_rep3, if_neg (by omega), if_pos (by omega), if_pos hlt] at h0
      cases h0
    · by_cases hgt : pv < pu
      · by_contra hc; have h0 := hagree pv (by omega)
        rw [heqU, heqV, atB_rep3, atB_rep3, if_pos hgt, if_neg (by omega), if_pos (by omega)] at h0
        cases h0
      · have hp_eq : pu = pv := by omega
        exfalso; apply hdiff_c
        rw [heqU, heqV, hp_eq]
  · by_contra hc; have h0 := hagree 0 (by omega)
    rw [heqU, heqV, atB_rep3, atB_rep3, if_pos (by omega), if_pos (by omega)] at h0
    cases h0
  · by_contra hc; have h0 := hagree 0 (by omega)
    rw [heqU, heqV, atB_rep3, atB_rep3, if_pos (by omega), if_pos (by omega)] at h0
    cases h0
  · by_cases hlt : qu < qv
    · by_contra hc; have h0 := hagree qu (by omega)
      rw [heqU, heqV, atB_rep3, atB_rep3, if_neg (by omega), if_pos (by omega), if_pos hlt] at h0
      cases h0
    · by_cases hgt : qv < qu
      · by_contra hc; have h0 := hagree qv (by omega)
        rw [heqU, heqV, atB_rep3, atB_rep3, if_pos hgt, if_neg (by omega), if_pos (by omega)] at h0
        cases h0
      · have hq_eq : qu = qv := by omega
        exfalso; apply hdiff_c
        rw [heqU, heqV, hq_eq]

theorem common_prefix_same {n : ℕ} (hn : 2 ≤ n) {C A_mid B_mid : List Bool} {x₀ x_l : Bool}
    (hAB_len : A_mid.length = B_mid.length)
    (hU : IsRot1 (C ++ ([x₀] ++ A_mid ++ [x_l]))
      (List.replicate n true ++ List.replicate (n + 1) false))
    (hV : IsRot1 (C ++ ([!x₀] ++ B_mid ++ [!x_l]))
      (List.replicate (n + 1) true ++ List.replicate n false)) :
    C.length ≤ n - 1 := by
  have hlenU : C.length + 1 + A_mid.length + 1 = 2 * n + 1 := by
    have := hU.length_eq; simp at this; omega
  have hagree : ∀ i < C.length,
      atB (C ++ ([x₀] ++ A_mid ++ [x_l])) i =
        atB (C ++ ([!x₀] ++ B_mid ++ [!x_l])) i := by
    intro i hi
    rw [atB_append C, atB_append C, if_pos hi, if_pos hi]
  have hdiff_c : atB (C ++ ([x₀] ++ A_mid ++ [x_l])) C.length ≠
      atB (C ++ ([!x₀] ++ B_mid ++ [!x_l])) C.length := by
    rw [atB_append C, atB_append C, if_neg (lt_irrefl _), if_neg (lt_irrefl _), Nat.sub_self]
    change x₀ ≠ !x₀
    cases x₀ <;> decide
  have hdiff_end : atB (C ++ ([x₀] ++ A_mid ++ [x_l])) (2 * n) ≠
      atB (C ++ ([!x₀] ++ B_mid ++ [!x_l])) (2 * n) := by
    have h2n_ge : ¬ (2 * n < C.length) := by omega
    rw [atB_append C _ (2 * n), atB_append C _ (2 * n), if_neg h2n_ge, if_neg h2n_ge]
    have hA_eq : [x₀] ++ A_mid ++ [x_l] = ([x₀] ++ A_mid) ++ [x_l] := rfl
    have hB_eq : [!x₀] ++ B_mid ++ [!x_l] = ([!x₀] ++ B_mid) ++ [!x_l] := rfl
    have hidxA : 2 * n - C.length = ([x₀] ++ A_mid).length := by simp; omega
    have hidxB : ([!x₀] ++ B_mid).length = ([x₀] ++ A_mid).length := by simp [hAB_len]
    rw [hA_eq, hB_eq, atB_append ([x₀] ++ A_mid), atB_append ([!x₀] ++ B_mid),
      hidxB, hidxA, if_neg (lt_irrefl _), if_neg (lt_irrefl _), Nat.sub_self]
    change x_l ≠ !x_l
    cases x_l <;> decide
  rcases isRot1_rep_two_forms (by omega) (by omega) hU with ⟨pu, hpu1, hpu2, heqU⟩ | ⟨qu, hqu1, hqu2, heqU⟩ <;>
  rcases isRot1_rep_two_forms (by omega) (by omega) hV with ⟨pv, hpv1, hpv2, heqV⟩ | ⟨qv, hqv1, hqv2, heqV⟩
  · by_cases hlt : pu < pv
    · have hle_pu : C.length ≤ pu := by
        by_contra hc; have h0 := hagree pu (by omega)
        rw [heqU, heqV, atB_rep3, atB_rep3, if_neg (by omega), if_pos (by omega), if_pos hlt] at h0
        cases h0
      by_cases hpu_lt : pu ≤ n - 1
      · omega
      · have hp_vals : pu = n ∧ pv = n + 1 := by omega
        exfalso; apply hdiff_end
        rw [heqU, heqV, hp_vals.1, hp_vals.2, Nat.sub_self, atB_rep3, atB_rep3,
          if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
    · by_cases hgt : pv < pu
      · by_contra hc; have h0 := hagree pv (by omega)
        rw [heqU, heqV, atB_rep3, atB_rep3, if_pos hgt, if_neg (by omega), if_pos (by omega)] at h0
        cases h0
      · have hp_eq : pv = pu := by omega
        rw [hp_eq] at heqV
        by_cases hpu_n : pu < n
        · exfalso; apply hdiff_end
          rw [heqU, heqV, atB_rep3, atB_rep3,
            if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · have hpu_eq : pu = n := by omega
          exfalso; apply hdiff_c
          have hc_lt : C.length < 2 * n := by omega
          rw [heqU, heqV, hpu_eq, atB_rep3, atB_rep3]
          by_cases h1 : C.length < n
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_pos (by omega), if_neg h1, if_pos (by omega)]
  · by_contra hc; have h0 := hagree 0 (by omega)
    rw [heqU, heqV, atB_rep3, atB_rep3, if_pos (by omega), if_pos (by omega)] at h0
    cases h0
  · by_contra hc; have h0 := hagree 0 (by omega)
    rw [heqU, heqV, atB_rep3, atB_rep3, if_pos (by omega), if_pos (by omega)] at h0
    cases h0
  · by_cases hlt : qu < qv
    · by_contra hc; have h0 := hagree qu (by omega)
      rw [heqU, heqV, atB_rep3, atB_rep3, if_neg (by omega), if_pos (by omega), if_pos hlt] at h0
      cases h0
    · by_cases hgt : qv < qu
      · have hle_qv : C.length ≤ qv := by
          by_contra hc; have h0 := hagree qv (by omega)
          rw [heqU, heqV, atB_rep3, atB_rep3, if_pos hgt, if_neg (by omega), if_pos (by omega)] at h0
          cases h0
        by_cases hqv_lt : qv ≤ n - 1
        · omega
        · have hq_vals : qv = n ∧ qu = n + 1 := by omega
          exfalso; apply hdiff_end
          rw [heqU, heqV, hq_vals.1, hq_vals.2, Nat.sub_self, atB_rep3, atB_rep3,
            if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]
      · have hq_eq : qv = qu := by omega
        rw [hq_eq] at heqV hqv2
        by_cases hqu_n : qu < n
        · exfalso; apply hdiff_end
          rw [heqU, heqV, atB_rep3, atB_rep3,
            if_neg (by omega), if_neg (by omega), if_pos (by omega),
            if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · have hqu_eq : qu = n := by omega
          exfalso; apply hdiff_c
          have hc_lt : C.length < 2 * n := by omega
          rw [heqU, heqV, hqu_eq, atB_rep3, atB_rep3]
          by_cases h1 : C.length < n
          · rw [if_pos h1, if_pos h1]
          · rw [if_neg h1, if_pos (by omega), if_neg h1, if_pos (by omega)]

private theorem exists_triple_of_atB :
    ∀ (L : List Bool) (k : ℕ) (b : Bool),
      k + 3 ≤ L.length →
      atB L k = b → atB L (k + 1) = b → atB L (k + 2) = b →
      ∃ u v, L = u ++ [b, b, b] ++ v
  | L, 0, b, hlen, h0, h1, h2 => by
      rcases L with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩ <;> simp at hlen
      simp [atB] at h0 h1 h2
      subst h0; subst h1; subst h2
      exact ⟨[], rest, rfl⟩
  | [], _ + 1, _, hlen, _, _, _ => by simp at hlen
  | x :: xs, k + 1, b, hlen, h0, h1, h2 => by
      simp only [List.length_cons] at hlen
      simp only [atB] at h0 h1 h2
      obtain ⟨u, v, heq⟩ := exists_triple_of_atB xs k b (by omega) h0 h1 h2
      exact ⟨x :: u, v, by rw [heq]; simp⟩

theorem amid_ge5_has_triple {n : ℕ} (hn : 5 ≤ n) {C A_mid : List Bool} {x₀ x_l : Bool}
    (hA_len : 5 ≤ A_mid.length)
    (hU : IsRot1 (C ++ ([x₀] ++ A_mid ++ [x_l]))
      (List.replicate n true ++ List.replicate (n + 1) false)) :
    ∃ u v b, A_mid = u ++ [b, b, b] ++ v := by
  let st := C.length + 1
  have hlenU : C.length + 1 + A_mid.length + 1 = 2 * n + 1 := by
    have := hU.length_eq; simp at this; omega
  have hget : ∀ j < A_mid.length,
      atB A_mid j = atB (C ++ ([x₀] ++ A_mid ++ [x_l])) (st + j) := by
    intro j hj
    have h1 : C ++ ([x₀] ++ A_mid ++ [x_l]) = (C ++ [x₀]) ++ (A_mid ++ [x_l]) := by
      simp [List.append_assoc]
    rw [h1, atB_append (C ++ [x₀])]
    have hcl : (C ++ [x₀]).length = st := by simp [st]
    rw [hcl, if_neg (by omega), show st + j - st = j by omega,
      atB_append A_mid, if_pos hj]
  have hrep_window : ∀ (p q r : ℕ) (b₁ b₂ : Bool),
      3 ≤ q → p + q + r = 2 * n + 1 →
      (C ++ ([x₀] ++ A_mid ++ [x_l])) =
        List.replicate p b₁ ++ List.replicate q b₂ ++ List.replicate r b₁ →
      ∃ k ≤ 2, ∃ b,
        atB A_mid k = b ∧ atB A_mid (k + 1) = b ∧ atB A_mid (k + 2) = b := by
    intro p q r b₁ b₂ hq hsum heq
    have hval : ∀ j ≤ 4, atB A_mid j =
        if st + j < p then b₁
        else if st + j < p + q then b₂
        else b₁ := by
      intro j hj
      rw [hget j (by omega), heq, atB_rep3]
      split_ifs with c1 c2 c3
      · rfl
      · rfl
      · rfl
      · exfalso; dsimp [st] at c3; omega
    by_cases hp1 : st + 2 < p
    · refine ⟨0, by decide, b₁, ?_, ?_, ?_⟩ <;>
        (rw [hval _ (by decide), if_pos (by omega)])
    · by_cases hp2 : p ≤ st
      · by_cases hq1 : st + 2 < p + q
        · refine ⟨0, by decide, b₂, ?_, ?_, ?_⟩ <;>
            (rw [hval _ (by decide), if_neg (by omega), if_pos (by omega)])
        · refine ⟨2, by decide, b₁, ?_, ?_, ?_⟩ <;>
            (rw [hval _ (by decide), if_neg (by omega), if_neg (by omega)])
      · by_cases hpeq : p = st + 1
        · refine ⟨1, by decide, b₂, ?_, ?_, ?_⟩ <;>
            (rw [hval _ (by decide), if_neg (by omega), if_pos (by omega)])
        · refine ⟨2, by decide, b₂, ?_, ?_, ?_⟩ <;>
            (rw [hval _ (by decide), if_neg (by omega), if_pos (by omega)])
  rcases isRot1_rep_two_forms (by omega) (by omega) hU with ⟨pu, _, hpu2, heqU⟩ | ⟨qu, _, hqu2, heqU⟩
  · obtain ⟨k, hk, b, h0, h1, h2⟩ :=
      hrep_window pu (n + 1) (n - pu) true false (by omega) (by omega) heqU
    obtain ⟨u, v, heq⟩ := exists_triple_of_atB A_mid k b (by omega) h0 h1 h2
    exact ⟨u, v, b, heq⟩
  · obtain ⟨k, hk, b, h0, h1, h2⟩ :=
      hrep_window qu n (n + 1 - qu) false true (by omega) (by omega) heqU
    obtain ⟨u, v, heq⟩ := exists_triple_of_atB A_mid k b (by omega) h0 h1 h2
    exact ⟨u, v, b, heq⟩

-- Computable check for `n = 3` and `n = 4` odd-seam (`M = [.a]`)

def rotAt (i : ℕ) (L : List Bool) : List Bool :=
  L.drop i ++ L.take i

theorem isRot1_to_rotAt {L W : List Bool} (hL : L ≠ []) (h : IsRot1 W L) :
    ∃ i < L.length, W = rotAt i L := by
  obtain ⟨p, s, rfl, hsp⟩ := h
  by_cases hs0 : s.length = L.length
  · have hp0 : p = [] := by
      have := congrArg List.length hsp; simp [hs0] at this; exact this
    subst hp0
    have hsL : s = L := by simpa using hsp.symm
    subst hsL
    refine ⟨0, List.length_pos_iff.mpr hL, ?_⟩
    simp [rotAt]
  · have hslt : s.length < L.length := by
      have := congrArg List.length hsp; simp at this; omega
    refine ⟨s.length, hslt, ?_⟩
    unfold rotAt
    rw [hsp, List.drop_left, List.take_left]

def checkOddSameN (n : ℕ) : Bool :=
  let base := List.replicate n true ++ List.replicate (n + 1) false
  (List.range (2 * n + 1)).all (fun iu =>
    (List.range (2 * n + 1)).all (fun iv =>
      let L := cycRedC2C3 (evalList (wordB (rotAt iu base) ++ [.a] ++ wordB (rotAt iv base) ++ [.a]))
      (L.length == 1) || (decide (2 * n + 2 ≤ L.length) && decide (1 ≤ cycRun3 L))))

private theorem checkOddSame_3_4 : checkOddSameN 3 = true ∧ checkOddSameN 4 = true := by
  decide

theorem two_T_c2c3_spectrum {n : ℕ} (hn : 3 ≤ n) (g : Equiv.Perm RedC2C3)
    (hg : g ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))) :
    (let W_opp := rhoC2C3 (TnWord n) * g * (rhoC2C3 (TnWord n))⁻¹ * g⁻¹
     (cycRedC2C3 (evalWord W_opp)).length = 0 ∨
       2 * n ≤ (cycRedC2C3 (evalWord W_opp)).length) ∧
    (let W_same := rhoC2C3 (TnWord n) * g * rhoC2C3 (TnWord n) * g⁻¹
     (cycRedC2C3 (evalWord W_same)).length = 1 ∨
       (2 * n + 2 ≤ (cycRedC2C3 (evalWord W_same)).length ∧
         1 ≤ cycRun3 (cycRedC2C3 (evalWord W_same)))) := by
  let H := Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))
  let EU₀ := List.replicate n true ++ List.replicate (n + 1) false
  let EV_opp := List.replicate (n + 1) true ++ List.replicate n false
  have hEU0_ne : EU₀ ≠ [] := by dsimp [EU₀]; intro h; have := congrArg List.length h; simp at this
  have hEVopp_ne : EV_opp ≠ [] := by dsimp [EV_opp]; intro h; have := congrArg List.length h; simp at this
  constructor
  · intro W_opp
    have hW_eq : W_opp = evalAlt false EU₀ * evalSyl (evalWord g) * evalAlt true EV_opp *
        (evalSyl (evalWord g))⁻¹ := by
      dsimp [W_opp, evalAlt, EU₀, EV_opp]
      rw [evalSyl_evalWord hg, ← rhoC2C3_TnWord_wordB, ← rhoC2C3_TnWord_inv_wordB]
    have hW_mem : W_opp ∈ H := by
      rw [hW_eq]
      exact H.mul_mem (H.mul_mem (H.mul_mem (evalAlt_mem_closure _ _) (evalSyl_mem_closure _))
        (evalAlt_mem_closure _ _)) (H.inv_mem (evalSyl_mem_closure _))
    obtain ⟨K, EU', EV', hK, hrotU, hrotV, htri⟩ :=
      bridge_trichotomy (evalWord g).length false EU₀ true EV_opp (evalWord g) rfl
        (g emptyRed).2 hEU0_ne hEVopp_ne
    rw [← hW_eq] at htri
    have hrot_conj := isRotEqv_cycRed_conj_closure hK hW_mem
    have hlen_K : (cycRedC2C3 (evalWord W_opp)).length =
        (cycRedC2C3 (evalWord (K * W_opp * K⁻¹))).length :=
      (isRotEqv_length hrot_conj).symm
    rw [hlen_K]
    rcases htri with hM0 | hMa | ⟨b_u, b_v, b_du, b_dv, EU_sub, EV_sub, G_mid,
        hEU_sub, _, hG_ne, hG_red, hG_head, hG_last, hLong⟩
    · rw [hM0]
      have hne : EU' ++ EV' ≠ [] := by
        intro h0; exact (hrotU.ne_nil hEU0_ne) (List.append_eq_nil_iff.mp h0).1
      rw [evalWord_evalSyl (isRedC2C3_wordB _), cycRedC2C3_wordB hne]
      have hlU := hrotU.length_eq; have hlV := hrotV.length_eq
      dsimp [EU₀, EV_opp] at hlU hlV
      right; simp at hlU hlV ⊢; omega
    · have hMa' : K * W_opp * K⁻¹ = evalSyl (wordB EU') * (evalSyl (wordB (dualNecklace EV')))⁻¹ := by
        rw [hMa, mul_assoc (evalSyl (wordB EU')), mul_assoc (evalSyl (wordB EU')), actA_conj_wordB]
      have hEV''_rot : IsRot1 (dualNecklace EV') EU₀ := by
        have h1 := hrotV.dualNecklace_rot
        dsimp [EV_opp] at h1
        rw [dualNecklace_rep_append] at h1
        exact h1
      have hlen_eq : EU'.length = (dualNecklace EV').length :=
        hrotU.length_eq.trans hEV''_rot.length_eq.symm
      obtain ⟨P, S, rA, rB, heqA, heqB, _, hr_cases⟩ := stripBoth_exists hlen_eq
      have hconjP :
          (evalSyl (wordB P))⁻¹ * (K * W_opp * K⁻¹) * evalSyl (wordB P) =
            evalSyl (wordB rA) * (evalSyl (wordB rB))⁻¹ := by
        rw [hMa', heqA, heqB, wordB_cancel_suffix (P ++ rA) (P ++ rB) S, wordB_cancel_prefix_conj]
      have hP_mem : (evalSyl (wordB P))⁻¹ ∈ H := H.inv_mem (evalSyl_mem_closure _)
      have hKW_mem : K * W_opp * K⁻¹ ∈ H := H.mul_mem (H.mul_mem hK hW_mem) (H.inv_mem hK)
      have hrotP : IsRotEqv
          (cycRedC2C3 (evalWord ((evalSyl (wordB P))⁻¹ * (K * W_opp * K⁻¹) * evalSyl (wordB P))))
          (cycRedC2C3 (evalWord (K * W_opp * K⁻¹))) := by
        simpa using isRotEqv_cycRed_conj_closure hP_mem hKW_mem
      rw [← isRotEqv_length hrotP, hconjP]
      rcases hr_cases with ⟨rfl, rfl⟩ | ⟨x₀, rfl, rfl⟩ | ⟨x₀, x_l, A_mid, B_mid, rfl, rfl, hAB⟩
      · left; rfl
      · exfalso
        have hrot_SP_U : IsRot1 ((S ++ P) ++ [x₀]) EU₀ :=
          IsRot1.trans ⟨S, P ++ [x₀], List.append_assoc S P [x₀],
            by rw [heqA, List.append_assoc]⟩ hrotU
        have hrot_SP_V : IsRot1 ((S ++ P) ++ [!x₀]) EU₀ :=
          IsRot1.trans ⟨S, P ++ [!x₀], List.append_assoc S P [!x₀],
            by rw [heqB, List.append_assoc]⟩ hEV''_rot
        have hle := common_prefix_opp (by omega) hrot_SP_U hrot_SP_V
        have hlsum : P.length + 1 + S.length = 2 * n + 1 := by
          have := hrotU.length_eq; rw [heqA] at this; dsimp [EU₀] at this; simp at this; omega
        simp at hle; omega
      · have hrot_SP_U : IsRot1 ((S ++ P) ++ ([x₀] ++ A_mid ++ [x_l])) EU₀ :=
          IsRot1.trans ⟨S, P ++ ([x₀] ++ A_mid ++ [x_l]), List.append_assoc S P _,
            by rw [heqA, List.append_assoc]⟩ hrotU
        have hrot_SP_V : IsRot1 ((S ++ P) ++ ([!x₀] ++ B_mid ++ [!x_l])) EU₀ :=
          IsRot1.trans ⟨S, P ++ ([!x₀] ++ B_mid ++ [!x_l]), List.append_assoc S P _,
            by rw [heqB, List.append_assoc]⟩ hEV''_rot
        have hle := common_prefix_opp (by omega) hrot_SP_U hrot_SP_V
        have hlsum : (S ++ P).length + 1 + A_mid.length + 1 = 2 * n + 1 := by
          have := hrotU.length_eq; rw [heqA] at this; dsimp [EU₀] at this; simp at this ⊢; omega
        have hcx := wordB_ends_mismatch x₀ x_l A_mid B_mid
        have hrem_mem : evalSyl (wordB ([x₀] ++ A_mid ++ [x_l])) *
            (evalSyl (wordB ([!x₀] ++ B_mid ++ [!x_l])))⁻¹ ∈ H :=
          H.mul_mem (evalSyl_mem_closure _) (H.inv_mem (evalSyl_mem_closure _))
        have hrotX := isRotEqv_cycRed_conj_closure (sylPerm_mem_closure (cSyl x₀)) hrem_mem
        rw [← isRotEqv_length hrotX, hcx, (cycRedC2C3_ends_mismatch x₀ x_l A_mid B_mid).1]
        right
        simp only [List.length_append, List.length_cons, List.length_nil,
          (cycRedC2C3_ends_mismatch x₀ x_l A_mid B_mid).2, ← hAB]
        simp at hle hlsum; omega
    · rw [hLong, cycRedC2C3_longBridge b_u b_v EU_sub EV_sub G_mid hG_ne hG_red hG_head hG_last]
      have hlU : EU_sub.length + 1 = 2 * n + 1 := by
        have := hrotU.length_eq; dsimp [EU₀] at this
        rcases hEU_sub with h | h <;> (rw [h] at this; simp at this; omega)
      right
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  · intro W_same
    have hW_eq : W_same = evalAlt false EU₀ * evalSyl (evalWord g) * evalAlt false EU₀ *
        (evalSyl (evalWord g))⁻¹ := by
      dsimp [W_same, evalAlt, EU₀]
      rw [evalSyl_evalWord hg, ← rhoC2C3_TnWord_wordB]
    have hW_mem : W_same ∈ H := by
      rw [hW_eq]
      exact H.mul_mem (H.mul_mem (H.mul_mem (evalAlt_mem_closure _ _) (evalSyl_mem_closure _))
        (evalAlt_mem_closure _ _)) (H.inv_mem (evalSyl_mem_closure _))
    obtain ⟨K, EU', EV', hK, hrotU, hrotV, htri⟩ :=
      bridge_trichotomy (evalWord g).length false EU₀ false EU₀ (evalWord g) rfl
        (g emptyRed).2 hEU0_ne hEU0_ne
    rw [← hW_eq] at htri
    have hrot_conj := isRotEqv_cycRed_conj_closure hK hW_mem
    have hlen_K : (cycRedC2C3 (evalWord W_same)).length =
        (cycRedC2C3 (evalWord (K * W_same * K⁻¹))).length :=
      (isRotEqv_length hrot_conj).symm
    have hrun_K : cycRun3 (cycRedC2C3 (evalWord W_same)) =
        cycRun3 (cycRedC2C3 (evalWord (K * W_same * K⁻¹))) :=
      (cycRun3_of_isRotEqv hrot_conj).symm
    rw [hlen_K, hrun_K]
    rcases htri with hM0 | hMa | ⟨b_u, b_v, b_du, b_dv, EU_sub, EV_sub, G_mid,
        hEU_sub, _, hG_ne, hG_red, hG_head, hG_last, hLong⟩
    · rw [hM0]
      have hne : EU' ++ EV' ≠ [] := by
        intro h0; exact (hrotU.ne_nil hEU0_ne) (List.append_eq_nil_iff.mp h0).1
      rw [evalWord_evalSyl (isRedC2C3_wordB _), cycRedC2C3_wordB hne]
      obtain ⟨u, v, x, htr⟩ := rot_rep_sub_has_triple hn hrotU (Or.inl rfl)
      have hlU := hrotU.length_eq; have hlV := hrotV.length_eq
      dsimp [EU₀] at hlU hlV
      right; refine ⟨by simp at hlU hlV ⊢; omega, ?_⟩
      rw [htr]
      simpa [List.append_assoc] using cycRun3_pos_of_triple u (v ++ EV') x
    · by_cases hn5 : 5 ≤ n
      · have hMa' : K * W_same * K⁻¹ =
            evalSyl (wordB EU') * (evalSyl (wordB (dualNecklace EV')))⁻¹ := by
          rw [hMa, mul_assoc (evalSyl (wordB EU')), mul_assoc (evalSyl (wordB EU')), actA_conj_wordB]
        have hEV''_rot : IsRot1 (dualNecklace EV') EV_opp := by
          have h1 := hrotV.dualNecklace_rot
          dsimp [EU₀] at h1
          rw [dualNecklace_rep_append] at h1
          exact h1
        have hlen_eq : EU'.length = (dualNecklace EV').length :=
          hrotU.length_eq.trans (hEV''_rot.length_eq.trans (by dsimp [EU₀, EV_opp]; simp; omega)).symm
        obtain ⟨P, S, rA, rB, heqA, heqB, _, hr_cases⟩ := stripBoth_exists hlen_eq
        have hconjP :
            (evalSyl (wordB P))⁻¹ * (K * W_same * K⁻¹) * evalSyl (wordB P) =
              evalSyl (wordB rA) * (evalSyl (wordB rB))⁻¹ := by
          rw [hMa', heqA, heqB, wordB_cancel_suffix (P ++ rA) (P ++ rB) S, wordB_cancel_prefix_conj]
        have hP_mem : (evalSyl (wordB P))⁻¹ ∈ H := H.inv_mem (evalSyl_mem_closure _)
        have hKW_mem : K * W_same * K⁻¹ ∈ H := H.mul_mem (H.mul_mem hK hW_mem) (H.inv_mem hK)
        have hrotP : IsRotEqv
            (cycRedC2C3 (evalWord ((evalSyl (wordB P))⁻¹ * (K * W_same * K⁻¹) * evalSyl (wordB P))))
            (cycRedC2C3 (evalWord (K * W_same * K⁻¹))) := by
          simpa using isRotEqv_cycRed_conj_closure hP_mem hKW_mem
        rw [← isRotEqv_length hrotP, ← cycRun3_of_isRotEqv hrotP, hconjP]
        rcases hr_cases with ⟨rfl, rfl⟩ | ⟨x₀, rfl, rfl⟩ | ⟨x₀, x_l, A_mid, B_mid, rfl, rfl, hAB⟩
        · exfalso
          have heq_UV : EU' = dualNecklace EV' := by rw [heqA, heqB]
          have hc1 : EU'.count true = n := by
            obtain ⟨p, s, rfl, hsp⟩ := hrotU
            have := congrArg (fun L => L.count true) hsp
            dsimp [EU₀] at this
            simp [List.count_append, List.count_replicate] at this ⊢; omega
          have hc2 : (dualNecklace EV').count true = n + 1 := by
            obtain ⟨p, s, hd_eq, hsp⟩ := hEV''_rot
            have := congrArg (fun L => L.count true) hsp
            dsimp [EV_opp] at this
            rw [hd_eq]
            simp [List.count_append, List.count_replicate] at this ⊢; omega
          rw [heq_UV, hc2] at hc1; omega
        · left
          rw [wordB_singleton_mismatch x₀]
          cases x₀ <;> rfl
        · right
          have hrot_SP_U : IsRot1 ((S ++ P) ++ ([x₀] ++ A_mid ++ [x_l])) EU₀ :=
            IsRot1.trans ⟨S, P ++ ([x₀] ++ A_mid ++ [x_l]), List.append_assoc S P _,
              by rw [heqA, List.append_assoc]⟩ hrotU
          have hrot_SP_V : IsRot1 ((S ++ P) ++ ([!x₀] ++ B_mid ++ [!x_l])) EV_opp :=
            IsRot1.trans ⟨S, P ++ ([!x₀] ++ B_mid ++ [!x_l]), List.append_assoc S P _,
              by rw [heqB, List.append_assoc]⟩ hEV''_rot
          have hle := common_prefix_same (by omega) hAB hrot_SP_U hrot_SP_V
          have hlsum : (S ++ P).length + 1 + A_mid.length + 1 = 2 * n + 1 := by
            have := hrotU.length_eq; rw [heqA] at this; dsimp [EU₀] at this; simp at this ⊢; omega
          have hA_ge5 : 5 ≤ A_mid.length := by omega
          obtain ⟨u, v, b, hAmid_tr⟩ := amid_ge5_has_triple hn5 hA_ge5 hrot_SP_U
          have hcx := wordB_ends_mismatch x₀ x_l A_mid B_mid
          have hrem_mem : evalSyl (wordB ([x₀] ++ A_mid ++ [x_l])) *
              (evalSyl (wordB ([!x₀] ++ B_mid ++ [!x_l])))⁻¹ ∈ H :=
            H.mul_mem (evalSyl_mem_closure _) (H.inv_mem (evalSyl_mem_closure _))
          have hrotX := isRotEqv_cycRed_conj_closure (sylPerm_mem_closure (cSyl x₀)) hrem_mem
          rw [← isRotEqv_length hrotX, ← cycRun3_of_isRotEqv hrotX, hcx,
            (cycRedC2C3_ends_mismatch x₀ x_l A_mid B_mid).1]
          refine ⟨?_, ?_⟩
          · simp only [List.length_append, List.length_cons, List.length_nil,
              (cycRedC2C3_ends_mismatch x₀ x_l A_mid B_mid).2, ← hAB]
            omega
          · rw [hAmid_tr]
            simpa [List.append_assoc] using
              cycRun3_pos_of_triple ([!x₀] ++ u)
                (v ++ [!x_l] ++ cResidues (revInvList (.a :: wordB B_mid))) b
      · have hn34 : n = 3 ∨ n = 4 := by omega
        obtain ⟨iu, hiu, rfl⟩ := isRot1_to_rotAt hEU0_ne hrotU
        obtain ⟨iv, hiv, rfl⟩ := isRot1_to_rotAt hEU0_ne hrotV
        have hlen_EU0 : EU₀.length = 2 * n + 1 := by dsimp [EU₀]; simp; omega
        rw [hlen_EU0] at hiu hiv
        have hMa_list : evalWord (K * W_same * K⁻¹) =
            evalList (wordB (rotAt iu EU₀) ++ [.a] ++ wordB (rotAt iv EU₀) ++ [.a]) := by
          rw [hMa, actA_inv_eq, ← evalWord_evalSyl_eq_evalList]
          simp [evalSyl_append, evalSyl, mul_assoc]
        rw [hMa_list]
        rcases hn34 with rfl | rfl
        · have hc3 := checkOddSame_3_4.1
          unfold checkOddSameN at hc3
          have h1 := List.all_eq_true.mp hc3 iu (List.mem_range.mpr hiu)
          have h2 := List.all_eq_true.mp h1 iv (List.mem_range.mpr hiv)
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2
        · have hc4 := checkOddSame_3_4.2
          unfold checkOddSameN at hc4
          have h1 := List.all_eq_true.mp hc4 iu (List.mem_range.mpr hiu)
          have h2 := List.all_eq_true.mp h1 iv (List.mem_range.mpr hiv)
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h2
          exact h2
    · rw [hLong, cycRedC2C3_longBridge b_u b_v EU_sub EV_sub G_mid hG_ne hG_red hG_head hG_last]
      obtain ⟨u, v, x, htr⟩ := rot_rep_sub_has_triple hn hrotU
        (by rcases hEU_sub with h | h; exact Or.inr (Or.inl ⟨b_du, h⟩); exact Or.inr (Or.inr ⟨b_du, h⟩))
      have hlU : EU_sub.length + 1 = 2 * n + 1 := by
        have := hrotU.length_eq; dsimp [EU₀] at this
        rcases hEU_sub with h | h <;> (rw [h] at this; simp at this; omega)
      right; refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rw [htr]
        simpa [List.append_assoc] using
          cycRun3_pos_of_triple ([b_u] ++ u)
            (v ++ [b_u] ++ cResidues G_mid ++ ([b_v] ++ EV_sub ++ [b_v]) ++
              cResidues (revInvList G_mid)) x

-- ============================================================================
-- Section 4: `wPos` `C₂ * C₃` Evaluation & Unconditional `Theorem B2` (All `n ≥ 3`)
-- ============================================================================

private theorem evalSyl_wordB_rep_tf (k : ℕ) :
    evalSyl (wordB (repL k [true, false])) = (permX * permY⁻¹) ^ k := by
  have hy_inv : permY⁻¹ = actC * actA := by
    unfold permY
    apply inv_eq_of_mul_eq_one_right
    calc (actA * actC ^ 2) * (actC * actA)
        = actA * actC ^ 3 * actA := by group
      _ = actA * actA := by rw [actC_cube, mul_one]
      _ = 1 := actA_sq
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [repL, wordB_append, evalSyl_append, ih, pow_succ']
      change (actC ^ 2 * (actA * (actC * (actA * 1)))) * (permX * permY⁻¹) ^ m = _
      rw [hy_inv]; unfold permX; group

theorem cycRedC2C3_wPos (k : ℕ) :
    cycRedC2C3 (evalWord (rhoC2C3 (wPos k))) =
      repL (k + 1) [true, false] ++ [false] ++ repL k [true, false] ++ [false] := by
  have hrho : rhoC2C3 (wPos k) =
      evalSyl (wordB (repL (k + 1) [true, false] ++ [false] ++ repL k [true, false] ++ [false])) := by
    unfold wPos
    simp only [wordB_append, evalSyl_append, evalSyl_wordB_rep_tf,
      map_mul, map_pow, map_inv, rhoC2C3_gx, rhoC2C3_gy]
    have hf : evalSyl (wordB [false]) = permY⁻¹ := by
      unfold permY
      symm; apply inv_eq_of_mul_eq_one_right
      simp only [wordB, evalSyl, cSyl, sylPerm]
      calc (actA * actC ^ 2) * (actC * (actA * 1))
          = actA * actC ^ 3 * actA := by group
        _ = actA * actA := by rw [actC_cube, mul_one]
        _ = 1 := actA_sq
    rw [hf]
  rw [hrho, evalWord_evalSyl (isRedC2C3_wordB _), cycRedC2C3_wordB (by simp)]

private theorem no_wPos_match_same {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    (g_conj g : Equiv.Perm RedC2C3)
    (hgc : g_conj ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)))
    (hg : g ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)))
    (heq : g_conj * rhoC2C3 (wPos k) * g_conj⁻¹ =
      rhoC2C3 (TnWord n) * g * rhoC2C3 (TnWord n) * g⁻¹) : False := by
  have hspec := (two_T_c2c3_spectrum hn g hg).2
  dsimp only at hspec
  rw [← heq] at hspec
  have hrot := isRotEqv_cycRed_conj_closure hgc (rhoC2C3_mem_closure (wPos k))
  have hlen := isRotEqv_length hrot
  have hrun := cycRun3_of_isRotEqv hrot
  rw [cycRedC2C3_wPos] at hlen hrun
  rcases k with _ | m
  · have hl4 : (repL 1 [true, false] ++ [false] ++ repL 0 [true, false] ++ [false]).length = 4 := rfl
    rw [hl4] at hlen
    rcases hspec with h1 | ⟨hge, _⟩ <;> omega
  · have hr0 := cycRun3_wPos_succ_zero m
    rw [hr0] at hrun
    have hl_ge : 4 ≤ (repL (m + 2) [true, false] ++ [false] ++ repL (m + 1) [true, false] ++ [false]).length := by
      simp [repL]
    rcases hspec with h1 | ⟨_, hr_pos⟩
    · have h1' : (repL (m + 2) [true, false] ++ [false] ++ repL (m + 1) [true, false] ++ [false]).length = 1 :=
        hlen.symm.trans h1
      omega
    · have h0 : cycRun3 (cycRedC2C3 (evalWord (g_conj * rhoC2C3 (wPos (m + 1)) * g_conj⁻¹))) = 0 := hrun
      exact absurd (h0 ▸ hr_pos : 1 ≤ 0) (by decide)

private theorem theoremB2_same_pos {n : ℕ} (hn : 3 ≤ n) (w : Word 2)
    (hw : IsPrimitive w)
    (he0 : ∃ r : ℤ, expSum 0 w = r + 2 * (n : ℤ) ∧ expSum 1 w = -r - 2 * ((n : ℤ) + 1))
    (hrho : ∃ c₁ c₂ : Word 2,
      rhoC2C3 w = (rhoC2C3 c₁ * rhoC2C3 (TnWord n) * (rhoC2C3 c₁)⁻¹) *
        (rhoC2C3 c₂ * rhoC2C3 (TnWord n) * (rhoC2C3 c₂)⁻¹)) :
    IsConj w (gx * gy)⁻¹ := by
  obtain ⟨r, hx0, hx1⟩ := he0
  obtain ⟨c₁, c₂, hw_rho⟩ := hrho
  let A := expSum 0 w
  have he1 : expSum 1 w = -A - 2 := by dsimp [A]; omega
  obtain ⟨b, d, hbez⟩ := isPrimitive_bezout hw
  have hA_odd : A % 2 ≠ 0 := by
    intro heven
    have h2 : 2 ∣ A * d - b * (-A - 2) := by
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero heven
      refine ⟨q * d + b * q + b, ?_⟩
      rw [hq]; ring
    change A * d - b * expSum 1 w = 1 ∨ A * d - b * expSum 1 w = -1 at hbez
    rw [he1] at hbez
    rcases h2 with ⟨k, hk⟩
    rcases hbez with h1 | h1 <;> omega
  by_cases hAm1 : A = -1
  · apply primitive_conj_of_expSum w (gx * gy)⁻¹ hw (isPrimitive_inv isPrimitive_gx_mul_gy)
    · change A = _; rw [hAm1]; simp [expSum_inv, expSum_mul, expSum_of, gx, gy]
    · rw [he1, hAm1]; simp [expSum_inv, expSum_mul, expSum_of, gx, gy]
  · exfalso
    let g_rel := (rhoC2C3 c₁)⁻¹ * rhoC2C3 c₂
    have hg_mem : g_rel ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)) := by
      simpa [g_rel, map_mul, map_inv] using rhoC2C3_mem_closure (c₁⁻¹ * c₂)
    have hw_conj_T : (rhoC2C3 c₁)⁻¹ * rhoC2C3 w * rhoC2C3 c₁ =
        rhoC2C3 (TnWord n) * g_rel * rhoC2C3 (TnWord n) * g_rel⁻¹ := by
      dsimp [g_rel]; rw [hw_rho]; group
    by_cases hA_pos : 1 ≤ A
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, A = 2 * (k : ℤ) + 1 :=
        ⟨((A - 1) / 2).toNat, by omega⟩
      have hc : IsConj (wPos k) w := by
        apply primitive_conj_of_expSum (wPos k) w (isPrimitive_wPos k) hw
        · rw [(expSum_wPos k).1]; exact hk.symm
        · rw [(expSum_wPos k).2, he1, hk]; ring
      obtain ⟨u, hu⟩ := isConj_iff.mp hc
      have hru : rhoC2C3 u * rhoC2C3 (wPos k) * (rhoC2C3 u)⁻¹ = rhoC2C3 w := by
        have := congrArg rhoC2C3 hu
        rwa [map_mul, map_mul, map_inv] at this
      have hcomb : ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u) * rhoC2C3 (wPos k) *
          ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u)⁻¹ =
          rhoC2C3 (TnWord n) * g_rel * rhoC2C3 (TnWord n) * g_rel⁻¹ := by
        calc ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u) * rhoC2C3 (wPos k) * ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u)⁻¹
            = (rhoC2C3 c₁)⁻¹ * (rhoC2C3 u * rhoC2C3 (wPos k) * (rhoC2C3 u)⁻¹) * rhoC2C3 c₁ := by group
          _ = (rhoC2C3 c₁)⁻¹ * rhoC2C3 w * rhoC2C3 c₁ := by rw [hru]
          _ = _ := hw_conj_T
      exact no_wPos_match_same hn k ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u) g_rel
        (by simpa [map_mul, map_inv] using rhoC2C3_mem_closure (c₁⁻¹ * u)) hg_mem hcomb
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, A = -(2 * (k : ℤ) + 3) :=
        ⟨((-A - 3) / 2).toNat, by omega⟩
      have hc : IsConj (autSwapXY (wPos k)) w := by
        apply primitive_conj_of_expSum (autSwapXY (wPos k)) w
          (isPrimitive_autSwapXY (isPrimitive_wPos k)) hw
        · rw [(expSum_autSwapXY _).1, (expSum_wPos k).2]; exact hk.symm
        · rw [(expSum_autSwapXY _).2, (expSum_wPos k).1, he1, hk]; ring
      obtain ⟨u, hu⟩ := isConj_iff.mp hc
      let dlt : Word 2 := gx * gy * gx
      have hru : rhoC2C3 (u * dlt) * rhoC2C3 (wPos k) * (rhoC2C3 (u * dlt))⁻¹ = rhoC2C3 w := by
        have h1 := congrArg rhoC2C3 hu
        rw [map_mul, map_mul, map_inv, rhoC2C3_autSwapXY, ← rhoC2C3_delta_eq_actA] at h1
        simp only [map_mul, mul_inv_rev]
        calc rhoC2C3 u * rhoC2C3 dlt * rhoC2C3 (wPos k) * ((rhoC2C3 dlt)⁻¹ * (rhoC2C3 u)⁻¹)
            = rhoC2C3 u * (rhoC2C3 dlt * rhoC2C3 (wPos k) * (rhoC2C3 dlt)⁻¹) * (rhoC2C3 u)⁻¹ := by group
          _ = rhoC2C3 w := h1
      have hcomb : ((rhoC2C3 c₁)⁻¹ * rhoC2C3 (u * dlt)) * rhoC2C3 (wPos k) *
          ((rhoC2C3 c₁)⁻¹ * rhoC2C3 (u * dlt))⁻¹ =
          rhoC2C3 (TnWord n) * g_rel * rhoC2C3 (TnWord n) * g_rel⁻¹ := by
        calc ((rhoC2C3 c₁)⁻¹ * rhoC2C3 (u * dlt)) * rhoC2C3 (wPos k) *
              ((rhoC2C3 c₁)⁻¹ * rhoC2C3 (u * dlt))⁻¹
            = (rhoC2C3 c₁)⁻¹ * (rhoC2C3 (u * dlt) * rhoC2C3 (wPos k) *
                (rhoC2C3 (u * dlt))⁻¹) * rhoC2C3 c₁ := by group
          _ = (rhoC2C3 c₁)⁻¹ * rhoC2C3 w * rhoC2C3 c₁ := by rw [hru]
          _ = _ := hw_conj_T
      exact no_wPos_match_same hn k ((rhoC2C3 c₁)⁻¹ * rhoC2C3 (u * dlt)) g_rel
        (by simpa [map_mul, map_inv] using rhoC2C3_mem_closure (c₁⁻¹ * (u * dlt))) hg_mem hcomb

private theorem theoremB2_opp_impossible {n : ℕ} (hn : 3 ≤ n) (w : Word 2)
    (hw : IsPrimitive w)
    (he0 : ∃ r : ℤ, expSum 0 w = r ∧ expSum 1 w = -r)
    (hrho : ∃ c₁ c₂ : Word 2,
      rhoC2C3 w = (rhoC2C3 c₁ * rhoC2C3 (TnWord n) * (rhoC2C3 c₁)⁻¹) *
        (rhoC2C3 c₂ * (rhoC2C3 (TnWord n))⁻¹ * (rhoC2C3 c₂)⁻¹)) : False := by
  obtain ⟨r, hx0, hx1⟩ := he0
  obtain ⟨c₁, c₂, hw_rho⟩ := hrho
  obtain ⟨b, d, hbez⟩ := isPrimitive_bezout hw
  rw [hx0, hx1] at hbez
  have hr_unit : r = 1 ∨ r = -1 := by
    have h1 : (d + b) * r = 1 ∨ (-d - b) * r = 1 := by
      rcases hbez with h | h
      · left; linarith
      · right; linarith
    rcases h1 with h | h <;> exact int_unit_local h
  have hxy_len : (cycRedC2C3 (evalWord (rhoC2C3 (gx * gy⁻¹)))).length = 2 := by
    have htf := evalSyl_wordB_rep_tf 1
    have h1 : rhoC2C3 (gx * gy⁻¹) = evalSyl (wordB [true, false]) := by
      have h2 : repL 1 [true, false] = [true, false] := rfl
      rw [h2, pow_one] at htf
      simp only [map_mul, map_inv, rhoC2C3_gx, rhoC2C3_gy]
      exact htf.symm
    rw [h1, evalWord_evalSyl (isRedC2C3_wordB _), cycRedC2C3_wordB (by simp)]
    rfl
  let g_rel := (rhoC2C3 c₁)⁻¹ * rhoC2C3 c₂
  have hg_mem : g_rel ∈ Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3)) := by
    simpa [g_rel, map_mul, map_inv] using rhoC2C3_mem_closure (c₁⁻¹ * c₂)
  have hspec := (two_T_c2c3_spectrum hn g_rel hg_mem).1
  dsimp only at hspec
  have hw_conj_T : (rhoC2C3 c₁)⁻¹ * rhoC2C3 w * rhoC2C3 c₁ =
      rhoC2C3 (TnWord n) * g_rel * (rhoC2C3 (TnWord n))⁻¹ * g_rel⁻¹ := by
    dsimp [g_rel]; rw [hw_rho]; group
  rw [← hw_conj_T] at hspec
  rcases hr_unit with rfl | rfl
  · have hc : IsConj (gx * gy⁻¹) w := by
      apply primitive_conj_of_expSum (gx * gy⁻¹) w isPrimitive_gx_mul_gyInv hw
      · rw [hx0]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
      · rw [hx1]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    have hru : rhoC2C3 u * rhoC2C3 (gx * gy⁻¹) * (rhoC2C3 u)⁻¹ = rhoC2C3 w := by
      have := congrArg rhoC2C3 hu
      rwa [map_mul, map_mul, map_inv] at this
    have hcomb : ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u) * rhoC2C3 (gx * gy⁻¹) *
        ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u)⁻¹ =
        (rhoC2C3 c₁)⁻¹ * rhoC2C3 w * rhoC2C3 c₁ := by
      calc ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u) * rhoC2C3 (gx * gy⁻¹) * ((rhoC2C3 c₁)⁻¹ * rhoC2C3 u)⁻¹
          = (rhoC2C3 c₁)⁻¹ * (rhoC2C3 u * rhoC2C3 (gx * gy⁻¹) * (rhoC2C3 u)⁻¹) * rhoC2C3 c₁ := by group
        _ = _ := by rw [hru]
    rw [← hcomb] at hspec
    have hrot := isRotEqv_cycRed_conj_closure
      (by simpa [map_mul, map_inv] using rhoC2C3_mem_closure (c₁⁻¹ * u))
      (rhoC2C3_mem_closure (gx * gy⁻¹))
    have hlen := isRotEqv_length hrot
    rw [hxy_len] at hlen
    rcases hspec with h0 | hge <;> omega
  · have hc : IsConj (gx * gy⁻¹) w⁻¹ := by
      apply primitive_conj_of_expSum (gx * gy⁻¹) w⁻¹ isPrimitive_gx_mul_gyInv (isPrimitive_inv hw)
      · rw [expSum_inv, hx0]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
      · rw [expSum_inv, hx1]; simp [expSum_mul, expSum_inv, expSum_of, gx, gy]
    have hspec_inv := (two_T_c2c3_spectrum hn g_rel⁻¹
      (Subgroup.inv_mem _ hg_mem)).1
    dsimp only at hspec_inv
    have hwinv_conj : (rhoC2C3 c₂)⁻¹ * rhoC2C3 w⁻¹ * rhoC2C3 c₂ =
        rhoC2C3 (TnWord n) * g_rel⁻¹ * (rhoC2C3 (TnWord n))⁻¹ * (g_rel⁻¹)⁻¹ := by
      dsimp [g_rel]; rw [map_inv, hw_rho]; group
    rw [← hwinv_conj] at hspec_inv
    obtain ⟨u, hu⟩ := isConj_iff.mp hc
    have hru : rhoC2C3 u * rhoC2C3 (gx * gy⁻¹) * (rhoC2C3 u)⁻¹ = rhoC2C3 w⁻¹ := by
      have := congrArg rhoC2C3 hu
      rwa [map_mul, map_mul, map_inv] at this
    have hcomb : ((rhoC2C3 c₂)⁻¹ * rhoC2C3 u) * rhoC2C3 (gx * gy⁻¹) *
        ((rhoC2C3 c₂)⁻¹ * rhoC2C3 u)⁻¹ =
        (rhoC2C3 c₂)⁻¹ * rhoC2C3 w⁻¹ * rhoC2C3 c₂ := by
      calc ((rhoC2C3 c₂)⁻¹ * rhoC2C3 u) * rhoC2C3 (gx * gy⁻¹) * ((rhoC2C3 c₂)⁻¹ * rhoC2C3 u)⁻¹
          = (rhoC2C3 c₂)⁻¹ * (rhoC2C3 u * rhoC2C3 (gx * gy⁻¹) * (rhoC2C3 u)⁻¹) * rhoC2C3 c₂ := by group
        _ = _ := by rw [hru]
    rw [← hcomb] at hspec_inv
    have hrot := isRotEqv_cycRed_conj_closure
      (by simpa [map_mul, map_inv] using rhoC2C3_mem_closure (c₂⁻¹ * u))
      (rhoC2C3_mem_closure (gx * gy⁻¹))
    have hlen := isRotEqv_length hrot
    rw [hxy_len] at hlen
    rcases hspec_inv with h0 | hge <;> omega

theorem theoremB2_all_n {n : ℕ} (hn : 3 ≤ n) (w : Word 2) (E : ColoredExpr)
    (hw : IsPrimitive w) (hE : evalColored n E = w) (h2 : tCount E = 2) :
    ∃ bSign : Bool,
      tSigns E = [bSign, bSign] ∧
      IsConj w (if bSign then (gx * gy)⁻¹ else gx * gy) := by
  rcases hfilt : E.filter (fun f => f.isT) with _ | ⟨f1, _ | ⟨f2, _ | ⟨f3, tail⟩⟩⟩
  · unfold tCount at h2; rw [hfilt] at h2; cases h2
  · unfold tCount at h2; rw [hfilt] at h2; cases h2
  · have hf1_T : f1.isT = true := by
      have hm : f1 ∈ E.filter (fun f => f.isT) := by rw [hfilt]; simp
      simpa using (List.mem_filter.mp hm).2
    have hf2_T : f2.isT = true := by
      have hm : f2 ∈ E.filter (fun f => f.isT) := by rw [hfilt]; simp
      simpa using (List.mem_filter.mp hm).2
    have hts : tSigns E = [f1.pos, f2.pos] := by
      unfold tSigns; rw [hfilt]; rfl
    have hexp := expSum_evalColored n E
    rw [hE, tSignedSum_eq_signsSum, hts] at hexp
    have hrho := rhoC2C3_evalColored_filter_T n E
    rw [hE, hfilt] at hrho
    simp only [evalColored, mul_one, evalFactor, baseRelator, hf1_T, hf2_T, if_true] at hrho
    cases hp1 : f1.pos <;> cases hp2 : f2.pos
    · rw [hp1, hp2] at hts hexp hrho
      refine ⟨false, hts, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      have hrho_inv : rhoC2C3 w⁻¹ =
          (rhoC2C3 f2.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f2.conj)⁻¹) *
            (rhoC2C3 f1.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f1.conj)⁻¹) := by
        rw [map_inv, hrho]; simp only [Bool.false_eq_true, if_false, map_mul, map_inv]; group
      have hc_inv := theoremB2_same_pos hn w⁻¹ (isPrimitive_inv hw)
        ⟨-rSignedSum E,
          by rw [expSum_inv, hexp.1]; simp [signsSum, signInt]; ring,
          by rw [expSum_inv, hexp.2]; simp [signsSum, signInt]; ring⟩
        ⟨f2.conj, f1.conj, hrho_inv⟩
      obtain ⟨g, hg⟩ := isConj_iff.mp hc_inv
      refine isConj_iff.mpr ⟨g, ?_⟩
      have h1 := congrArg Inv.inv hg
      simpa [mul_inv_rev, inv_inv, mul_assoc] using h1
    · exfalso
      rw [hp1, hp2] at hexp hrho
      let z : Word 2 := f1.conj * TnWord n * f1.conj⁻¹
      have hw'_rho : rhoC2C3 (z * w * z⁻¹) =
          (rhoC2C3 f2.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f2.conj)⁻¹) *
            (rhoC2C3 f1.conj * (rhoC2C3 (TnWord n))⁻¹ * (rhoC2C3 f1.conj)⁻¹) := by
        dsimp [z]
        rw [map_mul, map_mul, map_inv, hrho]
        simp only [Bool.false_eq_true, if_false, if_true, map_mul, map_inv]
        group
      exact theoremB2_opp_impossible hn (z * w * z⁻¹) (isPrimitive_conj hw)
        ⟨rSignedSum E,
          by simp [expSum_mul, expSum_inv, hexp.1, signsSum, signInt],
          by simp [expSum_mul, expSum_inv, hexp.2, signsSum, signInt]⟩
        ⟨f2.conj, f1.conj, hw'_rho⟩
    · exfalso
      rw [hp1, hp2] at hexp hrho
      have hrho' : rhoC2C3 w =
          (rhoC2C3 f1.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f1.conj)⁻¹) *
            (rhoC2C3 f2.conj * (rhoC2C3 (TnWord n))⁻¹ * (rhoC2C3 f2.conj)⁻¹) := by
        rw [hrho]; simp only [Bool.false_eq_true, if_false, if_true, map_mul, map_inv]
      exact theoremB2_opp_impossible hn w hw
        ⟨rSignedSum E,
          by rw [hexp.1]; simp [signsSum, signInt],
          by rw [hexp.2]; simp [signsSum, signInt]⟩
        ⟨f1.conj, f2.conj, hrho'⟩
    · rw [hp1, hp2] at hts hexp hrho
      refine ⟨true, hts, ?_⟩
      simp only [if_true]
      have hrho' : rhoC2C3 w =
          (rhoC2C3 f1.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f1.conj)⁻¹) *
            (rhoC2C3 f2.conj * rhoC2C3 (TnWord n) * (rhoC2C3 f2.conj)⁻¹) := by
        rw [hrho]; simp only [if_true, map_mul, map_inv]
      exact theoremB2_same_pos hn w hw
        ⟨rSignedSum E,
          by rw [hexp.1]; simp [signsSum, signInt]; ring,
          by rw [hexp.2]; simp [signsSum, signInt]; ring⟩
        ⟨f1.conj, f2.conj, hrho'⟩
  · unfold tCount at h2; rw [hfilt] at h2; simp at h2


end TheoremBAllN
