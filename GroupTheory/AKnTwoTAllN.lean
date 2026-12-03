import TheoremQUnconditional
import TheoremBAllN

/-! The first primitive row along a plain Andrews–Curtis path. -/

namespace AKnTwoTAllN

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (F P b R G π T SolvesQ IsPrimitive isPrimitive_inv isPrimitive_conj)
open TheoremQUnconditional (theoremQ_unconditional no_Tn_solution_unconditional)
open TheoremBAllN

-- ============================================================================
-- Section 1: Coordinate Isomorphism `xyToPb : Word 2 ≃* F` & `B₃` Projection
-- ============================================================================

def xyToPbHom : Word 2 →* F :=
  FreeGroup.lift ![P * b, b⁻¹]

def pbToXyHom : F →* Word 2 :=
  FreeGroup.lift ![gx * gy, gy⁻¹]

theorem pbToXy_comp_xyToPb : pbToXyHom.comp xyToPbHom = MonoidHom.id (Word 2) := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [xyToPbHom, pbToXyHom, P, b, gx, gy]

theorem xyToPb_comp_pbToXy : xyToPbHom.comp pbToXyHom = MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i <;> simp [xyToPbHom, pbToXyHom, P, b, gx, gy]

def xyToPb : Word 2 ≃* F where
  toFun := xyToPbHom
  invFun := pbToXyHom
  left_inv w := DFunLike.congr_fun pbToXy_comp_xyToPb w
  right_inv w := DFunLike.congr_fun xyToPb_comp_pbToXy w
  map_mul' := xyToPbHom.map_mul

@[simp] theorem xyToPb_gx : xyToPb gx = P * b := by
  simp [xyToPb, xyToPbHom, gx]

@[simp] theorem xyToPb_gy : xyToPb gy = b⁻¹ := by
  simp [xyToPb, xyToPbHom, gy]

theorem xyToPb_gx_mul_gy : xyToPb (gx * gy) = P := by
  simp [map_mul, xyToPb_gx, xyToPb_gy]

theorem xyToPb_relAK : xyToPb relAK = (P * P * b)⁻¹ * R * (P * P * b) := by
  unfold relAK R
  simp only [map_mul, map_inv, xyToPb_gx, xyToPb_gy]
  group

theorem xyToPb_TnWord (n : ℕ) : xyToPb (TnWord n) = T n := by
  unfold TnWord T
  simp [map_mul, map_pow, map_inv, xyToPb_gx, xyToPb_gy]

theorem π_R_eq_one : π R = 1 :=
  (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)

theorem π_xyToPb_relAK : π (xyToPb relAK) = 1 := by
  rw [xyToPb_relAK, map_mul, map_mul, map_inv, π_R_eq_one, mul_one, inv_mul_cancel]

theorem π_xyToPb_evalFactor_not_T (n : ℕ) (f : ColoredFactor) (hf : f.isT = false) :
    π (xyToPb (evalFactor n f)) = 1 := by
  rcases f with ⟨isT, pos, c⟩
  cases isT
  · cases pos <;> simp [evalFactor, baseRelator, π_xyToPb_relAK]
  · cases hf

theorem π_xyToPb_evalColored_filter_T (n : ℕ) (E : ColoredExpr) :
    π (xyToPb (evalColored n E)) = π (xyToPb (evalColored n (E.filter (fun f => f.isT)))) := by
  induction E with
  | nil => rfl
  | cons f fs ih =>
      rcases h : f.isT
      · simp [evalColored, List.filter, h, π_xyToPb_evalFactor_not_T n f h, ih]
      · simp [evalColored, List.filter, h, ih]

theorem π_xyToPb_isConj_Tn_of_tCount_one (n : ℕ) (E : ColoredExpr) (h1 : tCount E = 1) :
    IsConj (π (xyToPb (evalColored n E))) (π (T n)) ∨
      IsConj (π (xyToPb (evalColored n E))) (π (T n))⁻¹ := by
  rcases hfilt : E.filter (fun f => f.isT) with _ | ⟨f0, _ | ⟨f1, tail⟩⟩
  · unfold tCount at h1; rw [hfilt] at h1; cases h1
  · have hf0_T : f0.isT = true := by
      have hm : f0 ∈ E.filter (fun f => f.isT) := by rw [hfilt]; simp
      simpa using (List.mem_filter.mp hm).2
    have hπ := π_xyToPb_evalColored_filter_T n E
    rw [hfilt] at hπ
    simp only [evalColored, mul_one, evalFactor, baseRelator, hf0_T, if_true] at hπ
    cases hpos : f0.pos
    · right
      rw [hpos] at hπ
      simp only [Bool.false_eq_true, if_false, map_mul, map_inv, xyToPb_TnWord] at hπ
      exact isConj_iff.mpr ⟨(π (xyToPb f0.conj))⁻¹, by rw [hπ]; group⟩
    · left
      rw [hpos] at hπ
      simp only [if_true, map_mul, map_inv, xyToPb_TnWord] at hπ
      exact isConj_iff.mpr ⟨(π (xyToPb f0.conj))⁻¹, by rw [hπ]; group⟩
  · unfold tCount at h1; rw [hfilt] at h1; simp at h1

-- ============================================================================
-- Section 2: Colored-Factor Templates & `OneR_TwoS` Impossibility (`∀ n ≥ 3`)
-- ============================================================================

def zpowBool (w : Word 2) (pos : Bool) : Word 2 :=
  if pos then w else w⁻¹

@[simp] theorem zpowBool_true (w : Word 2) : zpowBool w true = w := rfl
@[simp] theorem zpowBool_false (w : Word 2) : zpowBool w false = w⁻¹ := rfl

@[simp] theorem zpowBool_inv (w : Word 2) (pos : Bool) :
    (zpowBool w pos)⁻¹ = zpowBool w (!pos) := by
  cases pos <;> simp [zpowBool]

def exprSigned (pos : Bool) (E : ColoredExpr) : ColoredExpr :=
  if pos then E else invColored E

theorem evalColored_exprSigned (n : ℕ) (pos : Bool) (E : ColoredExpr) :
    evalColored n (exprSigned pos E) = zpowBool (evalColored n E) pos := by
  cases pos <;> simp [exprSigned, zpowBool, evalColored_inv]

theorem tCount_exprSigned (pos : Bool) (E : ColoredExpr) :
    tCount (exprSigned pos E) = tCount E := by
  cases pos <;> simp [exprSigned, tCount_inv]

def signCombine (b₀ pos : Bool) : Bool :=
  if pos then b₀ else !b₀

theorem signCombine_inj (b₀ : Bool) {p₁ p₂ : Bool}
    (h : signCombine b₀ p₁ = signCombine b₀ p₂) : p₁ = p₂ := by
  cases b₀ <;> cases p₁ <;> cases p₂ <;> simp [signCombine] at h ⊢

theorem tSigns_exprSigned_singleton {E : ColoredExpr} {b₀ : Bool}
    (h : tSigns E = [b₀]) (pos : Bool) :
    tSigns (exprSigned pos E) = [signCombine b₀ pos] := by
  cases pos <;> simp [exprSigned, signCombine, tSigns_inv, h]

def rConj (bR : Bool) (a : Word 2) : Word 2 :=
  a * zpowBool relAK bR * a⁻¹

def sConj (S₀ : Word 2) (bS : Bool) (d : Word 2) : Word 2 :=
  d * zpowBool S₀ bS * d⁻¹

@[simp] theorem rConj_inv (bR : Bool) (a : Word 2) :
    (rConj bR a)⁻¹ = rConj (!bR) a := by
  unfold rConj; cases bR <;> simp [zpowBool] <;> group

@[simp] theorem sConj_inv (S₀ : Word 2) (bS : Bool) (d : Word 2) :
    (sConj S₀ bS d)⁻¹ = sConj S₀ (!bS) d := by
  unfold sConj; cases bS <;> simp [zpowBool] <;> group

theorem conj_rConj (g : Word 2) (bR : Bool) (a : Word 2) :
    g * rConj bR a * g⁻¹ = rConj bR (g * a) := by
  unfold rConj; group

theorem conj_sConj (g S₀ : Word 2) (bS : Bool) (d : Word 2) :
    g * sConj S₀ bS d * g⁻¹ = sConj S₀ bS (g * d) := by
  unfold sConj; group

/-- Universal commutator-push identity shifting an `rConj` factor left past an `sConj` factor. -/
theorem sConj_mul_rConj (S₀ : Word 2) (bS : Bool) (d : Word 2) (bR : Bool) (a : Word 2) :
    sConj S₀ bS d * rConj bR a = rConj bR (sConj S₀ bS d * a) * sConj S₀ bS d := by
  unfold rConj sConj; group

def OneR (w : Word 2) : Prop :=
  ∃ (bR : Bool) (a : Word 2), w = rConj bR a

def OneS (S₀ w : Word 2) : Prop :=
  ∃ (b₁ : Bool) (d₁ : Word 2), w = sConj S₀ b₁ d₁

def OneR_OneS (S₀ w : Word 2) : Prop :=
  ∃ (bR b₁ : Bool) (a d₁ : Word 2), w = rConj bR a * sConj S₀ b₁ d₁

def OneR_TwoS (S₀ w : Word 2) : Prop :=
  ∃ (bR b₁ b₂ : Bool) (a d₁ d₂ : Word 2),
    w = rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂

def Type13 (S₀ w : Word 2) : Prop :=
  ∃ (bR b₁ b₂ b₃ : Bool) (a d₁ d₂ d₃ : Word 2),
    w = rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃

def Type23 (S₀ w : Word 2) : Prop :=
  ∃ (bR₁ bR₂ b₁ b₂ b₃ : Bool) (a₁ a₂ d₁ d₂ d₃ : Word 2),
    w = rConj bR₁ a₁ * rConj bR₂ a₂ * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃

theorem OneR.inv {w : Word 2} (h : OneR w) : OneR w⁻¹ := by
  obtain ⟨bR, a, rfl⟩ := h
  exact ⟨!bR, a, rConj_inv bR a⟩

theorem OneR.conj (g : Word 2) {w : Word 2} (h : OneR w) : OneR (g * w * g⁻¹) := by
  obtain ⟨bR, a, rfl⟩ := h
  exact ⟨bR, g * a, conj_rConj g bR a⟩

theorem OneR.zpow {w : Word 2} (h : OneR w) (pos : Bool) : OneR (zpowBool w pos) := by
  cases pos
  · exact h.inv
  · exact h

theorem OneS.inv {S₀ w : Word 2} (h : OneS S₀ w) : OneS S₀ w⁻¹ := by
  obtain ⟨b₁, d₁, rfl⟩ := h
  exact ⟨!b₁, d₁, sConj_inv S₀ b₁ d₁⟩

theorem OneS.conj (g : Word 2) {S₀ w : Word 2} (h : OneS S₀ w) : OneS S₀ (g * w * g⁻¹) := by
  obtain ⟨b₁, d₁, rfl⟩ := h
  exact ⟨b₁, g * d₁, conj_sConj g S₀ b₁ d₁⟩

theorem OneS.zpow {S₀ w : Word 2} (h : OneS S₀ w) (pos : Bool) : OneS S₀ (zpowBool w pos) := by
  cases pos
  · exact h.inv
  · exact h

theorem OneR_OneS.inv {S₀ w : Word 2} (h : OneR_OneS S₀ w) : OneR_OneS S₀ w⁻¹ := by
  obtain ⟨bR, b₁, a, d₁, rfl⟩ := h
  refine ⟨!bR, !b₁, sConj S₀ (!b₁) d₁ * a, d₁, ?_⟩
  rw [mul_inv_rev, sConj_inv, rConj_inv, sConj_mul_rConj]

theorem OneR_OneS.conj (g : Word 2) {S₀ w : Word 2} (h : OneR_OneS S₀ w) :
    OneR_OneS S₀ (g * w * g⁻¹) := by
  obtain ⟨bR, b₁, a, d₁, rfl⟩ := h
  refine ⟨bR, b₁, g * a, g * d₁, ?_⟩
  rw [← conj_rConj, ← conj_sConj]; group

theorem OneR_OneS.zpow {S₀ w : Word 2} (h : OneR_OneS S₀ w) (pos : Bool) :
    OneR_OneS S₀ (zpowBool w pos) := by
  cases pos
  · exact h.inv
  · exact h

theorem OneR_TwoS.inv {S₀ w : Word 2} (h : OneR_TwoS S₀ w) : OneR_TwoS S₀ w⁻¹ := by
  obtain ⟨bR, b₁, b₂, a, d₁, d₂, rfl⟩ := h
  let u₂ := sConj S₀ (!b₂) d₂
  let u₁ := sConj S₀ (!b₁) d₁
  refine ⟨!bR, !b₂, !b₁, u₂ * (u₁ * a), d₂, d₁, ?_⟩
  have h1 : (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂)⁻¹ =
      u₂ * (u₁ * rConj (!bR) a) := by
    simp only [mul_inv_rev, sConj_inv, rConj_inv, u₂, u₁, mul_assoc]
  rw [h1, sConj_mul_rConj S₀ (!b₁) d₁ (!bR) a, ← mul_assoc,
    sConj_mul_rConj S₀ (!b₂) d₂ (!bR) (u₁ * a)]

theorem OneR_TwoS.conj (g : Word 2) {S₀ w : Word 2} (h : OneR_TwoS S₀ w) :
    OneR_TwoS S₀ (g * w * g⁻¹) := by
  obtain ⟨bR, b₁, b₂, a, d₁, d₂, rfl⟩ := h
  refine ⟨bR, b₁, b₂, g * a, g * d₁, g * d₂, ?_⟩
  rw [← conj_rConj, ← conj_sConj, ← conj_sConj]; group

theorem OneR_TwoS.zpow {S₀ w : Word 2} (h : OneR_TwoS S₀ w) (pos : Bool) :
    OneR_TwoS S₀ (zpowBool w pos) := by
  cases pos
  · exact h.inv
  · exact h

theorem Type13.inv {S₀ w : Word 2} (h : Type13 S₀ w) : Type13 S₀ w⁻¹ := by
  obtain ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ := h
  let u₃ := sConj S₀ (!b₃) d₃
  let u₂ := sConj S₀ (!b₂) d₂
  let u₁ := sConj S₀ (!b₁) d₁
  refine ⟨!bR, !b₃, !b₂, !b₁, u₃ * (u₂ * (u₁ * a)), d₃, d₂, d₁, ?_⟩
  have h1 : (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃)⁻¹ =
      u₃ * (u₂ * (u₁ * rConj (!bR) a)) := by
    simp only [mul_inv_rev, sConj_inv, rConj_inv, u₃, u₂, u₁, mul_assoc]
  rw [h1, sConj_mul_rConj S₀ (!b₁) d₁ (!bR) a,
    ← mul_assoc u₂, sConj_mul_rConj S₀ (!b₂) d₂ (!bR) (u₁ * a),
    ← mul_assoc u₃, ← mul_assoc u₃, sConj_mul_rConj S₀ (!b₃) d₃ (!bR) (u₂ * (u₁ * a))]

theorem Type13.conj (g : Word 2) {S₀ w : Word 2} (h : Type13 S₀ w) :
    Type13 S₀ (g * w * g⁻¹) := by
  obtain ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ := h
  refine ⟨bR, b₁, b₂, b₃, g * a, g * d₁, g * d₂, g * d₃, ?_⟩
  rw [← conj_rConj, ← conj_sConj, ← conj_sConj, ← conj_sConj]; group

theorem Type23.inv {S₀ w : Word 2} (h : Type23 S₀ w) : Type23 S₀ w⁻¹ := by
  obtain ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩ := h
  let u₃ := sConj S₀ (!b₃) d₃
  let u₂ := sConj S₀ (!b₂) d₂
  let u₁ := sConj S₀ (!b₁) d₁
  have push3 : ∀ (bR : Bool) (a : Word 2),
      u₃ * (u₂ * (u₁ * rConj bR a)) =
        rConj bR (u₃ * (u₂ * (u₁ * a))) * u₃ * u₂ * u₁ := by
    intro bR a
    rw [sConj_mul_rConj S₀ (!b₁) d₁ bR a,
      ← mul_assoc u₂, sConj_mul_rConj S₀ (!b₂) d₂ bR (u₁ * a),
      ← mul_assoc u₃, ← mul_assoc u₃, sConj_mul_rConj S₀ (!b₃) d₃ bR (u₂ * (u₁ * a))]
  refine ⟨!bR₂, !bR₁, !b₃, !b₂, !b₁,
    u₃ * (u₂ * (u₁ * a₂)), u₃ * (u₂ * (u₁ * a₁)), d₃, d₂, d₁, ?_⟩
  have h1 :
      (rConj bR₁ a₁ * rConj bR₂ a₂ * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃)⁻¹ =
        (u₃ * (u₂ * (u₁ * rConj (!bR₂) a₂))) * rConj (!bR₁) a₁ := by
    simp only [mul_inv_rev, sConj_inv, rConj_inv, u₃, u₂, u₁, mul_assoc]
  rw [h1, push3 (!bR₂) a₂]
  have h2 :
      rConj (!bR₂) (u₃ * (u₂ * (u₁ * a₂))) * u₃ * u₂ * u₁ * rConj (!bR₁) a₁ =
        rConj (!bR₂) (u₃ * (u₂ * (u₁ * a₂))) * (u₃ * (u₂ * (u₁ * rConj (!bR₁) a₁))) := by
    simp only [mul_assoc]
  rw [h2, push3 (!bR₁) a₁]
  dsimp only [u₁, u₂, u₃]
  simp only [mul_assoc]

theorem Type23.conj (g : Word 2) {S₀ w : Word 2} (h : Type23 S₀ w) :
    Type23 S₀ (g * w * g⁻¹) := by
  obtain ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩ := h
  refine ⟨bR₁, bR₂, b₁, b₂, b₃, g * a₁, g * a₂, g * d₁, g * d₂, g * d₃, ?_⟩
  rw [← conj_rConj, ← conj_rConj, ← conj_sConj, ← conj_sConj, ← conj_sConj]; group

theorem mul_oneR_oneS {S₀ u v : Word 2} (hu : OneR u) (hv : OneS S₀ v) :
    OneR_OneS S₀ (u * v) ∧ OneR_OneS S₀ (v * u) := by
  obtain ⟨bR, a, rfl⟩ := hu
  obtain ⟨b₁, d₁, rfl⟩ := hv
  refine ⟨⟨bR, b₁, a, d₁, rfl⟩, ⟨bR, b₁, sConj S₀ b₁ d₁ * a, d₁, sConj_mul_rConj S₀ b₁ d₁ bR a⟩⟩

theorem mul_oneR_oneS_with_oneS {S₀ u v : Word 2} (hu : OneR_OneS S₀ u) (hv : OneS S₀ v) :
    OneR_TwoS S₀ (u * v) ∧ OneR_TwoS S₀ (v * u) := by
  obtain ⟨bR, b₁, a, d₁, rfl⟩ := hu
  obtain ⟨b₂, d₂, rfl⟩ := hv
  refine ⟨⟨bR, b₁, b₂, a, d₁, d₂, rfl⟩,
    ⟨bR, b₂, b₁, sConj S₀ b₂ d₂ * a, d₂, d₁, ?_⟩⟩
  rw [← mul_assoc (sConj S₀ b₂ d₂), sConj_mul_rConj S₀ b₂ d₂ bR a, mul_assoc]

theorem mul_oneR_twoS_with_oneS {S₀ u v : Word 2} (hu : OneR_TwoS S₀ u) (hv : OneS S₀ v) :
    Type13 S₀ (u * v) ∧ Type13 S₀ (v * u) := by
  obtain ⟨bR, b₁, b₂, a, d₁, d₂, rfl⟩ := hu
  obtain ⟨b₃, d₃, rfl⟩ := hv
  refine ⟨⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩,
    ⟨bR, b₃, b₁, b₂, sConj S₀ b₃ d₃ * a, d₃, d₁, d₂, ?_⟩⟩
  have h1 : sConj S₀ b₃ d₃ * (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂) =
      (sConj S₀ b₃ d₃ * rConj bR a) * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ := by
    simp only [mul_assoc]
  rw [h1, sConj_mul_rConj S₀ b₃ d₃ bR a]

theorem mul_oneR_twoS_with_oneR_oneS {S₀ u v : Word 2}
    (hu : OneR_TwoS S₀ u) (hv : OneR_OneS S₀ v) :
    Type23 S₀ (u * v) ∧ Type23 S₀ (v * u) := by
  obtain ⟨bR₁, b₁, b₂, a₁, d₁, d₂, rfl⟩ := hu
  obtain ⟨bR₂, b₃, a₂, d₃, rfl⟩ := hv
  constructor
  · let u₁ := sConj S₀ b₁ d₁
    let u₂ := sConj S₀ b₂ d₂
    refine ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, u₁ * (u₂ * a₂), d₁, d₂, d₃, ?_⟩
    have hpush : u₁ * (u₂ * rConj bR₂ a₂) = rConj bR₂ (u₁ * (u₂ * a₂)) * u₁ * u₂ := by
      rw [sConj_mul_rConj S₀ b₂ d₂ bR₂ a₂, ← mul_assoc u₁,
        sConj_mul_rConj S₀ b₁ d₁ bR₂ (u₂ * a₂)]
    calc rConj bR₁ a₁ * u₁ * u₂ * (rConj bR₂ a₂ * sConj S₀ b₃ d₃)
        = rConj bR₁ a₁ * (u₁ * (u₂ * rConj bR₂ a₂)) * sConj S₀ b₃ d₃ := by
            simp only [mul_assoc]
      _ = rConj bR₁ a₁ * (rConj bR₂ (u₁ * (u₂ * a₂)) * u₁ * u₂) * sConj S₀ b₃ d₃ := by
            rw [hpush]
      _ = rConj bR₁ a₁ * rConj bR₂ (u₁ * (u₂ * a₂)) * u₁ * u₂ * sConj S₀ b₃ d₃ := by
            simp only [mul_assoc]
  · refine ⟨bR₂, bR₁, b₃, b₁, b₂, a₂, sConj S₀ b₃ d₃ * a₁, d₃, d₁, d₂, ?_⟩
    calc (rConj bR₂ a₂ * sConj S₀ b₃ d₃) * (rConj bR₁ a₁ * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂)
        = rConj bR₂ a₂ * (sConj S₀ b₃ d₃ * rConj bR₁ a₁) * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ := by
            simp only [mul_assoc]
      _ = rConj bR₂ a₂ * rConj bR₁ (sConj S₀ b₃ d₃ * a₁) * sConj S₀ b₃ d₃ *
            sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ := by
            rw [sConj_mul_rConj S₀ b₃ d₃ bR₁ a₁]
            simp only [mul_assoc]

/-- Colored-expression builder for `sConj S₀ b d`. -/
def mkSColored (E_S0 : ColoredExpr) (bS : Bool) (d : Word 2) : ColoredExpr :=
  conjColored d (exprSigned bS E_S0)

theorem evalColored_mkSColored (n : ℕ) (E_S0 : ColoredExpr) (S₀ : Word 2)
    (hS0 : evalColored n E_S0 = S₀) (bS : Bool) (d : Word 2) :
    evalColored n (mkSColored E_S0 bS d) = sConj S₀ bS d := by
  unfold mkSColored sConj
  rw [evalColored_conj, evalColored_exprSigned, hS0]

theorem tCount_mkSColored (E_S0 : ColoredExpr) (bS : Bool) (d : Word 2) :
    tCount (mkSColored E_S0 bS d) = tCount E_S0 := by
  unfold mkSColored
  rw [tCount_conj, tCount_exprSigned]

theorem oneR_exists_colored (n : ℕ) {w : Word 2} (hw : OneR w) :
    ∃ E : ColoredExpr, evalColored n E = w ∧ tCount E = 0 := by
  obtain ⟨bR, a, rfl⟩ := hw
  refine ⟨[⟨false, bR, a⟩], ?_, rfl⟩
  cases bR <;> simp [evalColored, evalFactor, baseRelator, rConj, zpowBool]

theorem oneR_not_primitive (n : ℕ) {w : Word 2} (hw : OneR w) : ¬ IsPrimitive w := by
  intro hp
  obtain ⟨E, hE, h0⟩ := oneR_exists_colored n hw
  exact theoremB0 n w E hp hE h0

theorem oneS_exists_colored (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : OneS S₀ w) :
    ∃ E : ColoredExpr, evalColored n E = w ∧ tCount E = 1 := by
  obtain ⟨b₁, d₁, rfl⟩ := hw
  exact ⟨mkSColored E_S0 b₁ d₁, evalColored_mkSColored n E_S0 S₀ hS0 b₁ d₁,
    by rw [tCount_mkSColored, h1]⟩

theorem oneS_not_primitive {n : ℕ} (hn : 2 ≤ n) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : OneS S₀ w) : ¬ IsPrimitive w := by
  intro hp
  obtain ⟨E, hE, ht⟩ := oneS_exists_colored n hS0 h1 hw
  exact theoremB1 hn w E hp hE ht

theorem oneR_oneS_exists_colored (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : OneR_OneS S₀ w) :
    ∃ E : ColoredExpr, evalColored n E = w ∧ tCount E = 1 := by
  obtain ⟨bR, b₁, a, d₁, rfl⟩ := hw
  refine ⟨[⟨false, bR, a⟩] ++ mkSColored E_S0 b₁ d₁, ?_, ?_⟩
  · rw [evalColored_append, evalColored_mkSColored n E_S0 S₀ hS0]
    cases bR <;> simp [evalColored, evalFactor, baseRelator, rConj, zpowBool]
  · rw [tCount_append, tCount_mkSColored, h1]; rfl

theorem oneR_oneS_not_primitive {n : ℕ} (hn : 2 ≤ n) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : OneR_OneS S₀ w) : ¬ IsPrimitive w := by
  intro hp
  obtain ⟨E, hE, ht⟩ := oneR_oneS_exists_colored n hS0 h1 hw
  exact theoremB1 hn w E hp hE ht

/-- **Core Bridge (`Theorem B2` + `Theorem Q`):**
For every `n ≥ 3` and every word `S₀` with a `tCount = 1` colored expression `E_S0`,
no word of shape `OneR_TwoS S₀ w` can be primitive in `Word 2`. -/
theorem oneR_twoS_not_primitive_all_n {n : ℕ} (hn : 3 ≤ n)
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw_form : OneR_TwoS S₀ w) :
    ¬ IsPrimitive w := by
  intro hw_prim
  obtain ⟨bR, b₁, b₂, a, d₁, d₂, rfl⟩ := hw_form
  have hts_len : (tSigns E_S0).length = 1 := by rw [tSigns_length, h1]
  rcases hts_S0 : tSigns E_S0 with _ | ⟨b₀, _ | ⟨b_extra, _⟩⟩
  · rw [hts_S0] at hts_len; cases hts_len
  · let E_w : ColoredExpr :=
      [⟨false, bR, a⟩] ++ mkSColored E_S0 b₁ d₁ ++ mkSColored E_S0 b₂ d₂
    have hEw_def : E_w = [⟨false, bR, a⟩] ++ mkSColored E_S0 b₁ d₁ ++ mkSColored E_S0 b₂ d₂ := rfl
    have hEw_eval : evalColored n E_w = rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ := by
      rw [hEw_def, evalColored_append, evalColored_append,
        evalColored_mkSColored n E_S0 S₀ hS0, evalColored_mkSColored n E_S0 S₀ hS0]
      cases bR <;> simp [evalColored, evalFactor, baseRelator, rConj, zpowBool]
    have hEw_t2 : tCount E_w = 2 := by
      rw [hEw_def, tCount_append, tCount_append, tCount_mkSColored, tCount_mkSColored, h1]
      rfl
    have hEw_signs : tSigns E_w = [signCombine b₀ b₁, signCombine b₀ b₂] := by
      rw [hEw_def, tSigns_append, tSigns_append]
      dsimp only [mkSColored]
      rw [tSigns_conj, tSigns_conj,
        tSigns_exprSigned_singleton hts_S0 b₁, tSigns_exprSigned_singleton hts_S0 b₂]
      rfl
    obtain ⟨bSign, hsigns_eq, hconj_xy⟩ :=
      theoremB2_all_n hn _ E_w hw_prim hEw_eval hEw_t2
    rw [hEw_signs] at hsigns_eq
    have hb1_eq : signCombine b₀ b₁ = bSign := by injection hsigns_eq
    have hb2_eq : signCombine b₀ b₂ = bSign := by
      injection hsigns_eq with _ htail
      injection htail
    have hb12 : b₁ = b₂ := signCombine_inj b₀ (hb1_eq.trans hb2_eq.symm)
    subst hb12
    obtain ⟨g₀, hg₀⟩ := isConj_iff.mp hconj_xy
    let C₀ : Word 2 := g₀⁻¹
    let bP : Bool := !bSign
    have hw_eq_P :
        rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₁ d₂ =
          C₀ * zpowBool (gx * gy) bP * C₀⁻¹ := by
      dsimp [C₀, bP]
      have htarget : (if bSign then (gx * gy)⁻¹ else gx * gy) = zpowBool (gx * gy) (!bSign) := by
        cases bSign <;> rfl
      rw [← htarget, ← hg₀]
      group
    let S₁ : Word 2 := zpowBool S₀ b₁
    let U_P : Word 2 := rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₁ d₂
    have hUP_inv : U_P⁻¹ = C₀ * zpowBool (gx * gy) (!bP) * C₀⁻¹ := by
      dsimp [U_P]; rw [hw_eq_P]; cases bP <;> simp [zpowBool] <;> group
    have hrearr :
        zpowBool relAK (!bR) =
          ((a⁻¹ * C₀) * zpowBool (gx * gy) (!bP) * (a⁻¹ * C₀)⁻¹) *
            ((a⁻¹ * U_P * d₁) * S₁ * (a⁻¹ * U_P * d₁)⁻¹) *
            ((a⁻¹ * U_P * d₂) * S₁ * (a⁻¹ * U_P * d₂)⁻¹) := by
      have hmid :
          ((a⁻¹ * C₀) * zpowBool (gx * gy) (!bP) * (a⁻¹ * C₀)⁻¹) *
              ((a⁻¹ * U_P * d₁) * S₁ * (a⁻¹ * U_P * d₁)⁻¹) *
              ((a⁻¹ * U_P * d₂) * S₁ * (a⁻¹ * U_P * d₂)⁻¹) =
            a⁻¹ * (U_P⁻¹ * (U_P * sConj S₀ b₁ d₁ * U_P⁻¹) *
              (U_P * sConj S₀ b₁ d₂ * U_P⁻¹)) * a := by
        have h1 : (a⁻¹ * C₀) * zpowBool (gx * gy) (!bP) * (a⁻¹ * C₀)⁻¹ =
            a⁻¹ * (C₀ * zpowBool (gx * gy) (!bP) * C₀⁻¹) * a := by group
        rw [h1, ← hUP_inv]
        dsimp [sConj, S₁]
        group
      rw [hmid]
      dsimp [U_P, rConj]
      rw [← zpowBool_inv relAK bR]
      group
    have hmap := congrArg xyToPb hrearr
    simp only [map_mul, map_inv] at hmap
    let ε : ℤ := if !bR then 1 else -1
    let δ : ℤ := if !bP then 1 else -1
    have hR_pow : xyToPb (zpowBool relAK (!bR)) = (P * P * b)⁻¹ * R ^ ε * (P * P * b) := by
      dsimp [ε]
      cases bR
      · simp [zpowBool, xyToPb_relAK]
      · simp [zpowBool, xyToPb_relAK]; group
    have hP_pow : xyToPb (zpowBool (gx * gy) (!bP)) = P ^ δ := by
      dsimp [δ]
      cases bP <;> simp [zpowBool, xyToPb_gx_mul_gy]
    rw [hR_pow, hP_pow] at hmap
    let P2b : F := P * P * b
    have hSolves : SolvesQ (xyToPb S₁) := by
      refine ⟨ε, δ, P2b * xyToPb (a⁻¹ * U_P * d₁), P2b * xyToPb (a⁻¹ * U_P * d₂),
        P2b * xyToPb (a⁻¹ * C₀), ?_, ?_, ?_⟩
      · dsimp [ε]; cases bR <;> simp
      · dsimp [δ]; cases bP <;> simp
      · have hconj :
            P2b * ((P * P * b)⁻¹ * R ^ ε * (P * P * b)) * P2b⁻¹ =
              P2b * (((xyToPb a)⁻¹ * xyToPb C₀ * P ^ δ * ((xyToPb a)⁻¹ * xyToPb C₀)⁻¹) *
                ((xyToPb a)⁻¹ * xyToPb U_P * xyToPb d₁ * xyToPb S₁ *
                  ((xyToPb a)⁻¹ * xyToPb U_P * xyToPb d₁)⁻¹) *
                ((xyToPb a)⁻¹ * xyToPb U_P * xyToPb d₂ * xyToPb S₁ *
                  ((xyToPb a)⁻¹ * xyToPb U_P * xyToPb d₂)⁻¹)) * P2b⁻¹ :=
          congrArg (fun x : F => P2b * x * P2b⁻¹) hmap
        have hlhs : P2b * ((P * P * b)⁻¹ * R ^ ε * (P * P * b)) * P2b⁻¹ = R ^ ε := by
          dsimp [P2b]; group
        rw [hlhs] at hconj
        rw [hconj]
        simp only [map_mul, map_inv]
        group
    have hConj_S0 := π_xyToPb_isConj_Tn_of_tCount_one n E_S0 h1
    rw [hS0] at hConj_S0
    have hConj_S1 :
        IsConj (π (xyToPb S₁)) (π (T n)) ∨ IsConj (π (xyToPb S₁)) (π (T n))⁻¹ := by
      dsimp [S₁]
      cases b₁
      · simp only [zpowBool_false, map_inv]
        rcases hConj_S0 with hc | hc
        · right
          obtain ⟨g, hg⟩ := isConj_iff.mp hc
          exact isConj_iff.mpr ⟨g, by have := congrArg Inv.inv hg; simpa [mul_inv_rev, mul_assoc] using this⟩
        · left
          obtain ⟨g, hg⟩ := isConj_iff.mp hc
          exact isConj_iff.mpr ⟨g, by have := congrArg Inv.inv hg; simpa [mul_inv_rev, mul_assoc] using this⟩
      · simpa [zpowBool_true] using hConj_S0
    exact no_Tn_solution_unconditional n (by omega) (xyToPb S₁) hSolves hConj_S1
  · rw [hts_S0] at hts_len; simp at hts_len

theorem type13_exists_colored (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : Type13 S₀ w) :
    ∃ E : ColoredExpr, evalColored n E = w ∧ tCount E = 3 ∧ rCount E = rCount E_S0 * 3 + 1 := by
  obtain ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ := hw
  let E : ColoredExpr :=
    [⟨false, bR, a⟩] ++ mkSColored E_S0 b₁ d₁ ++ mkSColored E_S0 b₂ d₂ ++ mkSColored E_S0 b₃ d₃
  have hE_def : E =
      [⟨false, bR, a⟩] ++ mkSColored E_S0 b₁ d₁ ++ mkSColored E_S0 b₂ d₂ ++ mkSColored E_S0 b₃ d₃ := rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hE_def, evalColored_append, evalColored_append, evalColored_append,
      evalColored_mkSColored n E_S0 S₀ hS0,
      evalColored_mkSColored n E_S0 S₀ hS0,
      evalColored_mkSColored n E_S0 S₀ hS0]
    cases bR <;> simp [evalColored, evalFactor, baseRelator, rConj, zpowBool]
  · rw [hE_def, tCount_append, tCount_append, tCount_append,
      tCount_mkSColored, tCount_mkSColored, tCount_mkSColored, h1]
    rfl
  · rw [hE_def, rCount_append, rCount_append, rCount_append]
    have hr_mk : ∀ (b : Bool) (d : Word 2),
        rCount (mkSColored E_S0 b d) = rCount E_S0 := by
      intro b d; dsimp [mkSColored, exprSigned]; cases b <;> simp [rCount_conj, rCount_inv]
    rw [hr_mk, hr_mk, hr_mk]
    have hr0 : rCount [⟨false, bR, a⟩] = 1 := rfl
    rw [hr0]; omega

theorem type23_exists_colored (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : Type23 S₀ w) :
    ∃ E : ColoredExpr, evalColored n E = w ∧ tCount E = 3 ∧ rCount E = rCount E_S0 * 3 + 2 := by
  obtain ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩ := hw
  let E : ColoredExpr :=
    [⟨false, bR₁, a₁⟩, ⟨false, bR₂, a₂⟩] ++
      mkSColored E_S0 b₁ d₁ ++ mkSColored E_S0 b₂ d₂ ++ mkSColored E_S0 b₃ d₃
  have hE_def : E =
      [⟨false, bR₁, a₁⟩, ⟨false, bR₂, a₂⟩] ++
        mkSColored E_S0 b₁ d₁ ++ mkSColored E_S0 b₂ d₂ ++ mkSColored E_S0 b₃ d₃ := rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hE_def, evalColored_append, evalColored_append, evalColored_append,
      evalColored_mkSColored n E_S0 S₀ hS0,
      evalColored_mkSColored n E_S0 S₀ hS0,
      evalColored_mkSColored n E_S0 S₀ hS0]
    cases bR₁ <;> cases bR₂ <;>
      simp [evalColored, evalFactor, baseRelator, rConj, zpowBool, mul_assoc]
  · rw [hE_def, tCount_append, tCount_append, tCount_append,
      tCount_mkSColored, tCount_mkSColored, tCount_mkSColored, h1]
    rfl
  · rw [hE_def, rCount_append, rCount_append, rCount_append]
    have hr_mk : ∀ (b : Bool) (d : Word 2),
        rCount (mkSColored E_S0 b d) = rCount E_S0 := by
      intro b d; dsimp [mkSColored, exprSigned]; cases b <;> simp [rCount_conj, rCount_inv]
    rw [hr_mk, hr_mk, hr_mk]
    have hr0 : rCount [⟨false, bR₁, a₁⟩, ⟨false, bR₂, a₂⟩] = 2 := rfl
    rw [hr0]; omega

-- ============================================================================
-- Section 3: Five-Phase Route Machine (`ColoredStep` & Official `AC.Step`)
-- ============================================================================

def otherSlot (i : Fin 2) : Fin 2 :=
  if i = 0 then 1 else 0

@[simp] theorem otherSlot_zero : otherSlot 0 = 1 := rfl
@[simp] theorem otherSlot_one : otherSlot 1 = 0 := rfl

@[simp] theorem otherSlot_invol (i : Fin 2) : otherSlot (otherSlot i) = i := by
  fin_cases i <;> rfl

theorem otherSlot_ne (i : Fin 2) : otherSlot i ≠ i := by
  fin_cases i <;> decide

theorem eq_otherSlot_of_ne {i j : Fin 2} (h : i ≠ j) : j = otherSlot i := by
  fin_cases i <;> fin_cases j <;> simp_all [otherSlot]

/-- General rank-2 `(M1)/(M2)/(M3)` move set covering inversions, arbitrary free-group
conjugations, right/left multiplications by `±1`, and row swaps. -/
inductive ColoredStep
  | inv (i : Fin 2)
  | conj (i : Fin 2) (w : Word 2)
  | mulRight (dst : Fin 2) (pos : Bool)
  | mulLeft (dst : Fin 2) (pos : Bool)
  | swap

def ColoredStep.isMul : ColoredStep → Bool
  | .mulRight _ _ => true
  | .mulLeft _ _ => true
  | _ => false

def applyWordStep (s : ColoredStep) (r : Relators 2) : Relators 2 :=
  match s with
  | .inv i => Function.update r i (r i)⁻¹
  | .conj i w => Function.update r i (w * r i * w⁻¹)
  | .mulRight dst pos => Function.update r dst (r dst * zpowBool (r (otherSlot dst)) pos)
  | .mulLeft dst pos => Function.update r dst (zpowBool (r (otherSlot dst)) pos * r dst)
  | .swap => fun i => r (otherSlot i)

def applyExprStep (s : ColoredStep) (E : Fin 2 → ColoredExpr) : Fin 2 → ColoredExpr :=
  match s with
  | .inv i => Function.update E i (invColored (E i))
  | .conj i w => Function.update E i (conjColored w (E i))
  | .mulRight dst pos => Function.update E dst (E dst ++ exprSigned pos (E (otherSlot dst)))
  | .mulLeft dst pos => Function.update E dst (exprSigned pos (E (otherSlot dst)) ++ E dst)
  | .swap => fun i => E (otherSlot i)

theorem evalColored_applyExprStep (n : ℕ) (s : ColoredStep)
    (r : Relators 2) (E : Fin 2 → ColoredExpr)
    (heval : ∀ i, evalColored n (E i) = r i) :
    ∀ i, evalColored n (applyExprStep s E i) = applyWordStep s r i := by
  intro i
  cases s with
  | inv j =>
      fin_cases i <;> fin_cases j <;> simp [applyExprStep, applyWordStep, evalColored_inv, heval]
  | conj j w =>
      fin_cases i <;> fin_cases j <;> simp [applyExprStep, applyWordStep, evalColored_conj, heval]
  | mulRight dst pos =>
      fin_cases i <;> fin_cases dst <;>
        simp [applyExprStep, applyWordStep, evalColored_append, evalColored_exprSigned, heval]
  | mulLeft dst pos =>
      fin_cases i <;> fin_cases dst <;>
        simp [applyExprStep, applyWordStep, evalColored_append, evalColored_exprSigned, heval]
  | swap =>
      simp [applyExprStep, applyWordStep, heval]

def HasPrimitiveRow (r : Relators 2) : Prop :=
  ∃ i : Fin 2, IsPrimitive (r i)

def countMuls : List ColoredStep → ℕ
  | [] => 0
  | s :: rest => (if s.isMul then 1 else 0) + countMuls rest

/-- Five-phase structural invariant for any `AK(n)` route (`n ≥ 3`) prior to reaching a primitive row. -/
inductive PrePrimInv (n : ℕ) (muls : ℕ) (r : Relators 2) (E : Fin 2 → ColoredExpr) : Prop
  | phase0 (i : Fin 2)
      (hR : OneR (r i))
      (ht0 : tCount (E i) = 0)
      (ht1 : tCount (E (otherSlot i)) = 1) :
      PrePrimInv n muls r E
  | phase1 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : 1 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (hS : OneS S₀ (r i))
      (ht_i : tCount (E i) = 1)
      (hRS : OneR_OneS S₀ (r (otherSlot i)))
      (ht_o : tCount (E (otherSlot i)) = 1) :
      PrePrimInv n muls r E
  | phase2 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : 2 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (hR2S : OneR_TwoS S₀ (r i))
      (ht_i : tCount (E i) = 2)
      (hOther : OneS S₀ (r (otherSlot i)) ∨ OneR_OneS S₀ (r (otherSlot i)))
      (ht_o : tCount (E (otherSlot i)) = 1) :
      PrePrimInv n muls r E
  | phase3 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : 3 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (h3 : Type13 S₀ (r i) ∨ Type23 S₀ (r i))
      (ht_i : tCount (E i) = 3)
      (hOther_not_prim : ¬ IsPrimitive (r (otherSlot i)))
      (ht_o : 1 ≤ tCount (E (otherSlot i))) :
      PrePrimInv n muls r E
  | phase4 (i : Fin 2)
      (hm : 4 ≤ muls)
      (ht_i : 4 ≤ tCount (E i))
      (ht_o : 1 ≤ tCount (E (otherSlot i)))
      (hOther_guard : tCount (E (otherSlot i)) < 4 → ¬ IsPrimitive (r (otherSlot i))) :
      PrePrimInv n muls r E

private theorem update_self_fin2 {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v i = v :=
  Function.update_self i v f

private theorem update_other_fin2 {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v (otherSlot i) = f (otherSlot i) :=
  Function.update_of_ne (otherSlot_ne i) v f

private theorem update_other_hit_fin2 {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f (otherSlot i) v i = f i :=
  Function.update_of_ne (otherSlot_ne i).symm v f

theorem prePrimInv_prim_consequences {n muls : ℕ} (hn : 3 ≤ n)
    {r : Relators 2} {E : Fin 2 → ColoredExpr}
    (heval : ∀ k, evalColored n (E k) = r k)
    (hinv : PrePrimInv n muls r E)
    {j : Fin 2} (hj : IsPrimitive (r j)) :
    3 ≤ tCount (E j) ∧ 3 ≤ muls ∧
      (tCount (E j) = 3 →
        ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
          evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧
          (IsConj (π (xyToPb S₀)) (π (T n)) ∨ IsConj (π (xyToPb S₀)) (π (T n))⁻¹) ∧
          (Type13 S₀ (r j) ∨ Type23 S₀ (r j))) := by
  have hn2 : 2 ≤ n := by omega
  cases hinv with
  | phase0 i hR ht0 ht1 =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact oneR_not_primitive n hR hj
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht1
  | phase1 i S₀ E_S0 _ _ _ _ ht_i _ ht_o =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact theoremB1 hn2 _ (E j) hj (heval _) ht_i
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht_o
  | phase2 i S₀ E_S0 _ hS0_eval hS0_t1 hR2S _ _ ht_o =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact oneR_twoS_not_primitive_all_n hn hS0_eval hS0_t1 hR2S hj
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht_o
  | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim _ =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · refine ⟨by omega, hm, fun _ => ⟨S₀, E_S0, hS0_eval, hS0_t1, ?_, h3⟩⟩
        have hc := π_xyToPb_isConj_Tn_of_tCount_one n E_S0 hS0_t1
        rwa [hS0_eval] at hc
      · exfalso
        rw [eq_otherSlot_of_ne hne.symm] at hj
        exact hOther_not_prim hj
  | phase4 i hm ht_i _ hOther_guard =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · refine ⟨by omega, by omega, fun h3 => by omega⟩
      · rw [eq_otherSlot_of_ne hne.symm] at hj ⊢
        have hge4 : 4 ≤ tCount (E (otherSlot i)) := by
          by_contra hlt
          exact hOther_guard (Nat.lt_of_not_le hlt) hj
        exact ⟨by omega, by omega, fun h3 => by omega⟩

theorem prePrimInv_step {n muls : ℕ} (hn : 3 ≤ n)
    {r : Relators 2} {E : Fin 2 → ColoredExpr}
    (heval : ∀ k, evalColored n (E k) = r k)
    (hno_prim : ¬ HasPrimitiveRow r)
    (hinv : PrePrimInv n muls r E)
    (s : ColoredStep) :
    PrePrimInv n ((if s.isMul then 1 else 0) + muls)
      (applyWordStep s r) (applyExprStep s E) := by
  have hn2 : 2 ≤ n := by omega
  have hnot_prim : ∀ k : Fin 2, ¬ IsPrimitive (r k) := fun k hk => hno_prim ⟨k, hk⟩
  cases s with
  | inv j =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase0 j ?_ ?_ ?_
            · rw [update_self_fin2]; exact hR.inv
            · rw [update_self_fin2, tCount_inv]; exact ht0
            · rw [update_other_fin2]; exact ht1
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hR
            · rw [update_other_hit_fin2]; exact ht0
            · rw [update_self_fin2, tCount_inv]; exact ht1
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase1 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]; exact hS.inv
            · rw [update_self_fin2, tCount_inv]; exact ht_i
            · rw [update_other_fin2]; exact hRS
            · rw [update_other_fin2]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase1 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hS
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2]; exact hRS.inv
            · rw [update_self_fin2, tCount_inv]; exact ht_o
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase2 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]; exact hR2S.inv
            · rw [update_self_fin2, tCount_inv]; exact ht_i
            · rw [update_other_fin2]; exact hOther
            · rw [update_other_fin2]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hR2S
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2]
              exact hOther.elim (fun h => Or.inl h.inv) (fun h => Or.inr h.inv)
            · rw [update_self_fin2, tCount_inv]; exact ht_o
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase3 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]
              exact h3.elim (fun h => Or.inl h.inv) (fun h => Or.inr h.inv)
            · rw [update_self_fin2, tCount_inv]; exact ht_i
            · rw [update_other_fin2]; exact hOther_not_prim
            · rw [update_other_fin2]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact h3
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2]
              intro hp
              have hp' : IsPrimitive (r (otherSlot i)) := by
                simpa using isPrimitive_inv hp
              exact hOther_not_prim hp'
            · rw [update_self_fin2, tCount_inv]; exact ht_o
      | phase4 i hm ht_i ht_o hOther_guard =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase4 j hm ?_ ?_ ?_
            · rw [update_self_fin2, tCount_inv]; exact ht_i
            · rw [update_other_fin2]; exact ht_o
            · rw [update_other_fin2, update_other_fin2]; exact hOther_guard
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 i hm ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2, tCount_inv]; exact ht_o
            · rw [update_self_fin2, update_self_fin2, tCount_inv]
              intro hlt hp
              exact hOther_guard hlt (by simpa using isPrimitive_inv hp)
  | conj j w =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase0 j ?_ ?_ ?_
            · rw [update_self_fin2]; exact hR.conj w
            · rw [update_self_fin2, tCount_conj]; exact ht0
            · rw [update_other_fin2]; exact ht1
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hR
            · rw [update_other_hit_fin2]; exact ht0
            · rw [update_self_fin2, tCount_conj]; exact ht1
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase1 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]; exact hS.conj w
            · rw [update_self_fin2, tCount_conj]; exact ht_i
            · rw [update_other_fin2]; exact hRS
            · rw [update_other_fin2]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase1 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hS
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2]; exact hRS.conj w
            · rw [update_self_fin2, tCount_conj]; exact ht_o
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase2 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]; exact hR2S.conj w
            · rw [update_self_fin2, tCount_conj]; exact ht_i
            · rw [update_other_fin2]; exact hOther
            · rw [update_other_fin2]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hR2S
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2]
              exact hOther.elim (fun h => Or.inl (h.conj w)) (fun h => Or.inr (h.conj w))
            · rw [update_self_fin2, tCount_conj]; exact ht_o
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase3 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]
              exact h3.elim (fun h => Or.inl (h.conj w)) (fun h => Or.inr (h.conj w))
            · rw [update_self_fin2, tCount_conj]; exact ht_i
            · rw [update_other_fin2]; exact hOther_not_prim
            · rw [update_other_fin2]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact h3
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2]
              intro hp
              have hp' : IsPrimitive (r (otherSlot i)) := by
                have hc := isPrimitive_conj (c := w⁻¹) hp
                simpa [mul_assoc] using hc
              exact hOther_not_prim hp'
            · rw [update_self_fin2, tCount_conj]; exact ht_o
      | phase4 i hm ht_i ht_o hOther_guard =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase4 j hm ?_ ?_ ?_
            · rw [update_self_fin2, tCount_conj]; exact ht_i
            · rw [update_other_fin2]; exact ht_o
            · rw [update_other_fin2, update_other_fin2]; exact hOther_guard
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 i hm ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact ht_i
            · rw [update_self_fin2, tCount_conj]; exact ht_o
            · rw [update_self_fin2, update_self_fin2, tCount_conj]
              intro hlt hp
              have hp' : IsPrimitive (r (otherSlot i)) := by
                have hc := isPrimitive_conj (c := w⁻¹) hp
                simpa [mul_assoc] using hc
              exact hOther_guard hlt hp'
  | swap =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 =>
          refine .phase0 (otherSlot i) ?_ ?_ ?_ <;> simpa [otherSlot_invol]
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          refine .phase1 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          refine .phase2 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim ht_o =>
          refine .phase3 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
      | phase4 i hm ht_i ht_o hOther_guard =>
          refine .phase4 (otherSlot i) hm ?_ ?_ ?_ <;> simpa [otherSlot_invol]
  | mulRight dst pos =>
      simp only [ColoredStep.isMul, if_true, applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · -- Step A: T-slot (`otherSlot dst`) multiplies into R-slot (`dst`)
            let S₀ := r (otherSlot dst)
            let E_S0 := E (otherSlot dst)
            have hS_self : OneS S₀ S₀ := ⟨true, 1, by simp [sConj]⟩
            refine .phase1 (otherSlot dst) S₀ E_S0 (by omega) (heval _) ht1 ?_ ?_ ?_ ?_
            · rw [update_other_fin2]; exact hS_self
            · rw [update_other_fin2]; exact ht1
            · rw [otherSlot_invol, update_self_fin2]
              exact (mul_oneR_oneS hR (hS_self.zpow pos)).1
            · rw [otherSlot_invol, update_self_fin2, tCount_append, tCount_exprSigned, ht0, ht1]
          · -- R-slot multiplies into T-slot: stays in Phase 0
            rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hR
            · rw [update_other_hit_fin2]; exact ht0
            · rw [update_self_fin2, tCount_append, tCount_exprSigned, otherSlot_invol, ht1, ht0]
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · -- Step B (RS into S)
            refine .phase2 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]
              exact (mul_oneR_oneS_with_oneS (hRS.zpow pos) hS).2
            · rw [update_self_fin2, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [update_other_fin2]; exact Or.inr hRS
            · rw [update_other_fin2]; exact ht_o
          · -- Step B (S into RS)
            rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol]
              exact (mul_oneR_oneS_with_oneS hRS (hS.zpow pos)).1
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, update_other_hit_fin2]; exact Or.inl hS
            · rw [otherSlot_invol, update_other_hit_fin2]; exact ht_i
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · -- Step C (other into R2S)
            refine .phase3 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS hR2S (hS.zpow pos)).1
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS hR2S (hRS.zpow pos)).1
            · rw [update_self_fin2, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [update_other_fin2]; exact hnot_prim (otherSlot dst)
            · rw [update_other_fin2]; omega
          · -- Step C (R2S into other)
            rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS (hR2S.zpow pos) hS).2
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS (hR2S.zpow pos) hRS).2
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, update_other_hit_fin2]; exact hnot_prim i
            · rw [otherSlot_invol, update_other_hit_fin2]; omega
      | phase3 i S₀ E_S0 hm _ _ _ ht_i _ ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, tCount_append, tCount_exprSigned]; omega
            · rw [update_other_fin2]; exact ht_o
            · rw [update_other_fin2, update_other_fin2]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, update_other_hit_fin2]; omega
            · rw [otherSlot_invol, update_other_hit_fin2, update_other_hit_fin2]
              intro _; exact hnot_prim i
      | phase4 i hm ht_i ht_o _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, tCount_append, tCount_exprSigned]; omega
            · rw [update_other_fin2]; exact ht_o
            · rw [update_other_fin2, update_other_fin2]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, update_other_hit_fin2]; omega
            · rw [otherSlot_invol, update_other_hit_fin2, update_other_hit_fin2]
              intro _; exact hnot_prim i
  | mulLeft dst pos =>
      simp only [ColoredStep.isMul, if_true, applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · let S₀ := r (otherSlot dst)
            let E_S0 := E (otherSlot dst)
            have hS_self : OneS S₀ S₀ := ⟨true, 1, by simp [sConj]⟩
            refine .phase1 (otherSlot dst) S₀ E_S0 (by omega) (heval _) ht1 ?_ ?_ ?_ ?_
            · rw [update_other_fin2]; exact hS_self
            · rw [update_other_fin2]; exact ht1
            · rw [otherSlot_invol, update_self_fin2]
              exact (mul_oneR_oneS hR (hS_self.zpow pos)).2
            · rw [otherSlot_invol, update_self_fin2, tCount_append, tCount_exprSigned, ht0, ht1]
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_
            · rw [update_other_hit_fin2]; exact hR
            · rw [update_other_hit_fin2]; exact ht0
            · rw [update_self_fin2, tCount_append, tCount_exprSigned, otherSlot_invol, ht1, ht0]
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase2 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]
              exact (mul_oneR_oneS_with_oneS (hRS.zpow pos) hS).1
            · rw [update_self_fin2, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [update_other_fin2]; exact Or.inr hRS
            · rw [update_other_fin2]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol]
              exact (mul_oneR_oneS_with_oneS hRS (hS.zpow pos)).2
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, update_other_hit_fin2]; exact Or.inl hS
            · rw [otherSlot_invol, update_other_hit_fin2]; exact ht_i
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase3 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS hR2S (hS.zpow pos)).2
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS hR2S (hRS.zpow pos)).2
            · rw [update_self_fin2, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [update_other_fin2]; exact hnot_prim (otherSlot dst)
            · rw [update_other_fin2]; omega
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS (hR2S.zpow pos) hS).1
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS (hR2S.zpow pos) hRS).1
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, update_other_hit_fin2]; exact hnot_prim i
            · rw [otherSlot_invol, update_other_hit_fin2]; omega
      | phase3 i S₀ E_S0 hm _ _ _ ht_i _ ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, tCount_append, tCount_exprSigned]; omega
            · rw [update_other_fin2]; exact ht_o
            · rw [update_other_fin2, update_other_fin2]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, update_other_hit_fin2]; omega
            · rw [otherSlot_invol, update_other_hit_fin2, update_other_hit_fin2]
              intro _; exact hnot_prim i
      | phase4 i hm ht_i ht_o _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, tCount_append, tCount_exprSigned]; omega
            · rw [update_other_fin2]; exact ht_o
            · rw [update_other_fin2, update_other_fin2]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [update_self_fin2, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, update_other_hit_fin2]; omega
            · rw [otherSlot_invol, update_other_hit_fin2, update_other_hit_fin2]
              intro _; exact hnot_prim i

def runWordSteps : List ColoredStep → Relators 2 → Relators 2
  | [], r => r
  | s :: rest, r => runWordSteps rest (applyWordStep s r)

def runExprSteps : List ColoredStep → (Fin 2 → ColoredExpr) → (Fin 2 → ColoredExpr)
  | [], E => E
  | s :: rest, E => runExprSteps rest (applyExprStep s E)

theorem evalColored_runExprSteps (n : ℕ) (steps : List ColoredStep)
    (r : Relators 2) (E : Fin 2 → ColoredExpr)
    (heval : ∀ k, evalColored n (E k) = r k) :
    ∀ k, evalColored n (runExprSteps steps E k) = runWordSteps steps r k := by
  induction steps generalizing r E with
  | nil => exact heval
  | cons s rest ih =>
      exact ih (applyWordStep s r) (applyExprStep s E) (evalColored_applyExprStep n s r E heval)

/-- Predicate characterizing any starting presentation of `AK(n)` whose two rows are conjugates of
`relAK^±1` and `(TnWord n)^±1` in either order. -/
def IsAKnStart (n : ℕ) (r₀ : Relators 2) : Prop :=
  ∃ (i : Fin 2) (posR posT : Bool) (cR cT : Word 2),
    r₀ i = cR * zpowBool relAK posR * cR⁻¹ ∧
    r₀ (otherSlot i) = cT * zpowBool (TnWord n) posT * cT⁻¹

def aknCanonicalStart (n : ℕ) : Relators 2 :=
  ![relAK, TnWord n]

def ac00399Start : Relators 2 :=
  ![relAK, (gy⁻¹) ^ 4 * gx ^ 3]

theorem isAKnStart_canonical (n : ℕ) : IsAKnStart n (aknCanonicalStart n) := by
  refine ⟨0, true, true, 1, 1, ?_, ?_⟩
  · simp [aknCanonicalStart, zpowBool]
  · simp [aknCanonicalStart, otherSlot, zpowBool]

theorem isAKnStart_ac00399 : IsAKnStart 3 ac00399Start := by
  refine ⟨0, true, true, 1, (gx ^ 3)⁻¹, ?_, ?_⟩
  · simp [ac00399Start, zpowBool]
  · simp [ac00399Start, otherSlot, zpowBool, TnWord]

theorem isAKnStart_exists_phase0 (n : ℕ) {r₀ : Relators 2} (hstart : IsAKnStart n r₀) :
    ∃ E₀ : Fin 2 → ColoredExpr,
      (∀ k, evalColored n (E₀ k) = r₀ k) ∧ PrePrimInv n 0 r₀ E₀ := by
  obtain ⟨i, posR, posT, cR, cT, hi, ho⟩ := hstart
  let E₀ : Fin 2 → ColoredExpr := fun k =>
    if k = i then [⟨false, posR, cR⟩] else [⟨true, posT, cT⟩]
  refine ⟨E₀, ?_, ?_⟩
  · intro k
    rcases Decidable.eq_or_ne k i with rfl | hne
    · simp only [E₀, if_true]
      rw [hi]
      cases posR <;> simp [evalColored, evalFactor, baseRelator, zpowBool]
    · simp only [E₀, if_neg hne]
      rw [eq_otherSlot_of_ne hne.symm, ho]
      cases posT <;> simp [evalColored, evalFactor, baseRelator, zpowBool]
  · refine .phase0 i ⟨posR, cR, hi⟩ ?_ ?_
    · simp [E₀, tCount]
    · simp [E₀, if_neg (otherSlot_ne i), tCount]

/-- Inductive evolution along any list of `ColoredStep`s stopping at the **first** state that
contains a primitive row. -/
theorem prePrimInv_until_first_primitive {n muls : ℕ} (hn : 3 ≤ n)
    (steps : List ColoredStep)
    (r : Relators 2) (E : Fin 2 → ColoredExpr)
    (heval : ∀ k, evalColored n (E k) = r k)
    (hinv : PrePrimInv n muls r E)
    (hend : HasPrimitiveRow (runWordSteps steps r)) :
    ∃ (pref suff : List ColoredStep) (j : Fin 2),
      steps = pref ++ suff ∧
      IsPrimitive (runWordSteps pref r j) ∧
      3 ≤ tCount (runExprSteps pref E j) ∧
      3 ≤ countMuls pref + muls ∧
      (tCount (runExprSteps pref E j) = 3 →
        ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
          evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧
          (IsConj (π (xyToPb S₀)) (π (T n)) ∨ IsConj (π (xyToPb S₀)) (π (T n))⁻¹) ∧
          (Type13 S₀ (runWordSteps pref r j) ∨ Type23 S₀ (runWordSteps pref r j))) := by
  classical
  by_cases hnow : HasPrimitiveRow r
  · obtain ⟨j, hj⟩ := hnow
    obtain ⟨ht3, hm3, hfac⟩ := prePrimInv_prim_consequences hn heval hinv hj
    exact ⟨[], steps, j, rfl, hj, ht3, by simpa [countMuls] using hm3, hfac⟩
  · cases steps with
    | nil => exfalso; exact hnow hend
    | cons s rest =>
        have hstep_inv := prePrimInv_step hn heval hnow hinv s
        have hstep_eval := evalColored_applyExprStep n s r E heval
        obtain ⟨pref, suff, j, heq, hj, ht3, hm3, hfac⟩ :=
          prePrimInv_until_first_primitive hn rest (applyWordStep s r) (applyExprStep s E)
            hstep_eval hstep_inv hend
        refine ⟨s :: pref, suff, j, by rw [heq]; rfl, hj, ht3, ?_, hfac⟩
        simpa [countMuls, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm3

/-- **Unconditional All-`n` Two-`T` First-Primitive & Three-`T` Factorization Theorem (`∀ n ≥ 3`):**
Along any `(M1)/(M2)/(M3)` route (`ColoredStep`: inversions, free-group conjugations,
left/right multiplications by `±1`, row swaps) from any `AK(n)` start (`n ≥ 3`) that reaches a
presentation with a primitive row:
1. The route splits at a **first** primitive row `w = runWordSteps pref r₀ j` whose tracked
   colored expression `E_w = runExprSteps pref E₀ j` (`evalColored n E_w = w`) satisfies
   **`3 ≤ tCount E_w`**.
2. The prefix `pref` uses **at least `3` multiplication steps** (`3 ≤ countMuls pref`), hence so
   does the full route (`3 ≤ countMuls steps`).
3. **Three-`T` Route-Tree Factorization:** If `tCount E_w = 3`, there exists a single shared word
   `S₀` with a `tCount = 1` expression `E_S0` (`π (xyToPb S₀) ~ (π (T n))^±1` in `B₃`) such that
   `w` satisfies `Type13 S₀ w ∨ Type23 S₀ w`. -/
theorem akn_first_primitive_tCount_ge_three_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (steps : List ColoredStep)
    (hend : HasPrimitiveRow (runWordSteps steps r₀)) :
    ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
      (∀ k, evalColored n (E₀ k) = r₀ k) ∧
      steps = pref ++ suff ∧
      evalColored n (runExprSteps pref E₀ j) = runWordSteps pref r₀ j ∧
      IsPrimitive (runWordSteps pref r₀ j) ∧
      3 ≤ tCount (runExprSteps pref E₀ j) ∧
      3 ≤ countMuls pref ∧
      3 ≤ countMuls steps ∧
      (tCount (runExprSteps pref E₀ j) = 3 →
        ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
          evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧
          (IsConj (π (xyToPb S₀)) (π (T n)) ∨ IsConj (π (xyToPb S₀)) (π (T n))⁻¹) ∧
          (Type13 S₀ (runWordSteps pref r₀ j) ∨ Type23 S₀ (runWordSteps pref r₀ j))) := by
  obtain ⟨E₀, heval₀, hinv₀⟩ := isAKnStart_exists_phase0 n hstart
  obtain ⟨pref, suff, j, hsplit, hj, ht3, hm3, hfac⟩ :=
    prePrimInv_until_first_primitive hn steps r₀ E₀ heval₀ hinv₀ hend
  have hm_pref : 3 ≤ countMuls pref := by omega
  have hcount_app : ∀ L₁ L₂ : List ColoredStep, countMuls (L₁ ++ L₂) = countMuls L₁ + countMuls L₂ := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp [countMuls]
    | cons x xs ih => simp [countMuls, ih, Nat.add_assoc]
  have hm_all : 3 ≤ countMuls steps := by
    rw [hsplit, hcount_app]; omega
  exact ⟨E₀, pref, suff, j, heval₀, hsplit,
    evalColored_runExprSteps n pref r₀ E₀ heval₀ j,
    hj, ht3, hm_pref, hm_all, hfac⟩

/-- Data-carrying witness for a single official `AC.Step` (`AC.Step` itself is `Prop`-valued). -/
inductive ACStepData : Relators 2 → Relators 2 → Type
  | inv (R : Relators 2) (i : Fin 2) :
      ACStepData R (Function.update R i (R i)⁻¹)
  | mulRight (R : Relators 2) (i j : Fin 2) (h : i ≠ j) :
      ACStepData R (Function.update R i (R i * R j))
  | conj (R : Relators 2) (i : Fin 2) (w : Word 2) :
      ACStepData R (Function.update R i (w * R i * w⁻¹))

theorem ACStepData.nonempty_of_step {R₁ R₂ : Relators 2} (s : AC.Step R₁ R₂) :
    Nonempty (ACStepData R₁ R₂) := by
  cases s with
  | inv i => exact ⟨.inv R₁ i⟩
  | mulRight i j h => exact ⟨.mulRight R₁ i j h⟩
  | conj i w => exact ⟨.conj R₁ i w⟩

/-- Explicit path witness over official `AC.Step` moves (`AC.lean`). -/
inductive ACPath : Relators 2 → Relators 2 → Type
  | nil (R : Relators 2) : ACPath R R
  | cons {R₁ R₂ R₃ : Relators 2} (s : ACStepData R₁ R₂) (rest : ACPath R₂ R₃) : ACPath R₁ R₃

def ACPath.mulCount : {R₁ R₂ : Relators 2} → ACPath R₁ R₂ → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons (.mulRight _ _ _ _) rest => 1 + rest.mulCount
  | _, _, .cons (.inv _ _) rest => rest.mulCount
  | _, _, .cons (.conj _ _ _) rest => rest.mulCount

def stepDataToColored {R₁ R₂ : Relators 2} (s : ACStepData R₁ R₂) : ColoredStep :=
  match s with
  | .inv _ i => .inv i
  | .conj _ i w => .conj i w
  | .mulRight _ i _ _ => .mulRight i true

theorem applyWordStep_stepDataToColored {R₁ R₂ : Relators 2} (s : ACStepData R₁ R₂) :
    applyWordStep (stepDataToColored s) R₁ = R₂ := by
  cases s with
  | inv i => rfl
  | conj i w => rfl
  | mulRight i j h =>
      simp only [stepDataToColored, applyWordStep, zpowBool_true, ← eq_otherSlot_of_ne h]

def ACPath.toColoredSteps : {R₁ R₂ : Relators 2} → ACPath R₁ R₂ → List ColoredStep
  | _, _, .nil _ => []
  | _, _, .cons s rest => stepDataToColored s :: rest.toColoredSteps

theorem ACPath.run_toColoredSteps {R₁ R₂ : Relators 2} (p : ACPath R₁ R₂) :
    runWordSteps p.toColoredSteps R₁ = R₂ := by
  induction p with
  | nil R => rfl
  | cons s rest ih =>
      simp only [ACPath.toColoredSteps, runWordSteps, applyWordStep_stepDataToColored s, ih]

theorem ACPath.countMuls_toColoredSteps {R₁ R₂ : Relators 2} (p : ACPath R₁ R₂) :
    countMuls p.toColoredSteps = p.mulCount := by
  induction p with
  | nil R => rfl
  | cons s rest ih =>
      cases s <;> simp [ACPath.toColoredSteps, stepDataToColored, countMuls,
        ColoredStep.isMul, ACPath.mulCount, ih]

theorem ACPath.nonempty_of_reachable {R₁ R₂ : Relators 2} (h : AC.Reachable R₁ R₂) :
    Nonempty (ACPath R₁ R₂) := by
  induction h with
  | refl => exact ⟨.nil R₁⟩
  | tail _ hstep ih =>
      obtain ⟨p⟩ := ih
      obtain ⟨s⟩ := ACStepData.nonempty_of_step hstep
      exact ⟨p_append p (.cons s (.nil _))⟩
where
  p_append {A B C : Relators 2} : ACPath A B → ACPath B C → ACPath A C
    | .nil _, q => q
    | .cons s rest, q => .cons s (p_append rest q)

theorem hasPrimitiveRow_standard : HasPrimitiveRow (AC.standard 2) :=
  ⟨0, ⟨MulEquiv.refl (Word 2), rfl⟩⟩

/-- **Official `AC.Step` Path Corollary (`∀ n ≥ 3`):**
Every official `ACPath` from any `AK(n)` start (`n ≥ 3`) to any presentation containing a
primitive row (in particular `AC.standard 2`) uses at least `3` `Step.mulRight` steps and hits a
first primitive row of `T`-count `≥ 3` (factoring as `Type13 ∨ Type23` whenever `T`-count `= 3`). -/
theorem akn_ac_path_first_primitive_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ r_end : Relators 2} (hstart : IsAKnStart n r₀)
    (p : ACPath r₀ r_end) (hend : HasPrimitiveRow r_end) :
    3 ≤ p.mulCount ∧
      ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
        (∀ k, evalColored n (E₀ k) = r₀ k) ∧
        p.toColoredSteps = pref ++ suff ∧
        IsPrimitive (runWordSteps pref r₀ j) ∧
        3 ≤ tCount (runExprSteps pref E₀ j) ∧
        (tCount (runExprSteps pref E₀ j) = 3 →
          ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
            evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧
            (IsConj (π (xyToPb S₀)) (π (T n)) ∨ IsConj (π (xyToPb S₀)) (π (T n))⁻¹) ∧
            (Type13 S₀ (runWordSteps pref r₀ j) ∨ Type23 S₀ (runWordSteps pref r₀ j))) := by
  have hend' : HasPrimitiveRow (runWordSteps p.toColoredSteps r₀) := by
    rwa [p.run_toColoredSteps]
  obtain ⟨E₀, pref, suff, j, heval₀, hsplit, _, hj, ht3, _, hm_all, hfac⟩ :=
    akn_first_primitive_tCount_ge_three_all_n hn hstart p.toColoredSteps hend'
  rw [p.countMuls_toColoredSteps] at hm_all
  exact ⟨hm_all, E₀, pref, suff, j, heval₀, hsplit, hj, ht3, hfac⟩

theorem akn_ac_reachable_first_primitive_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (hreach : AC.Reachable r₀ (AC.standard 2)) :
    ∃ p : ACPath r₀ (AC.standard 2), 3 ≤ p.mulCount := by
  obtain ⟨p⟩ := ACPath.nonempty_of_reachable hreach
  exact ⟨p, (akn_ac_path_first_primitive_all_n hn hstart p hasPrimitiveRow_standard).1⟩

theorem ac00399_first_primitive_ge_three
    (p : ACPath ac00399Start (AC.standard 2)) :
    3 ≤ p.mulCount :=
  (akn_ac_path_first_primitive_all_n (by decide) isAKnStart_ac00399 p hasPrimitiveRow_standard).1

-- ============================================================================
-- Section 4: Explicit Two-`T` Non-First Counterexample (`AK-41` Audit Fix)
-- ============================================================================

/-- Abstract braid-group identity showing why an unrestricted two-`T` normal-closure certificate
for the primitive word `y⁻¹ * x⁻¹` exists for **every** `n : ℕ`. -/
theorem two_T_braid_identity {G₀ : Type*} [Group G₀] (x y : G₀)
    (hbraid : x * y * x = y * x * y) (n : ℕ) :
    let T₀ := x ^ n * (y⁻¹) ^ (n + 1)
    let d := x * y * x
    (x ^ n)⁻¹ * (T₀ * (d * T₀ * d⁻¹)) * x ^ n = y⁻¹ * x⁻¹ := by
  dsimp only
  let d := x * y * x
  have hdx : d * x = y * d := by
    change (x * y * x) * x = y * (x * y * x)
    calc (x * y * x) * x = (y * x * y) * x := congrArg (· * x) hbraid
      _ = y * (x * y * x) := by group
  have hdy : d * y = x * d := by
    change (x * y * x) * y = x * (x * y * x)
    calc (x * y * x) * y = x * (y * x * y) := by group
      _ = x * (x * y * x) := congrArg (x * ·) hbraid.symm
  have hx : MulAut.conj d x = y := by change d * x * d⁻¹ = y; rw [hdx]; group
  have hy : MulAut.conj d y = x := by change d * y * d⁻¹ = x; rw [hdy]; group
  have heval : d * (x ^ n * (y⁻¹) ^ (n + 1)) * d⁻¹ = y ^ n * (x⁻¹) ^ (n + 1) := by
    change MulAut.conj d (x ^ n * (y⁻¹) ^ (n + 1)) = _
    rw [map_mul, map_pow, map_pow, map_inv, hx, hy]
  change (x ^ n)⁻¹ * ((x ^ n * (y⁻¹) ^ (n + 1)) * (d * _ * d⁻¹)) * x ^ n = _
  rw [heval]
  have hy_pow : (y⁻¹) ^ (n + 1) * y ^ n = y⁻¹ := by
    rw [pow_succ' (y⁻¹) n, mul_assoc, inv_pow, inv_mul_cancel, mul_one]
  have hx_pow : (x⁻¹) ^ (n + 1) * x ^ n = x⁻¹ := by
    rw [pow_succ' (x⁻¹) n, mul_assoc, inv_pow, inv_mul_cancel, mul_one]
  calc (x ^ n)⁻¹ * ((x ^ n * (y⁻¹) ^ (n + 1)) * (y ^ n * (x⁻¹) ^ (n + 1))) * x ^ n
      = ((y⁻¹) ^ (n + 1) * y ^ n) * ((x⁻¹) ^ (n + 1) * x ^ n) := by group
    _ = y⁻¹ * x⁻¹ := by rw [hy_pow, hx_pow]

def deltaWord : Word 2 := gx * gy * gx

private theorem delta_relAK_mul_gy :
    (deltaWord * relAK * deltaWord⁻¹) * gy = deltaWord * gx * deltaWord⁻¹ := by
  unfold deltaWord relAK; group

private theorem delta_relAK_mul_gxInv :
    (deltaWord * relAK * deltaWord⁻¹) * gx⁻¹ = deltaWord * gy⁻¹ * deltaWord⁻¹ := by
  unfold deltaWord relAK; group

def rPowY (k : ℕ) : ColoredExpr :=
  match k with
  | 0 => []
  | k + 1 => rPowY k ++ [⟨false, true, gy ^ k * deltaWord⟩]

theorem evalColored_rPowY (n k : ℕ) :
    evalColored n (rPowY k) * gy ^ k = deltaWord * gx ^ k * deltaWord⁻¹ := by
  induction k with
  | zero => simp [rPowY, evalColored]
  | succ k ih =>
      simp only [rPowY, evalColored_append, evalColored, mul_one, evalFactor, baseRelator,
        Bool.false_eq_true, if_false, if_true]
      have h1 :
          evalColored n (rPowY k) * ((gy ^ k * deltaWord) * relAK * (gy ^ k * deltaWord)⁻¹) *
              gy ^ (k + 1) =
            (evalColored n (rPowY k) * gy ^ k) * ((deltaWord * relAK * deltaWord⁻¹) * gy) := by
        rw [pow_succ]; group
      rw [h1, ih, delta_relAK_mul_gy, pow_succ]
      group

theorem tCount_rPowY (k : ℕ) : tCount (rPowY k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rPowY, tCount_append, ih]; rfl

theorem rCount_rPowY (k : ℕ) : rCount (rPowY k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rPowY, rCount_append, ih]; rfl

def rPowXInv (k : ℕ) : ColoredExpr :=
  match k with
  | 0 => []
  | k + 1 => rPowXInv k ++ [⟨false, true, (gx⁻¹) ^ k * deltaWord⟩]

theorem evalColored_rPowXInv (n k : ℕ) :
    evalColored n (rPowXInv k) * (gx⁻¹) ^ k = deltaWord * (gy⁻¹) ^ k * deltaWord⁻¹ := by
  induction k with
  | zero => simp [rPowXInv, evalColored]
  | succ k ih =>
      simp only [rPowXInv, evalColored_append, evalColored, mul_one, evalFactor, baseRelator,
        Bool.false_eq_true, if_false, if_true]
      have h1 :
          evalColored n (rPowXInv k) *
              (((gx⁻¹) ^ k * deltaWord) * relAK * ((gx⁻¹) ^ k * deltaWord)⁻¹) *
              (gx⁻¹) ^ (k + 1) =
            (evalColored n (rPowXInv k) * (gx⁻¹) ^ k) *
              ((deltaWord * relAK * deltaWord⁻¹) * gx⁻¹) := by
        rw [pow_succ]; group
      rw [h1, ih, delta_relAK_mul_gxInv, pow_succ]
      group

theorem tCount_rPowXInv (k : ℕ) : tCount (rPowXInv k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rPowXInv, tCount_append, ih]; rfl

theorem rCount_rPowXInv (k : ℕ) : rCount (rPowXInv k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rPowXInv, rCount_append, ih]; rfl

/-- Explicit `ColoredExpr` in `Word 2` with `tCount = 2` and `rCount = 2 * n + 1` that evaluates
in the **free group `Word 2`** to the primitive word `gy⁻¹ * gx⁻¹` for every `n : ℕ`. -/
def two_T_colored_counterexample (n : ℕ) : ColoredExpr :=
  let E_mid := rPowY n ++ conjColored (gy ^ n) (rPowXInv (n + 1))
  conjColored ((gx ^ n)⁻¹)
    ([⟨true, true, 1⟩] ++ invColored E_mid ++ [⟨true, true, deltaWord⟩])

theorem isPrimitive_gyInv_mul_gxInv : IsPrimitive (gy⁻¹ * gx⁻¹) := by
  simpa [mul_inv_rev] using isPrimitive_inv isPrimitive_gx_mul_gy

/-- **Unrestricted Two-`T` Counterexample in `Word 2` (`∀ n : ℕ`, `AK-41` Audit Resolution):**
For **every** `n : ℕ` (including all `n ≥ 3`), there exists an explicit normal-closure certificate
`E = two_T_colored_counterexample n : ColoredExpr` using **only `2` conjugates of `TnWord n`**
(`tCount E = 2`, `rCount E = 2 * n + 1`) whose free-group product is the primitive element
`gy⁻¹ * gx⁻¹`. Together with `akn_first_primitive_tCount_ge_three_all_n`, this proves both halves
of the audited `AK-41` distinction: two-`T` normal-closure certificates for primitive words exist
for every `n`, whereas no AC route from `AK(n)` (`n ≥ 3`) can ever reach a primitive word with
`tCount ≤ 2` as its **first** primitive row. -/
theorem ak41_nonfirst_two_T_counterexample_all_n (n : ℕ) :
    IsPrimitive (gy⁻¹ * gx⁻¹) ∧
    evalColored n (two_T_colored_counterexample n) = gy⁻¹ * gx⁻¹ ∧
    tCount (two_T_colored_counterexample n) = 2 ∧
    rCount (two_T_colored_counterexample n) = 2 * n + 1 := by
  refine ⟨isPrimitive_gyInv_mul_gxInv, ?_, ?_, ?_⟩
  · let E_mid := rPowY n ++ conjColored (gy ^ n) (rPowXInv (n + 1))
    have hEmid :
        evalColored n E_mid * (gy ^ n * (gx⁻¹) ^ (n + 1)) =
          deltaWord * TnWord n * deltaWord⁻¹ := by
      dsimp [E_mid]
      rw [evalColored_append, evalColored_conj]
      have h1 :
          (evalColored n (rPowY n) * (gy ^ n * evalColored n (rPowXInv (n + 1)) * (gy ^ n)⁻¹)) *
              (gy ^ n * (gx⁻¹) ^ (n + 1)) =
            (evalColored n (rPowY n) * gy ^ n) *
              (evalColored n (rPowXInv (n + 1)) * (gx⁻¹) ^ (n + 1)) := by
        group
      rw [h1, evalColored_rPowY, evalColored_rPowXInv]
      unfold TnWord
      group
    have hdef : two_T_colored_counterexample n =
        conjColored ((gx ^ n)⁻¹)
          ([⟨true, true, 1⟩] ++ invColored E_mid ++ [⟨true, true, deltaWord⟩]) := rfl
    rw [hdef, evalColored_conj, evalColored_append, evalColored_append, evalColored_inv]
    have ht1 : evalColored n [⟨true, true, (1 : Word 2)⟩] = TnWord n := by
      simp [evalColored, evalFactor, baseRelator]
    have ht2 : evalColored n [⟨true, true, deltaWord⟩] = deltaWord * TnWord n * deltaWord⁻¹ := by
      simp [evalColored, evalFactor, baseRelator]
    rw [ht1, ht2]
    have hinv_cancel :
        TnWord n * (evalColored n E_mid)⁻¹ * (deltaWord * TnWord n * deltaWord⁻¹) =
          gx ^ n * ((gy⁻¹) ^ (n + 1) * gy ^ n) * (gx⁻¹) ^ (n + 1) := by
      rw [← hEmid]
      unfold TnWord
      group
    rw [hinv_cancel]
    have hy_pow : (gy⁻¹) ^ (n + 1) * gy ^ n = gy⁻¹ := by
      rw [pow_succ' (gy⁻¹) n, mul_assoc, inv_pow, inv_mul_cancel, mul_one]
    have hx_pow : (gx⁻¹) ^ (n + 1) * gx ^ n = gx⁻¹ := by
      rw [pow_succ' (gx⁻¹) n, mul_assoc, inv_pow, inv_mul_cancel, mul_one]
    rw [hy_pow]
    calc (gx ^ n)⁻¹ * (gx ^ n * gy⁻¹ * (gx⁻¹) ^ (n + 1)) * ((gx ^ n)⁻¹)⁻¹
        = gy⁻¹ * ((gx⁻¹) ^ (n + 1) * gx ^ n) := by group
      _ = gy⁻¹ * gx⁻¹ := by rw [hx_pow]
  · have hdef : two_T_colored_counterexample n =
        conjColored ((gx ^ n)⁻¹)
          ([⟨true, true, 1⟩] ++
            invColored (rPowY n ++ conjColored (gy ^ n) (rPowXInv (n + 1))) ++
            [⟨true, true, deltaWord⟩]) := rfl
    rw [hdef, tCount_conj, tCount_append, tCount_append, tCount_inv,
      tCount_append, tCount_rPowY, tCount_conj, tCount_rPowXInv]
    rfl
  · have hdef : two_T_colored_counterexample n =
        conjColored ((gx ^ n)⁻¹)
          ([⟨true, true, 1⟩] ++
            invColored (rPowY n ++ conjColored (gy ^ n) (rPowXInv (n + 1))) ++
            [⟨true, true, deltaWord⟩]) := rfl
    rw [hdef, rCount_conj, rCount_append, rCount_append, rCount_inv,
      rCount_append, rCount_rPowY, rCount_conj, rCount_rPowXInv]
    have h1 : rCount [⟨true, true, (1 : Word 2)⟩] = 0 := rfl
    have h2 : rCount [⟨true, true, deltaWord⟩] = 0 := rfl
    rw [h1, h2]
    omega

end AKnTwoTAllN
