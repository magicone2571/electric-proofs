import TruncatedAlgebra
import RelativeQuadratic
import Bluepug.Words

/-! Protecting the first relator in a presentation with y⁻³xy³ = x². -/
namespace ProtectedDoublingRelator

open AC Function RelativeQuadratic TruncatedAlgebra

private theorem expSum_pow_local (i : Fin 2) (w : F) (m : ℕ) :
    Bluepug.expSum i (w ^ m) = (m : ℤ) * Bluepug.expSum i w := by
  induction m with
  | zero =>
    simp [Bluepug.expSum]
  | succ m ih =>
    rw [pow_succ, Bluepug.expSum_mul, ih]
    push_cast
    ring

private theorem expSum_zpow_local (i : Fin 2) (w : F) (k : ℤ) :
    Bluepug.expSum i (w ^ k) = k * Bluepug.expSum i w := by
  rcases k with m | m
  · simp only [Int.ofNat_eq_natCast, zpow_natCast, expSum_pow_local]
  · rw [zpow_negSucc, Bluepug.expSum_inv, expSum_pow_local, Int.negSucc_eq]
    push_cast
    ring
theorem primitive_slope_B1 {u : F} (hu : IsPrimitive u)
    (h : Bluepug.expSum 0 u - 2 * Bluepug.expSum 1 u = 1) :
    IsConj u (gx * (gy * gx ^ 2) ^ Bluepug.expSum 1 u) := by
  set m := Bluepug.expSum 1 u
  let α₁ : F ≃* F := autOf gx (gy * gx ^ 2) gx (gy * gx⁻¹ ^ 2)
    (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])
  let α₂ : F ≃* F := autOf (gx * gy ^ m) gy (gx * gy ^ (-m)) gy
    (by
      have hy : FreeGroup.lift ![gx * gy ^ (-m), gy] (gy ^ m) = gy ^ m := by rw [map_zpow]; simp [gy]
      simp only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero]
      change (gx * gy ^ (-m)) * FreeGroup.lift ![gx * gy ^ (-m), gy] (gy ^ m) = gx
      rw [hy]; group)
    (by simp [gx, gy])
    (by
      have hy : FreeGroup.lift ![gx * gy ^ m, gy] (gy ^ (-m)) = gy ^ (-m) := by rw [map_zpow]; simp [gy]
      simp only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero]
      change (gx * gy ^ m) * FreeGroup.lift ![gx * gy ^ m, gy] (gy ^ (-m)) = gx
      rw [hy]; group)
    (by simp [gx, gy])
  have hprim_rhs : IsPrimitive (gx * (gy * gx ^ 2) ^ m) := by
    refine ⟨α₂.trans α₁, ?_⟩
    change α₁ (α₂ gx) = _
    have h2 : α₂ gx = gx * gy ^ m := by simp [α₂]
    have h1x : α₁ gx = gx := by simp [α₁]
    have h1y : α₁ gy = gy * gx ^ 2 := by simp [α₁]
    rw [h2, map_mul, map_zpow, h1x, h1y]
  apply primitive_conj_of_expSum u _ hu hprim_rhs
  · simp only [Bluepug.expSum_mul, expSum_zpow_local, expSum_pow_local, Bluepug.expSum_of, gx, gy]
    dsimp [m] at *; linarith
  · simp only [Bluepug.expSum_mul, expSum_zpow_local, expSum_pow_local, Bluepug.expSum_of, gx, gy]
    dsimp [m]; ring


open Bluepug
attribute [local simp] expSum_pow_local

theorem mod_toNat_lt (N : ℕ) (hN : 0 < N) (m : ℤ) : (m % (N : ℤ)).toNat < N := by
  have hlt : m % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos m (by omega)
  have hnn : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega)
  omega

theorem zpow_eq_pow_mod {G : Type*} [Group G] (g : G) (N : ℕ) (hN : 0 < N)
    (hg : g ^ N = 1) (m : ℤ) :
    g ^ m = g ^ (m % (N : ℤ)).toNat := by
  have hdiv : m = (N : ℤ) * (m / (N : ℤ)) + m % (N : ℤ) := (Int.mul_ediv_add_emod m N).symm
  have hnn : 0 ≤ m % (N : ℤ) := Int.emod_nonneg m (by omega)
  have htoNat : ((m % (N : ℤ)).toNat : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg hnn
  calc g ^ m = g ^ ((N : ℤ) * (m / (N : ℤ)) + m % (N : ℤ)) := congrArg (g ^ ·) hdiv
    _ = (g ^ (N : ℤ)) ^ (m / (N : ℤ)) * g ^ (m % (N : ℤ)) := by rw [zpow_add, zpow_mul]
    _ = g ^ (m % (N : ℤ)) := by rw [zpow_natCast, hg, one_zpow, one_mul]
    _ = g ^ (((m % (N : ℤ)).toNat : ℤ)) := congrArg (g ^ ·) htoNat.symm
    _ = g ^ (m % (N : ℤ)).toNat := zpow_natCast g _

def isRow0Mul (m : ℕ) : Bool := m == 2 || m == 3
structure AddFunc where
  toFun : Word 2 → ℤ
  map_mul' : ∀ a b : Word 2, toFun (a * b) = toFun a + toFun b
  map_inv' : ∀ a : Word 2, toFun a⁻¹ = -toFun a

theorem AddFunc.map_conj (e : AddFunc) (g w : Word 2) :
    e.toFun (g * w * g⁻¹) = e.toFun w := by
  rw [e.map_mul', e.map_mul', e.map_inv']
  ring

def linExpFunc (c₀ c₁ : ℤ) : AddFunc where
  toFun w := c₀ * Bluepug.expSum 0 w + c₁ * Bluepug.expSum 1 w
  map_mul' a b := by simp only [Bluepug.expSum_mul]; ring
  map_inv' a := by simp only [Bluepug.expSum_inv]; ring

/-- Kernel predicate `ρ w = 1 ∧ e w = 0`. -/
def KerPred {G : Type*} [Group G] (ρ : Word 2 →* G) (e : AddFunc) (w : Word 2) : Prop :=
  ρ w = 1 ∧ e.toFun w = 0

/-- Signed conjugacy-class predicate relative to `(ρ, e)` and seed word `w₀`. -/
def InvPred {G : Type*} [Group G] (ρ : Word 2 →* G) (e : AddFunc) (w₀ w : Word 2) : Prop :=
  ∃ g : Word 2,
    (ρ w = ρ g * ρ w₀ * (ρ g)⁻¹ ∧ e.toFun w = e.toFun w₀) ∨
    (ρ w = ρ g * (ρ w₀)⁻¹ * (ρ g)⁻¹ ∧ e.toFun w = -e.toFun w₀)

theorem kerPred_inv {G : Type*} [Group G] {ρ : Word 2 →* G} {e : AddFunc} {w : Word 2}
    (h : KerPred ρ e w) : KerPred ρ e w⁻¹ :=
  ⟨by rw [map_inv, h.1, inv_one], by rw [e.map_inv', h.2, neg_zero]⟩

theorem kerPred_conj {G : Type*} [Group G] {ρ : Word 2 →* G} {e : AddFunc} (c : Word 2) {w : Word 2}
    (h : KerPred ρ e w) : KerPred ρ e (c * w * c⁻¹) :=
  ⟨by rw [map_mul, map_mul, map_inv, h.1, mul_one, mul_inv_cancel],
   by rw [e.map_conj, h.2]⟩

theorem invPred_self {G : Type*} [Group G] (ρ : Word 2 →* G) (e : AddFunc) (w₀ : Word 2) :
    InvPred ρ e w₀ w₀ :=
  ⟨1, Or.inl ⟨by simp, rfl⟩⟩

theorem invPred_inv {G : Type*} [Group G] {ρ : Word 2 →* G} {e : AddFunc} {w₀ w : Word 2}
    (h : InvPred ρ e w₀ w) : InvPred ρ e w₀ w⁻¹ := by
  obtain ⟨g, ⟨hρ, he⟩ | ⟨hρ, he⟩⟩ := h
  · refine ⟨g, Or.inr ⟨?_, by rw [e.map_inv', he]⟩⟩
    rw [map_inv, hρ]; group
  · refine ⟨g, Or.inl ⟨?_, by rw [e.map_inv', he, neg_neg]⟩⟩
    rw [map_inv, hρ]; group

theorem invPred_conj {G : Type*} [Group G] {ρ : Word 2 →* G} {e : AddFunc} {w₀ : Word 2}
    (c : Word 2) {w : Word 2} (h : InvPred ρ e w₀ w) : InvPred ρ e w₀ (c * w * c⁻¹) := by
  obtain ⟨g, ⟨hρ, he⟩ | ⟨hρ, he⟩⟩ := h
  · refine ⟨c * g, Or.inl ⟨?_, by rw [e.map_conj, he]⟩⟩
    rw [map_mul, map_mul, map_inv, hρ, map_mul]; group
  · refine ⟨c * g, Or.inr ⟨?_, by rw [e.map_conj, he]⟩⟩
    rw [map_mul, map_mul, map_inv, hρ, map_mul]; group

theorem invPred_mul_ker {G : Type*} [Group G] {ρ : Word 2 →* G} {e : AddFunc} {w₀ u k : Word 2}
    (hu : InvPred ρ e w₀ u) (hk : KerPred ρ e k) : InvPred ρ e w₀ (u * k) := by
  obtain ⟨g, ⟨hρ, he⟩ | ⟨hρ, he⟩⟩ := hu
  · exact ⟨g, Or.inl ⟨by rw [map_mul, hk.1, mul_one, hρ], by rw [e.map_mul', hk.2, add_zero, he]⟩⟩
  · exact ⟨g, Or.inr ⟨by rw [map_mul, hk.1, mul_one, hρ], by rw [e.map_mul', hk.2, add_zero, he]⟩⟩

theorem ker_mul_invPred {G : Type*} [Group G] {ρ : Word 2 →* G} {e : AddFunc} {w₀ k u : Word 2}
    (hk : KerPred ρ e k) (hu : InvPred ρ e w₀ u) : InvPred ρ e w₀ (k * u) := by
  obtain ⟨g, ⟨hρ, he⟩ | ⟨hρ, he⟩⟩ := hu
  · exact ⟨g, Or.inl ⟨by rw [map_mul, hk.1, one_mul, hρ], by rw [e.map_mul', hk.2, zero_add, he]⟩⟩
  · exact ⟨g, Or.inr ⟨by rw [map_mul, hk.1, one_mul, hρ], by rw [e.map_mul', hk.2, zero_add, he]⟩⟩

private theorem move_not_row0Mul {G : Type*} [Group G] {ρ : Word 2 →* G} {e : AddFunc} {w₀ : Word 2}
    {R : Relators 2} {m : ℕ} (hm : isRow0Mul m = false)
    (h0 : KerPred ρ e (R 0)) (h1 : InvPred ρ e w₀ (R 1)) :
    KerPred ρ e ((move m R) 0) ∧ InvPred ρ e w₀ ((move m R) 1) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [move, kerPred_inv h0, h1]
  by_cases hm1 : m = 1
  · subst hm1; simp [move, h0, invPred_inv h1]
  by_cases hm2 : m = 2
  · subst hm2; simp [isRow0Mul] at hm
  by_cases hm3 : m = 3
  · subst hm3; simp [isRow0Mul] at hm
  by_cases hm4 : m = 4
  · subst hm4; simp [move, h0, invPred_mul_ker h1 h0]
  by_cases hm5 : m = 5
  · subst hm5; simp [move, h0, invPred_mul_ker h1 (kerPred_inv h0)]
  by_cases hm10 : m < 10
  · have hstep : move m R = update R 0 (conjLetter (m - 6) * R 0 * (conjLetter (m - 6))⁻¹) := by
      simp [move, hm0, hm1, hm2, hm3, hm4, hm5, hm10]
    rw [hstep]; simp [kerPred_conj _ h0, h1]
  by_cases hm14 : m < 14
  · have hstep : move m R = update R 1 (conjLetter (m - 10) * R 1 * (conjLetter (m - 10))⁻¹) := by
      simp [move, hm0, hm1, hm2, hm3, hm4, hm5, hm10, hm14]
    rw [hstep]; simp [h0, invPred_conj _ h1]
  · have hstep : move m R = R := by simp [move, hm0, hm1, hm2, hm3, hm4, hm5, hm10, hm14]
    rw [hstep]; exact ⟨h0, h1⟩

/-- **Protected Row-0 Execution Theorem:**
Any `ac-r2-v1` move list with no row-0 multiplications (`2, 3`) preserves `KerPred` on row 0 and
`InvPred` on row 1. -/
theorem row0_protected_invariant {G : Type*} [Group G] (ρ : Word 2 →* G) (e : AddFunc) (w₀ : Word 2) :
    ∀ (ms : List ℕ) (R : Relators 2),
      (∀ m ∈ ms, isRow0Mul m = false) →
      KerPred ρ e (R 0) →
      InvPred ρ e w₀ (R 1) →
      KerPred ρ e ((applyRoute R ms) 0) ∧ InvPred ρ e w₀ ((applyRoute R ms) 1)
  | [], R, _, h0, h1 => ⟨h0, h1⟩
  | m :: ms, R, hno, h0, h1 => by
    obtain ⟨h0', h1'⟩ := move_not_row0Mul (hno m (by simp)) h0 h1
    exact row0_protected_invariant ρ e w₀ ms (move m R) (fun x hx => hno x (by simp [hx])) h0' h1'

private abbrev x : Word 2 := FreeGroup.of 0
private abbrev y : Word 2 := FreeGroup.of 1

def wordD : Word 2 := y⁻¹ * x⁻¹ * y⁻¹ * x⁻¹ ^ 2 * y * x
def wordC : Word 2 := y⁻¹ ^ 3 * x⁻¹ * y ^ 3 * x ^ 2
def wordT : Word 2 := y⁻¹ ^ 3 * x⁻¹ * y * x⁻¹ ^ 2
def wordPk (k : ℤ) : Word 2 := wordD * (wordC * wordT * wordC⁻¹ * wordT⁻¹) ^ k
def wordP5 : Word 2 := wordPk 5
def doublingPresentation : Relators 2 := ![wordD, wordC]
def rhoSD5 : Word 2 →* SD5 := FreeGroup.lift ![sdX, sdY]

def eB1 : AddFunc := linExpFunc 1 (-2)


theorem rhoSD5_wordD_eq : rhoSD5 wordD = sdWordD := by
  simp only [wordD, sdWordD, rhoSD5, x, y, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem rhoSD5_wordC_eq : rhoSD5 wordC = sdWordC := by
  simp only [wordC, sdWordC, rhoSD5, x, y, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem rhoSD5_wordT_eq : rhoSD5 wordT = sdWordT := by
  simp only [wordT, sdWordT, rhoSD5, x, y, map_mul, map_inv, map_pow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem rhoSD5_yxx_eq : rhoSD5 (y * x ^ 2) = sdYXX := by
  simp only [sdYXX, rhoSD5, x, y, map_mul, map_pow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one]

theorem rhoSD5_D : rhoSD5 wordD = 1 := by
  rw [rhoSD5_wordD_eq]
  decide +kernel

theorem ker_D_B1 : KerPred rhoSD5 eB1 wordD := by
  refine ⟨rhoSD5_D, ?_⟩
  simp [eB1, linExpFunc, wordD, Bluepug.expSum_mul, Bluepug.expSum_inv]; try ring


theorem unitOnePlusV_pow5 : unitOnePlusV ^ 5 = 1 := by
  decide +kernel

theorem rhoSD5_yxx : rhoSD5 (y * x ^ 2) = ⟨⟨algOnePlusU, rfl⟩, 0⟩ := by
  rw [rhoSD5_yxx_eq]
  decide +kernel

theorem rhoSD5_prim_B1 (m : ℤ) :
    rhoSD5 (x * (y * x ^ 2) ^ m) = ⟨unitOnePlusV ^ (m % 5).toNat, 1⟩ := by
  have hyxx : ∀ r : ℕ, rhoSD5 (x * (y * x ^ 2) ^ r) = ⟨unitOnePlusV ^ r, 1⟩ := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, mul_one]
      rfl
    | succ r ih =>
      have hexp : x * (y * x ^ 2) ^ (r + 1) = (x * (y * x ^ 2) ^ r) * (y * x ^ 2) := by
        rw [pow_succ, mul_assoc]
      rw [hexp, map_mul, ih, rhoSD5_yxx]
      apply SD5.ext
      · change unitOnePlusV ^ r * zpowPhiUnit 1 ⟨algOnePlusU, rfl⟩ = unitOnePlusV ^ (r + 1)
        have hphiU : zpowPhiUnit 1 ⟨algOnePlusU, rfl⟩ = unitOnePlusV := by decide +kernel
        rw [hphiU, pow_succ]
      · rfl
  have hord5 : (rhoSD5 (y * x ^ 2)) ^ 5 = 1 := by
    rw [rhoSD5_yxx]
    decide +kernel
  rw [map_mul, map_zpow, zpow_eq_pow_mod _ 5 (by decide) hord5 m, ← map_pow, ← map_mul]
  exact hyxx _

theorem rhoSD5_C_k : (rhoSD5 wordC).k = 1 := by
  rw [rhoSD5_wordC_eq]; decide +kernel

theorem rhoSD5_T_k : (rhoSD5 wordT).k = 1 := by
  rw [rhoSD5_wordT_eq]; decide +kernel

theorem B1_no_conjugacy_in_SD5 (m : ℤ) (g : SD5) :
    rhoSD5 (x * (y * x ^ 2) ^ m) ≠ g * rhoSD5 wordC * g⁻¹ := by
  intro heq
  rw [rhoSD5_prim_B1 m] at heq
  have hc_eta : rhoSD5 wordC = ⟨sdWordC.u, 1⟩ := by
    have hk := rhoSD5_C_k
    rw [rhoSD5_wordC_eq] at hk ⊢
    exact SD5.ext rfl hk
  rw [hc_eta] at heq
  obtain ⟨H, hH_eq⟩ := sd5_cyclic_normalize heq
  let r : Fin 5 := ⟨(m % 5).toNat, mod_toNat_lt 5 (by decide) m⟩
  rw [sdWordC_u_eq, show (unitOnePlusV ^ (m % 5).toNat).val = algQ r from unitOnePlusV_pow_eq r] at hH_eq
  have heval := witness_B1 r H.val
  have hsub0 : subAlg (mulAlg H.val (algQ r)) (mulAlg algUC (phiAlg H.val)) = algZero := by
    rw [hH_eq, subAlg_self]
  rw [hsub0, dotB1_zero, H.c00_eq] at heval
  exact absurd heval (by decide)

/-- **`B1` Invariant-Exclusion Theorem (`invA_doublingPresentation_not_primitive`):**
No element satisfying `InvPred rhoSD5 eB1 wordC` is primitive in `FreeGroup (Fin 2)`. -/
theorem invA_doublingPresentation_not_primitive (w : Word 2) (hInv : InvPred rhoSD5 eB1 wordC w) :
    ¬ IsPrimitive w := by
  intro hprim
  have heC : eB1.toFun wordC = 1 := by
    simp [eB1, linExpFunc, wordC, Bluepug.expSum_mul, Bluepug.expSum_inv]; try ring
  obtain ⟨g, ⟨hρ, he⟩ | ⟨hρ, he⟩⟩ := hInv
  · rw [heC] at he
    have hsl : Bluepug.expSum 0 w - 2 * Bluepug.expSum 1 w = 1 := by
      simpa [eB1, linExpFunc] using he
    obtain ⟨c, hc⟩ := isConj_iff.mp (primitive_slope_B1 hprim hsl)
    have hρ_eq : rhoSD5 (x * (y * x ^ 2) ^ Bluepug.expSum 1 w) =
        (rhoSD5 c * rhoSD5 g) * rhoSD5 wordC * (rhoSD5 c * rhoSD5 g)⁻¹ := by
      rw [← hc, map_mul, map_mul, hρ, map_inv]
      group
    exact B1_no_conjugacy_in_SD5 _ _ hρ_eq
  · rw [heC] at he
    have hsl : Bluepug.expSum 0 w⁻¹ - 2 * Bluepug.expSum 1 w⁻¹ = 1 := by
      have he_inv := eB1.map_inv' w
      rw [he] at he_inv
      simpa [eB1, linExpFunc] using he_inv
    obtain ⟨c, hc⟩ := isConj_iff.mp (primitive_slope_B1 (isPrimitive_inv hprim) hsl)
    have hρ_winv : rhoSD5 w⁻¹ = rhoSD5 g * rhoSD5 wordC * (rhoSD5 g)⁻¹ := by
      rw [map_inv, hρ]; group
    have hρ_eq : rhoSD5 (x * (y * x ^ 2) ^ Bluepug.expSum 1 w⁻¹) =
        (rhoSD5 c * rhoSD5 g) * rhoSD5 wordC * (rhoSD5 c * rhoSD5 g)⁻¹ := by
      rw [← hc, map_mul, map_mul, hρ_winv, map_inv]
      group
    exact B1_no_conjugacy_in_SD5 _ _ hρ_eq

/-- **`B1` Primary Protected-`D` Theorem (`B1_no_row0Protected_primitive`):**
No `ac-r2-v1` move list starting at `(D, C)` without row-0 multiplications (`2, 3`) produces a
primitive second row, regardless of route length or intermediate word lengths. -/
theorem B1_no_row0Protected_primitive {ms : List ℕ} (hno : ∀ m ∈ ms, isRow0Mul m = false) :
    ¬ IsPrimitive ((applyRoute doublingPresentation ms) 1) := by
  have h := row0_protected_invariant rhoSD5 eB1 wordC ms doublingPresentation hno ker_D_B1 (invPred_self _ _ _)
  exact invA_doublingPresentation_not_primitive _ h.2

theorem rhoSD5_comm_CT_pow5 : (rhoSD5 (wordC * wordT * wordC⁻¹ * wordT⁻¹)) ^ 5 = 1 := by
  have hc : rhoSD5 wordC = ⟨⟨algUC, rfl⟩, 1⟩ := by
    have hk := rhoSD5_C_k
    rw [rhoSD5_wordC_eq] at hk ⊢
    exact SD5.ext (Unit5.ext sdWordC_u_eq) hk
  have ht : rhoSD5 wordT = ⟨⟨algUT, rfl⟩, 1⟩ := by
    have hk := rhoSD5_T_k
    rw [rhoSD5_wordT_eq] at hk ⊢
    exact SD5.ext (Unit5.ext sdWordT_u_eq) hk
  simp only [map_mul, map_inv, hc, ht]
  exact of_decide_eq_true rfl

theorem ker_Pk_of_dvd5 {k : ℤ} (hdvd : 5 ∣ k) : KerPred rhoSD5 eB1 (wordPk k) := by
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨?_, ?_⟩
  · rw [wordPk, map_mul, rhoSD5_D, one_mul, map_zpow, zpow_mul,
      show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast, rhoSD5_comm_CT_pow5, one_zpow]
  · simp only [wordPk, eB1.map_mul']
    have hd0 : eB1.toFun wordD = 0 := ker_D_B1.2
    have h0 : eB1.toFun 1 = 0 := by
      have h1 := eB1.map_mul' 1 1; rw [mul_one] at h1; omega
    have hc1 : eB1.toFun (wordC * wordT * wordC⁻¹ * wordT⁻¹) = 0 := by
      simp [eB1.map_mul', eB1.map_inv']; try ring
    have hp : ∀ m : ℕ, eB1.toFun ((wordC * wordT * wordC⁻¹ * wordT⁻¹) ^ m) = 0 := by
      intro m; induction m with
      | zero => rw [pow_zero]; exact h0
      | succ m ih => rw [pow_succ, eB1.map_mul', ih, hc1]; rfl
    have hcomm0 : ∀ n : ℤ, eB1.toFun ((wordC * wordT * wordC⁻¹ * wordT⁻¹) ^ n) = 0 := by
      intro n
      rcases n with m | m
      · exact hp m
      · rw [zpow_negSucc, eB1.map_inv', hp]; rfl
    rw [hd0, hcomm0]; rfl

theorem B2_no_T_conj_C_SD5 (g : SD5) : rhoSD5 wordT ≠ g * rhoSD5 wordC * g⁻¹ := by
  intro heq
  have hc_eta : rhoSD5 wordC = ⟨sdWordC.u, 1⟩ := by
    have hk := rhoSD5_C_k; rw [rhoSD5_wordC_eq] at hk ⊢; exact SD5.ext rfl hk
  have ht_eta : rhoSD5 wordT = ⟨sdWordT.u, 1⟩ := by
    have hk := rhoSD5_T_k; rw [rhoSD5_wordT_eq] at hk ⊢; exact SD5.ext rfl hk
  rw [hc_eta, ht_eta] at heq
  obtain ⟨H, hH_eq⟩ := sd5_cyclic_normalize heq
  rw [sdWordC_u_eq, sdWordT_u_eq] at hH_eq
  have heval := witness_B2 H.val
  have hsub0 : subAlg (mulAlg H.val algUT) (mulAlg algUC (phiAlg H.val)) = algZero := by
    rw [hH_eq, subAlg_self]
  rw [hsub0, H.c00_eq] at heval
  have hz0 : dotP5 algZero = 0 := rfl
  rw [hz0] at heval
  exact absurd heval (by decide)

theorem B2_no_row0Protected_Pk_to_T {k : ℤ} (hdvd : 5 ∣ k)
    {ms : List ℕ} (hno : ∀ m ∈ ms, isRow0Mul m = false) :
    ¬ (IsConj ((applyRoute ![wordPk k, wordC] ms) 1) wordT ∨
       IsConj ((applyRoute ![wordPk k, wordC] ms) 1) wordT⁻¹) := by
  have heC : eB1.toFun wordC = 1 := by
    simp [eB1, linExpFunc, wordC, Bluepug.expSum_mul, Bluepug.expSum_inv]; try ring
  have heT : eB1.toFun wordT = 1 := by
    simp [eB1, linExpFunc, wordT, Bluepug.expSum_mul, Bluepug.expSum_inv]; try ring
  obtain ⟨_, g, ⟨hρ, he⟩ | ⟨hρ, he⟩⟩ :=
    row0_protected_invariant rhoSD5 eB1 wordC ms ![wordPk k, wordC] hno (ker_Pk_of_dvd5 hdvd)
      (invPred_self _ _ _)
  · rintro (hc | hc)
    · obtain ⟨u, hu⟩ := isConj_iff.mp hc
      have hT_conj : rhoSD5 wordT = (rhoSD5 u * rhoSD5 g) * rhoSD5 wordC * (rhoSD5 u * rhoSD5 g)⁻¹ := by
        rw [← hu, map_mul, map_mul, map_inv, hρ]; group
      exact B2_no_T_conj_C_SD5 _ hT_conj
    · obtain ⟨u, hu⟩ := isConj_iff.mp hc
      have he_u := congrArg eB1.toFun hu
      rw [eB1.map_conj, he, heC, eB1.map_inv', heT] at he_u
      omega
  · rintro (hc | hc)
    · obtain ⟨u, hu⟩ := isConj_iff.mp hc
      have he_u := congrArg eB1.toFun hu
      rw [eB1.map_conj, he, heC, heT] at he_u
      omega
    · obtain ⟨u, hu⟩ := isConj_iff.mp hc
      have hT_conj : rhoSD5 wordT = (rhoSD5 u * rhoSD5 g) * rhoSD5 wordC * (rhoSD5 u * rhoSD5 g)⁻¹ := by
        have hu_inv : wordT = u * ((applyRoute ![wordPk k, wordC] ms) 1)⁻¹ * u⁻¹ := by
          have := congrArg Inv.inv hu
          rw [inv_inv] at this; rw [← this]; group
        rw [hu_inv, map_mul, map_mul, map_inv, map_inv, hρ]; group
      exact B2_no_T_conj_C_SD5 _ hT_conj

theorem B2_no_row0Protected_P5_to_T {ms : List ℕ} (hno : ∀ m ∈ ms, isRow0Mul m = false) :
    applyRoute ![wordP5, wordC] ms ≠ ![wordP5, wordT] := by
  intro heq
  apply B2_no_row0Protected_Pk_to_T (k := 5) ⟨1, rfl⟩ hno
  left
  have h1 : (applyRoute ![wordP5, wordC] ms) 1 = wordT := by rw [heq]; rfl
  change IsConj ((applyRoute ![wordP5, wordC] ms) 1) wordT
  rw [h1]

end ProtectedDoublingRelator
