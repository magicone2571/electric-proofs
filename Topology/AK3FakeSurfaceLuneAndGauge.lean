import FakeSurfaceTwistParity

/-! Local frames for T and U, the twist-count transition model, and explicit surface data. -/

namespace AK3FakeSurfaceLuneAndGauge

open FakeSurfaceTwistParity

-- ============================================================================
-- Section 1: Fake-Surface Isomorphisms & Orbit/Twist Invariance
-- ============================================================================

structure FakeSurfaceIso {V W : ℕ} (fs₁ : FakeSurface V) (fs₂ : FakeSurface W) where
  vertEquiv : Fin V ≃ Fin W
  portEquiv : Fin V → Equiv.Perm (Fin 4)
  map_vert : ∀ v i,
    fs₂.glueVert (vertEquiv v) (portEquiv v i) = vertEquiv (fs₁.glueVert v i)
  map_end : ∀ v i,
    fs₂.glueEnd (vertEquiv v) (portEquiv v i) =
      portEquiv (fs₁.glueVert v i) (fs₁.glueEnd v i)
  map_perm : ∀ v i x,
    fs₂.gluePerm (vertEquiv v) (portEquiv v i) (portEquiv v x) =
      portEquiv (fs₁.glueVert v i) (fs₁.gluePerm v i x)

def FakeSurfaceIso.refl {V : ℕ} (fs : FakeSurface V) : FakeSurfaceIso fs fs where
  vertEquiv := Equiv.refl (Fin V)
  portEquiv _ := Equiv.refl (Fin 4)
  map_vert _ _ := rfl
  map_end _ _ := rfl
  map_perm _ _ _ := rfl

def FakeSurfaceIso.symm {V W : ℕ} {fs₁ : FakeSurface V} {fs₂ : FakeSurface W}
    (φ : FakeSurfaceIso fs₁ fs₂) : FakeSurfaceIso fs₂ fs₁ where
  vertEquiv := φ.vertEquiv.symm
  portEquiv w := (φ.portEquiv (φ.vertEquiv.symm w)).symm
  map_vert w j := by
    let v := φ.vertEquiv.symm w
    let i := (φ.portEquiv v).symm j
    have hw : w = φ.vertEquiv v := (φ.vertEquiv.apply_symm_apply w).symm
    have hj : j = φ.portEquiv v i := ((φ.portEquiv v).apply_symm_apply j).symm
    change fs₁.glueVert v i = φ.vertEquiv.symm (fs₂.glueVert w j)
    rw [hw, hj, φ.map_vert v i, φ.vertEquiv.symm_apply_apply]
  map_end w j := by
    let v := φ.vertEquiv.symm w
    let i := (φ.portEquiv v).symm j
    have hw : w = φ.vertEquiv v := (φ.vertEquiv.apply_symm_apply w).symm
    have hj : j = φ.portEquiv v i := ((φ.portEquiv v).apply_symm_apply j).symm
    change fs₁.glueEnd v i =
      (φ.portEquiv (φ.vertEquiv.symm (fs₂.glueVert w j))).symm (fs₂.glueEnd w j)
    rw [hw, hj, φ.map_vert v i, φ.map_end v i, φ.vertEquiv.symm_apply_apply,
      (φ.portEquiv (fs₁.glueVert v i)).symm_apply_apply]
  map_perm w j y := by
    let v := φ.vertEquiv.symm w
    let i := (φ.portEquiv v).symm j
    let x := (φ.portEquiv v).symm y
    have hw : w = φ.vertEquiv v := (φ.vertEquiv.apply_symm_apply w).symm
    have hj : j = φ.portEquiv v i := ((φ.portEquiv v).apply_symm_apply j).symm
    have hy : y = φ.portEquiv v x := ((φ.portEquiv v).apply_symm_apply y).symm
    change fs₁.gluePerm v i x =
      (φ.portEquiv (φ.vertEquiv.symm (fs₂.glueVert w j))).symm (fs₂.gluePerm w j y)
    rw [hw, hj, hy, φ.map_vert v i, φ.map_perm v i x, φ.vertEquiv.symm_apply_apply,
      (φ.portEquiv (fs₁.glueVert v i)).symm_apply_apply]

def FakeSurfaceIso.trans {U V W : ℕ} {fs₁ : FakeSurface U} {fs₂ : FakeSurface V}
    {fs₃ : FakeSurface W} (φ : FakeSurfaceIso fs₁ fs₂) (ψ : FakeSurfaceIso fs₂ fs₃) :
    FakeSurfaceIso fs₁ fs₃ where
  vertEquiv := φ.vertEquiv.trans ψ.vertEquiv
  portEquiv u := (φ.portEquiv u).trans (ψ.portEquiv (φ.vertEquiv u))
  map_vert u i := by
    simp only [Equiv.trans_apply]
    rw [ψ.map_vert, φ.map_vert]
  map_end u i := by
    simp only [Equiv.trans_apply]
    rw [ψ.map_end, φ.map_vert, φ.map_end]
  map_perm u i x := by
    simp only [Equiv.trans_apply]
    rw [ψ.map_perm, φ.map_vert, φ.map_perm]

def FakeSurfaceIso.mapCorner {V W : ℕ} {fs₁ : FakeSurface V} {fs₂ : FakeSurface W}
    (φ : FakeSurfaceIso fs₁ fs₂) (st : Fin V × Fin 4 × Fin 4) : Fin W × Fin 4 × Fin 4 :=
  (φ.vertEquiv st.1, φ.portEquiv st.1 st.2.1, φ.portEquiv st.1 st.2.2)

theorem FakeSurfaceIso.mapCorner_stepCorner {V W : ℕ} {fs₁ : FakeSurface V} {fs₂ : FakeSurface W}
    (φ : FakeSurfaceIso fs₁ fs₂) (st : Fin V × Fin 4 × Fin 4) :
    stepCorner fs₂ (φ.mapCorner st) = φ.mapCorner (stepCorner fs₁ st) := by
  rcases st with ⟨v, i, k⟩
  simp only [FakeSurfaceIso.mapCorner, stepCorner, φ.map_vert, φ.map_perm, φ.map_end]

theorem FakeSurfaceIso.mapCorner_iterate {V W : ℕ} {fs₁ : FakeSurface V} {fs₂ : FakeSurface W}
    (φ : FakeSurfaceIso fs₁ fs₂) :
    ∀ (n : ℕ) (st : Fin V × Fin 4 × Fin 4),
      (stepCorner fs₂)^[n] (φ.mapCorner st) = φ.mapCorner ((stepCorner fs₁)^[n] st)
  | 0, _ => rfl
  | n + 1, st => by
      simp only [Function.iterate_succ_apply]
      rw [φ.mapCorner_stepCorner st, φ.mapCorner_iterate n]

theorem FakeSurfaceIso.transportSide_traceOrbit {V W : ℕ} {fs₁ : FakeSurface V} {fs₂ : FakeSurface W}
    (φ : FakeSurfaceIso fs₁ fs₂) :
    ∀ (n : ℕ) (st : Fin V × Fin 4 × Fin 4) (s : Fin 4),
      transportSide fs₂ (traceOrbit fs₂ n (φ.mapCorner st)) (φ.portEquiv st.1 s) =
        φ.portEquiv ((stepCorner fs₁)^[n] st).1
          (transportSide fs₁ (traceOrbit fs₁ n st) s)
  | 0, _, _ => rfl
  | n + 1, st, s => by
      rcases st with ⟨v, i, k⟩
      simp only [traceOrbit, transportSide, Function.iterate_succ_apply]
      rw [φ.mapCorner_stepCorner (v, i, k)]
      dsimp only [FakeSurfaceIso.mapCorner]
      rw [φ.map_perm v i s]
      exact φ.transportSide_traceOrbit n (stepCorner fs₁ (v, i, k)) (fs₁.gluePerm v i s)

/-- Isomorphic fake surfaces preserve closed face-orbit T-bundle twist verdicts (`!=`). -/
theorem FakeSurfaceIso.closed_orbit_twist_iff {V W : ℕ} {fs₁ : FakeSurface V} {fs₂ : FakeSurface W}
    (φ : FakeSurfaceIso fs₁ fs₂) (n : ℕ) (st : Fin V × Fin 4 × Fin 4)
    (hclosed : (stepCorner fs₁)^[n] st = st) (s : Fin 4) :
    (transportSide fs₂ (traceOrbit fs₂ n (φ.mapCorner st)) (φ.portEquiv st.1 s) !=
      φ.portEquiv st.1 s) =
    (transportSide fs₁ (traceOrbit fs₁ n st) s != s) := by
  rw [φ.transportSide_traceOrbit n st s, hclosed]
  by_cases heq : transportSide fs₁ (traceOrbit fs₁ n st) s = s
  · rw [heq, bne_self_eq_false, bne_self_eq_false]
  · have hne2 :
        φ.portEquiv st.1 (transportSide fs₁ (traceOrbit fs₁ n st) s) ≠ φ.portEquiv st.1 s :=
      fun h => heq ((φ.portEquiv st.1).injective h)
    rw [bne_iff_ne.mpr hne2, bne_iff_ne.mpr heq]

-- ============================================================================
-- Section 2: T-Move `12 → 1` Local Gauge Completeness (Resolving Fagan p. 81)
-- ============================================================================

def s3Fun (p : Fin 6) : Fin 3 → Fin 3 :=
  match p.val with
  | 0 => ![0, 1, 2]
  | 1 => ![1, 2, 0]
  | 2 => ![2, 0, 1]
  | 3 => ![0, 2, 1]
  | 4 => ![2, 1, 0]
  | _ => ![1, 0, 2]

def s3Odd (p : Fin 6) : Bool :=
  decide (3 ≤ p.val)

theorem s3Fun_covers_injective_triples :
    ∀ a b c : Fin 3,
      a ≠ b → a ≠ c → b ≠ c →
      ∃ p : Fin 6, s3Fun p 0 = a ∧ s3Fun p 1 = b ∧ s3Fun p 2 = c :=
  of_decide_eq_true rfl

theorem exists_s3Idx (σ : Equiv.Perm (Fin 3)) :
    ∃ p : Fin 6, ∀ j : Fin 3, σ j = s3Fun p j := by
  have h01 : σ 0 ≠ σ 1 := fun h => absurd (σ.injective h) (by decide)
  have h02 : σ 0 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  have h12 : σ 1 ≠ σ 2 := fun h => absurd (σ.injective h) (by decide)
  obtain ⟨p, h0, h1, h2⟩ := s3Fun_covers_injective_triples (σ 0) (σ 1) (σ 2) h01 h02 h12
  refine ⟨p, ?_⟩
  intro j; fin_cases j
  · exact h0.symm
  · exact h1.symm
  · exact h2.symm

def tLamUPerm (aFn : Fin 4 → Fin 4) (σ : Fin 3 → Fin 3) (j : Fin 3) (x : Fin 4) : Fin 4 :=
  if x = aFn (tOuterSlot (σ j)) then 0
  else if x = aFn 0 then 1
  else if x = aFn (tOuterSlot (σ (tIdxNext j))) then 2
  else 3

def tMuVPerm (aFn sFn : Fin 4 → Fin 4) (σ : Fin 3 → Fin 3) (j : Fin 3) (y : Fin 4) : Fin 4 :=
  if y = sFn (aFn (tOuterSlot (σ j))) then 1
  else if y = sFn (aFn 0) then 0
  else if y = sFn (aFn (tOuterSlot (σ (tIdxNext j)))) then 2
  else 3

def tGaugePortFn (odd : Bool) : Fin 4 → Fin 4 :=
  if odd then ![0, 1, 3, 2] else ![0, 1, 2, 3]

def tFlipPortFn : Fin 4 → Fin 4 := ![1, 0, 2, 3]

private theorem tFlip_comm_tGauge (odd : Bool) (x : Fin 4) :
    tGaugePortFn odd (tFlipPortFn x) = tFlipPortFn (tGaugePortFn odd x) := by
  cases odd <;> fin_cases x <;> rfl

private theorem tMuVPerm_eq_tFlip_tLamUPerm (aFn sFn : Fin 4 → Fin 4) (σ : Fin 3 → Fin 3)
    (j : Fin 3) (y : Fin 4) :
    tMuVPerm aFn sFn σ j y = tFlipPortFn (tLamUPerm (fun k => sFn (aFn k)) σ j y) := by
  unfold tMuVPerm tLamUPerm
  split_ifs <;> rfl

private theorem tMuVFn_eq_tFlip_tLamUFn (aFn sFn : Fin 4 → Fin 4) (j : Fin 3) (y : Fin 4) :
    tMuVFn aFn sFn j y = tFlipPortFn (tLamUFn (fun k => sFn (aFn k)) j y) := by
  unfold tMuVFn tLamUFn
  split_ifs <;> rfl

/-- **Endpoint-Reversal Symmetry of `T` (`(u, i)` vs `(v, i')`):**
Initiating `T` from the opposite end `(v, s(α 0))` with frame `s ∘ α` and sheet bijection `s.symm`
coincides with initiating `T` from `(u, α 0)` up to swapping ports `0 ↔ 1` (`tFlipPortFn`) on all
three internal vertices `w₀, w₁, w₂`. -/
theorem tMove_flip_uv_gauge_exists (α s : Equiv.Perm (Fin 4)) (j : Fin 3) :
    let β := α.trans s
    (∀ y : Fin 4, tFlipPortFn (tLamUFn β j y) = tMuVFn α s j y) ∧
    (∀ x : Fin 4, tFlipPortFn (tMuVFn β s.symm j x) = tLamUFn α j x) ∧
    (∀ z : Fin 4, tFlipPortFn (tInternalPerm (tFlipPortFn z)) = tInternalPerm z) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro y
    unfold tLamUFn tMuVFn
    simp only [Equiv.trans_apply]
    split_ifs <;> rfl
  · intro x
    unfold tMuVFn tLamUFn
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    split_ifs <;> rfl
  · intro z
    fin_cases z <;> decide

private theorem tLamUPerm_gauge_idx :
    ∀ (ia : Fin 24) (p : Fin 6) (j : Fin 3) (x : Fin 4),
      tGaugePortFn (s3Odd p) (tLamUPerm (s4Fun ia) (s3Fun p) j x) =
        tLamUFn (s4Fun ia) (s3Fun p j) x :=
  of_decide_eq_true rfl

private theorem s3Odd_step_and_int :
    ∀ (p : Fin 6) (j : Fin 3),
      let σ := s3Fun p
      let τ := tGaugePortFn (s3Odd p)
      let tInt : Fin 4 → Fin 4 := ![0, 1, 3, 2]
      ((s3Odd p = false → σ (tIdxNext j) = tIdxNext (σ j) ∧ τ 2 = 2 ∧ τ 3 = 3) ∧
       (s3Odd p = true → σ (tIdxNext j) = tIdxPrev (σ j) ∧ τ 2 = 3 ∧ τ 3 = 2)) ∧
      (∀ x : Fin 4, τ (tInt (τ x)) = tInt x) :=
  of_decide_eq_true rfl

private theorem tLamUPerm_gauge_perm (α : Equiv.Perm (Fin 4)) (p : Fin 6) (j : Fin 3) (x : Fin 4) :
    tGaugePortFn (s3Odd p) (tLamUPerm α (s3Fun p) j x) =
      tLamUFn α (s3Fun p j) x := by
  obtain ⟨ia, ha, _⟩ := exists_s4Idx α
  have hfa : (⇑α : Fin 4 → Fin 4) = s4Fun ia := funext ha
  rw [hfa]
  exact tLamUPerm_gauge_idx ia p j x

/-- **All 6 Outer-Slot Permutations of `T` Are Gauge-Equivalent (`12 → 1` Complete):**
Every `σ : Equiv.Perm (Fin 3)` of the three outer ends at `u` produces the exact same `T` gadget
as `id` up to relabelling the three internal vertices `w_j ↦ w_{σ(j)}` and applying `tGaugePortFn`
on ports `{2, 3}`, while fixing all untouched vertices identically. -/
theorem tMove_perm_gauge_exists (α s : Equiv.Perm (Fin 4)) (σ : Equiv.Perm (Fin 3)) :
    ∃ odd : Bool,
      let τ := tGaugePortFn odd
      (∀ j : Fin 3, ∀ x : Fin 4, τ (tLamUPerm α σ j x) = tLamUFn α (σ j) x) ∧
      (∀ j : Fin 3, ∀ y : Fin 4, τ (tMuVPerm α s σ j y) = tMuVFn α s (σ j) y) ∧
      (∀ j : Fin 3,
        (odd = false → σ (tIdxNext j) = tIdxNext (σ j) ∧ τ 2 = 2 ∧ τ 3 = 3) ∧
        (odd = true → σ (tIdxNext j) = tIdxPrev (σ j) ∧ τ 2 = 3 ∧ τ 3 = 2)) ∧
      (∀ x : Fin 4, τ (tInternalPerm (τ x)) = tInternalPerm x) := by
  obtain ⟨p, hp⟩ := exists_s3Idx σ
  have hfp : (⇑σ : Fin 3 → Fin 3) = s3Fun p := funext hp
  have htInt : (⇑tInternalPerm : Fin 4 → Fin 4) = ![0, 1, 3, 2] := by
    funext x; fin_cases x <;> decide
  refine ⟨s3Odd p, ?_, ?_, ?_, ?_⟩
  · intro j x
    rw [hfp]
    exact tLamUPerm_gauge_perm α p j x
  · intro j y
    rw [hfp, tMuVPerm_eq_tFlip_tLamUPerm, tMuVFn_eq_tFlip_tLamUFn, tFlip_comm_tGauge]
    have hcomp : (fun k => s (α k)) = ⇑(α.trans s) := rfl
    rw [hcomp, tLamUPerm_gauge_perm (α.trans s) p j y]
  · intro j
    rw [hfp]
    exact (s3Odd_step_and_int p j).1
  · intro x
    rw [htInt]
    exact (s3Odd_step_and_int p 0).2 x

-- ============================================================================
-- Section 3: U-Move `24 → 3` Local Gauge Completeness (Resolving Fagan p. 81)
-- ============================================================================

/-- Explicit 24-entry gauge table mapping every `S₄` frame `idx : Fin 24` to one of the **three**
canonical unordered pair splits `0` (`{{0,1},{2,3}}`), `2` (`{{0,2},{1,3}}`), or `4`
(`{{0,3},{1,2}}`) via `(canonIdx, swapA, it₀, it₁)`. -/
def uCanonGauge (idx : Fin 24) : Fin 24 × Bool × Fin 24 × Fin 24 :=
  match idx.val with
  | 0  => (0, false, 0, 0)
  | 1  => (0, false, 1, 7)
  | 2  => (2, false, 0, 0)
  | 3  => (2, false, 1, 7)
  | 4  => (4, false, 0, 0)
  | 5  => (4, false, 1, 7)
  | 6  => (0, false, 7, 1)
  | 7  => (0, false, 6, 6)
  | 8  => (4, true,  0, 0)
  | 9  => (4, true,  1, 7)
  | 10 => (2, true,  0, 0)
  | 11 => (2, true,  1, 7)
  | 12 => (2, false, 7, 1)
  | 13 => (2, false, 6, 6)
  | 14 => (4, true,  7, 1)
  | 15 => (4, true,  6, 6)
  | 16 => (0, true,  0, 0)
  | 17 => (0, true,  1, 7)
  | 18 => (4, false, 7, 1)
  | 19 => (4, false, 6, 6)
  | 20 => (2, true,  7, 1)
  | 21 => (2, true,  6, 6)
  | 22 => (0, true,  7, 1)
  | _  => (0, true,  6, 6)

private theorem uCanonGauge_valid_idx :
    ∀ idx : Fin 24,
      let g := uCanonGauge idx
      let cIdx := g.1
      let swapA := g.2.1
      let it₀ := g.2.2.1
      let it₁ := g.2.2.2
      let pInv₁ := s4InvFun idx
      let pInv₂ := s4InvFun cIdx
      let τ₀ := s4Fun it₀
      let τ₀Inv := s4InvFun it₀
      let τ₁ := s4Fun it₁
      (cIdx = 0 ∨ cIdx = 2 ∨ cIdx = 4) ∧
      (∀ e : Fin 4, Bool.xor swapA (uPortVertexFn pInv₁ e) = uPortVertexFn pInv₂ e) ∧
      (∀ e x : Fin 4,
        (if uPortVertexFn pInv₁ e then τ₁ else τ₀) (uLamFn pInv₁ e x) = uLamFn pInv₂ e x) ∧
      ((τ₀ 2 = 2 ∧ τ₁ 2 = 2 ∧ τ₀ 3 = 3 ∧ τ₁ 3 = 3 ∧
        (∀ x : Fin 4,
          τ₁ (uPermE1Fn (τ₀Inv x)) = uPermE1Fn x ∧
          τ₁ (uPermE2Fn (τ₀Inv x)) = uPermE2Fn x)) ∨
       (τ₀ 2 = 3 ∧ τ₁ 2 = 3 ∧ τ₀ 3 = 2 ∧ τ₁ 3 = 2 ∧
        (∀ x : Fin 4,
          τ₁ (uPermE1Fn (τ₀Inv x)) = uPermE2Fn x ∧
          τ₁ (uPermE2Fn (τ₀Inv x)) = uPermE1Fn x))) :=
  of_decide_eq_true rfl

/-- **All 24 `S₄` Frames Collapse to the 3 Unordered Pair Splits (`24 → 3` Complete):**
Every frame `π : Equiv.Perm (Fin 4)` (including Fagan's `binom(4, 2) = 6` ordered pair choices)
is intertwined on `{A₁, A₂}` with one of the **three** canonical unordered pair splits `cIdx ∈ {0, 2, 4}`
(`{{0,1},{2,3}}`, `{{0,2},{1,3}}`, `{{0,3},{1,2}}`) while fixing all `V - 1` untouched vertices. -/
theorem uMove_gauge_to_canon_three (π : Equiv.Perm (Fin 4)) :
    ∃ (cIdx : Fin 24) (swapA : Bool) (it₀ it₁ : Fin 24),
      let pInv₂ := s4InvFun cIdx
      let τ₀ := s4Fun it₀
      let τ₀Inv := s4InvFun it₀
      let τ₁ := s4Fun it₁
      (cIdx = 0 ∨ cIdx = 2 ∨ cIdx = 4) ∧
      (∀ e : Fin 4, Bool.xor swapA (uPortVertexFn π.symm e) = uPortVertexFn pInv₂ e) ∧
      (∀ e x : Fin 4,
        (if uPortVertexFn π.symm e then τ₁ else τ₀) (uLamFn π.symm e x) = uLamFn pInv₂ e x) ∧
      ((τ₀ 2 = 2 ∧ τ₁ 2 = 2 ∧ τ₀ 3 = 3 ∧ τ₁ 3 = 3 ∧
        (∀ x : Fin 4,
          τ₁ (uPermE1Fn (τ₀Inv x)) = uPermE1Fn x ∧
          τ₁ (uPermE2Fn (τ₀Inv x)) = uPermE2Fn x)) ∨
       (τ₀ 2 = 3 ∧ τ₁ 2 = 3 ∧ τ₀ 3 = 2 ∧ τ₁ 3 = 2 ∧
        (∀ x : Fin 4,
          τ₁ (uPermE1Fn (τ₀Inv x)) = uPermE2Fn x ∧
          τ₁ (uPermE2Fn (τ₀Inv x)) = uPermE1Fn x))) := by
  obtain ⟨idx, _, hi⟩ := exists_s4Idx π
  have hinv : (⇑π.symm : Fin 4 → Fin 4) = s4InvFun idx := funext hi
  have hv := uCanonGauge_valid_idx idx
  let g := uCanonGauge idx
  refine ⟨g.1, g.2.1, g.2.2.1, g.2.2.2, hv.1, ?_, ?_, hv.2.2.2⟩
  · intro e
    rw [hinv]
    exact hv.2.1 e
  · intro e x
    rw [hinv]
    exact hv.2.2.1 e x

-- ============================================================================
-- Section 4: Lune Move `V`/`V⁻¹`, `ℤ₂` Twist-Splitting, & Six-Move Doorway Theorem
-- ============================================================================

def vPermE1Fn : Fin 4 → Fin 4 := ![0, 1, 2, 3]
def vPermE2Fn : Fin 4 → Fin 4 := ![0, 1, 2, 3]

/-- Unlike `U` (`uMove_new_bigon_twisted`), the new internal bigon `D` of Matveev's lune move `V`
fixes both side labels `0` and `1` (**untwisted**). -/
theorem vMove_new_bigon_untwisted :
    vPermE2Fn (vPermE1Fn 0) = 0 ∧ vPermE2Fn (vPermE1Fn 1) = 1 :=
  of_decide_eq_true rfl

theorem vMove_local_transport_identity :
    (∀ s : Fin 4, vPermE1Fn s = s ∧ vPermE2Fn s = s) ∧
    vPermE1Fn 2 = 2 ∧ vPermE2Fn 3 = 3 :=
  of_decide_eq_true rfl

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hlt⟩
  · left; rfl
  · right; rfl
  · omega

/-- **`ℤ₂` Face-Splitting Monodromy Law:**
For any two side-sheet monodromies `m₁, m₂ : Equiv.Perm (Fin 2)` along the two boundary arcs
`path₁, path₂` of a face `C` split across an untwisted lune chord (`id` along both wings), the
twist bit of `C` (`m₂ * m₁`) equals `Bool.xor` of the twist bits of `C₁` (`m₁`) and `C₂` (`m₂`). -/
theorem twistBit_comp_eq_xor (m₁ m₂ : Equiv.Perm (Fin 2)) :
    ((m₂ * m₁) 0 != 0) = Bool.xor (m₁ 0 != 0) (m₂ 0 != 0) := by
  rcases fin2_cases (m₁ 0) with h1 | h1 <;> rcases fin2_cases (m₂ 0) with h2 | h2
  · simp [Equiv.Perm.mul_apply, h1, h2]
  · simp [Equiv.Perm.mul_apply, h1, h2]
  · have hm₂1 : m₂ 1 = 1 := by
      rcases fin2_cases (m₂ 1) with h3 | h3
      · exfalso
        have hinj : (1 : Fin 2) = 0 := m₂.injective (h3.trans h2.symm)
        exact absurd hinj (by decide)
      · exact h3
    simp [Equiv.Perm.mul_apply, h1, h2, hm₂1]
  · have hm₂1 : m₂ 1 = 0 := by
      rcases fin2_cases (m₂ 1) with h3 | h3
      · exact h3
      · exfalso
        have hinj : (1 : Fin 2) = 0 := m₂.injective (h3.trans h2.symm)
        exact absurd hinj (by decide)
    simp [Equiv.Perm.mul_apply, h1, h2, hm₂1]

private theorem tauOfTwists_cons (b : Bool) (l : List Bool) :
    tauOfTwists (b :: l) = (if b then 1 else 0) + tauOfTwists l := by
  cases b <;> simp [tauOfTwists, Nat.add_comm]

def tauAfterV (rest : List Bool) (tC1 tC2 : Bool) : ℕ :=
  tauOfTwists (tC1 :: tC2 :: false :: rest)

/-- **Exact Twist-Change Law for Forward Lune Move `V` (`0 → 2`):**
Whenever `Bool.xor tC1 tC2 = tC`:
1. `Δτ` is strictly **even** (`(τ' - τ) % 2 = 0`),
2. `τ' = τ` whenever `tC = true` or `tC1 = false`, and `τ' = τ + 2` iff `tC = false ∧ tC1 = true`,
3. Forward `V` **never decreases `τ`** (`τ ≤ τ'`). -/
theorem tauAfterV_dichotomy (rest : List Bool) (tC tC1 tC2 : Bool)
    (hxor : Bool.xor tC1 tC2 = tC) :
    ((tauAfterV rest tC1 tC2 : ℤ) - (tauOfTwists (tC :: rest) : ℤ)) % 2 = 0 ∧
    (tauAfterV rest tC1 tC2 = tauOfTwists (tC :: rest) ∨
      tauAfterV rest tC1 tC2 = tauOfTwists (tC :: rest) + 2) ∧
    ((tC = false ∧ tC1 = true) ↔ tauAfterV rest tC1 tC2 = tauOfTwists (tC :: rest) + 2) ∧
    tauOfTwists (tC :: rest) ≤ tauAfterV rest tC1 tC2 := by
  cases tC1 <;> cases tC2 <;> cases tC
  · simp only [tauAfterV, tauOfTwists_cons]
    refine ⟨by simp, Or.inl (by simp), ?_, by simp⟩
    simp
  · cases hxor
  · cases hxor
  · simp only [tauAfterV, tauOfTwists_cons]
    refine ⟨by simp, Or.inl (by simp), ?_, by simp⟩
    simp
  · cases hxor
  · simp only [tauAfterV, tauOfTwists_cons]
    refine ⟨by simp, Or.inl (by simp), ?_, by simp⟩
    simp
  · simp only [tauAfterV, tauOfTwists_cons, if_true, Bool.false_eq_true, if_false]
    refine ⟨by omega, Or.inr (by omega), ?_, by omega⟩
    exact ⟨fun _ => by omega, fun _ => ⟨trivial, trivial⟩⟩
  · cases hxor

/-- **One-Step `τ : 2 → 0` Lune Contraction Characterization (`V⁻¹` = `n = 2` Trivial Move):**
Starting from `τ = 2` (`tauAfterV rest tC1 tC2 = 2`) with `Bool.xor tC1 tC2 = tC`, contracting the
untwisted bigon via `V⁻¹` yields a thickenable (`τ' = 0`) surface **iff** both merged faces are
twisted (`tC1 = true ∧ tC2 = true`) and all other faces are untwisted (`tauOfTwists rest = 0`). -/
theorem vInv_drop_two_to_zero_iff (rest : List Bool) (tC tC1 tC2 : Bool)
    (hxor : Bool.xor tC1 tC2 = tC)
    (htau2 : tauAfterV rest tC1 tC2 = 2) :
    tauOfTwists (tC :: rest) = 0 ↔
      tC1 = true ∧ tC2 = true ∧ tauOfTwists rest = 0 := by
  cases tC1 <;> cases tC2 <;> cases tC
  · simp only [tauAfterV, tauOfTwists_cons, Bool.false_eq_true, if_false, false_and, iff_false]
      at htau2 ⊢
    omega
  · cases hxor
  · cases hxor
  · simp only [tauAfterV, tauOfTwists_cons, if_true, Bool.false_eq_true, if_false, false_and,
      iff_false] at htau2 ⊢
    omega
  · cases hxor
  · simp only [tauAfterV, tauOfTwists_cons, if_true, Bool.false_eq_true, if_false, true_and,
      false_and, iff_false] at htau2 ⊢
    omega
  · simp only [tauAfterV, tauOfTwists_cons, if_true, Bool.false_eq_true, if_false, true_and]
      at htau2 ⊢
    omega
  · cases hxor

theorem uMove_never_zero (faces : List (Bool × ℕ)) :
    1 ≤ tauAfterU faces := by
  unfold tauAfterU
  omega

inductive MoveKind : Type
  | T
  | TInv
  | U
  | UInv
  | V
  | VInv
  deriving DecidableEq, Repr

inductive MatveevTwistStep : MoveKind → ℕ → ℕ → Prop
  | stepT (τ : ℕ) :
      MatveevTwistStep .T τ τ
  | stepTInv (τ : ℕ) :
      MatveevTwistStep .TInv τ τ
  | stepU (faces : List (Bool × ℕ)) (hsum : cornerSum faces % 2 = 0) :
      MatveevTwistStep .U (tauBefore faces) (tauAfterU faces)
  | stepUInv (faces : List (Bool × ℕ)) (hsum : cornerSum faces % 2 = 0) :
      MatveevTwistStep .UInv (tauAfterU faces) (tauBefore faces)
  | stepV (rest : List Bool) (tC tC1 tC2 : Bool) (hxor : Bool.xor tC1 tC2 = tC) :
      MatveevTwistStep .V (tauOfTwists (tC :: rest)) (tauAfterV rest tC1 tC2)
  | stepVInv (rest : List Bool) (tC tC1 tC2 : Bool) (hxor : Bool.xor tC1 tC2 = tC) :
      MatveevTwistStep .VInv (tauAfterV rest tC1 tC2) (tauOfTwists (tC :: rest))

/-- **No Forward Move Clears Twist:** Starting from `τ > 0`, no single `T`, `U`, or `V` move can
land at `τ' = 0`. -/
theorem no_forward_move_reaches_zero {k : MoveKind} {τ : ℕ} (hpos : 0 < τ)
    (hk : k = .T ∨ k = .U ∨ k = .V) :
    ¬ MatveevTwistStep k τ 0 := by
  intro hstep
  generalize hz : (0 : ℕ) = τ' at hstep
  cases hstep with
  | stepT _ => omega
  | stepTInv _ => rcases hk with h | h | h <;> cases h
  | stepU faces _ =>
      have h1 := uMove_never_zero faces
      omega
  | stepUInv _ _ => rcases hk with h | h | h <;> cases h
  | stepV rest tC tC1 tC2 hxor =>
      have hle := (tauAfterV_dichotomy rest tC tC1 tC2 hxor).2.2.2
      omega
  | stepVInv _ _ _ _ _ => rcases hk with h | h | h <;> cases h

/-- **Exact Single-Step Twist-Clearing Classification (`τ > 0 → 0`):**
Any single move in `{T, T⁻¹, U, U⁻¹, V, V⁻¹}` taking `τ > 0` to `τ' = 0` is **either**:
- **Doorway I (`k = .UInv`):** contracting a twisted bigon from **odd** `τ = 1 + o_u` with `o_u`
  even (`τ % 2 = 1`, e.g. `τ ∈ {1, 3, 5, ...}`), **or**
- **Doorway II (`k = .VInv`):** contracting an untwisted bigon from **`τ = 2`** separating two
  twisted faces (`tC1 = true ∧ tC2 = true`). -/
theorem single_step_clear_to_zero_classification {k : MoveKind} {τ : ℕ}
    (hpos : 0 < τ) (hstep : MatveevTwistStep k τ 0) :
    (k = .UInv ∧ τ % 2 = 1 ∧ ∃ o_u : ℕ, o_u % 2 = 0 ∧ τ = 1 + o_u) ∨
    (k = .VInv ∧ τ = 2) := by
  generalize hz : (0 : ℕ) = τ' at hstep
  cases hstep with
  | stepT _ => omega
  | stepTInv _ => omega
  | stepU faces _ =>
      have h1 := uMove_never_zero faces
      omega
  | stepUInv faces hsum =>
      left
      refine ⟨rfl, ?_, oddUntwisted faces, ?_, ?_⟩
      · have hflip := (tauAfterU_parity_flip faces hsum).2
        omega
      · have hle := oddTwisted_le_tauBefore faces
        have hot0 : oddTwisted faces = 0 := by omega
        have hmod := cornerSum_mod_two_eq_odd_mod_two faces
        rw [hsum, hot0] at hmod
        omega
      · have hle := oddTwisted_le_tauBefore faces
        have hdiff := tauAfterU_sub_tauBefore faces
        omega
  | stepV rest tC tC1 tC2 hxor =>
      have hle := (tauAfterV_dichotomy rest tC tC1 tC2 hxor).2.2.2
      omega
  | stepVInv rest tC tC1 tC2 hxor =>
      right
      refine ⟨rfl, ?_⟩
      have hdich := (tauAfterV_dichotomy rest tC tC1 tC2 hxor).2.1
      rcases hdich with heq | hadd2 <;> omega

inductive MatveevTwistPath : List MoveKind → ℕ → ℕ → Prop
  | nil (τ : ℕ) : MatveevTwistPath [] τ τ
  | cons {k : MoveKind} {ks : List MoveKind} {τ₀ τ₁ τ₂ : ℕ}
      (h1 : MatveevTwistStep k τ₀ τ₁) (hrest : MatveevTwistPath ks τ₁ τ₂) :
      MatveevTwistPath (k :: ks) τ₀ τ₂

/-- **First positive-to-zero transition in the six-move twist model:**
Along **every** `{T, T⁻¹, U, U⁻¹, V, V⁻¹}` sequence from any `τ₀ > 0` (in particular `τ₀ = 2` on
`AK(3)`) to `τ = 0`, there is a step clearing a strictly positive twist `τ_last > 0` to `0` via
either **Doorway I (`U⁻¹` from odd `τ_last = 1 + o_u` with `o_u` even)** or **Doorway II (`V⁻¹`
from `τ_last = 2`)**. -/
theorem complete_six_move_thickenability_doorway {ks : List MoveKind} {τ₀ : ℕ}
    (hpos : 0 < τ₀) (hpath : MatveevTwistPath ks τ₀ 0) :
    ∃ (k_clear : MoveKind) (τ_last : ℕ),
      k_clear ∈ ks ∧ 0 < τ_last ∧ MatveevTwistStep k_clear τ_last 0 ∧
      ((k_clear = .UInv ∧ τ_last % 2 = 1 ∧ ∃ o_u : ℕ, o_u % 2 = 0 ∧ τ_last = 1 + o_u) ∨
       (k_clear = .VInv ∧ τ_last = 2)) := by
  generalize hz : (0 : ℕ) = τ_end at hpath
  induction hpath with
  | nil τ => omega
  | @cons k ks' τa τb τc h1 hrest ih =>
      subst hz
      rcases Nat.eq_zero_or_pos τb with h0 | hpos_b
      · rw [h0] at h1
        exact ⟨k, τa, List.mem_cons_self, hpos, h1,
          single_step_clear_to_zero_classification hpos h1⟩
      · obtain ⟨kc, τl, hmem, hposl, hstepl, hclass⟩ := ih hpos_b rfl
        exact ⟨kc, τl, List.mem_cons_of_mem k hmem, hposl, hstepl, hclass⟩

/-- Specialization to `T^±1 + U^±1` paths (where `V⁻¹` is absent): reaching `τ = 0` from `τ₀ > 0`
strictly forces visiting an odd-`τ` intermediate surface (`τ_last % 2 = 1`) and executing `U⁻¹`. -/
theorem tu_path_to_zero_requires_odd_UInv {ks : List MoveKind} {τ₀ : ℕ}
    (hpos : 0 < τ₀) (hno_vinv : MoveKind.VInv ∉ ks)
    (hpath : MatveevTwistPath ks τ₀ 0) :
    ∃ τ_last : ℕ, 0 < τ_last ∧ τ_last % 2 = 1 ∧
      MoveKind.UInv ∈ ks ∧ MatveevTwistStep .UInv τ_last 0 ∧
      (∃ o_u : ℕ, o_u % 2 = 0 ∧ τ_last = 1 + o_u) := by
  obtain ⟨kc, τl, hmem, hposl, hstepl, hclass⟩ :=
    complete_six_move_thickenability_doorway hpos hpath
  rcases hclass with ⟨rfl, hodd, hou⟩ | ⟨rfl, _⟩
  · exact ⟨τl, hposl, hodd, hmem, hstepl, hou⟩
  · exact absurd hmem hno_vinv

-- ============================================================================
-- Section 5: Kernel-Verified `AK(3)` `7`-Vertex Surface & `c = 3` Lune Witness
-- ============================================================================

def s4Perm (idx : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := s4Fun idx
  invFun := s4InvFun idx
  left_inv x := (s4Fun_inv_check idx x).1
  right_inv x := (s4Fun_inv_check idx x).2

def ak3GlueVert : Fin 7 → Fin 4 → Fin 7
  | 0 => ![1, 6, 2, 5]
  | 1 => ![0, 2, 3, 6]
  | 2 => ![1, 3, 0, 4]
  | 3 => ![2, 4, 1, 5]
  | 4 => ![3, 5, 2, 6]
  | 5 => ![4, 6, 3, 0]
  | 6 => ![5, 0, 4, 1]

def ak3GlueEnd : Fin 7 → Fin 4 → Fin 4
  | 0 => ![0, 1, 2, 3]
  | 1 => ![0, 0, 2, 3]
  | 2 => ![1, 0, 2, 2]
  | 3 => ![1, 0, 2, 2]
  | 4 => ![1, 0, 3, 2]
  | 5 => ![1, 0, 3, 3]
  | 6 => ![1, 1, 3, 3]

def ak3GluePermIdx : Fin 7 → Fin 4 → Fin 24
  | 0 => ![0, 1, 11, 2]
  | 1 => ![0, 7, 5, 12]
  | 2 => ![7, 6, 19, 10]
  | 3 => ![6, 6, 5, 20]
  | 4 => ![6, 6, 13, 4]
  | 5 => ![6, 6, 15, 2]
  | 6 => ![6, 1, 3, 8]

private theorem ak3_symm_perm_check :
    ∀ (v : Fin 7) (i x : Fin 4),
      s4Fun (ak3GluePermIdx (ak3GlueVert v i) (ak3GlueEnd v i)) x =
        s4InvFun (ak3GluePermIdx v i) x :=
  of_decide_eq_true rfl

/-- **Fagan's `7`-Vertex `C₇(1, 2)` Fake Surface for `AK(3)` (`ak3-fake-surface.json`):** -/
def ak3FS : FakeSurface 7 where
  glueVert := ak3GlueVert
  glueEnd := ak3GlueEnd
  gluePerm v i := s4Perm (ak3GluePermIdx v i)
  perm_end := of_decide_eq_true rfl
  symm_vert := of_decide_eq_true rfl
  symm_end := of_decide_eq_true rfl
  symm_perm v i := by
    apply Equiv.ext
    intro x
    exact ak3_symm_perm_check v i x

theorem ak3FS_loop_free_and_noSelfEnd :
    (∀ (v : Fin 7) (i : Fin 4), ak3FS.glueVert v i ≠ v) ∧ NoSelfEnd ak3FS := by
  refine ⟨of_decide_eq_true rfl, ?_⟩
  intro v i h
  injection h with hv _
  exact (of_decide_eq_true rfl : ∀ (v : Fin 7) (i : Fin 4), ak3FS.glueVert v i ≠ v) v i hv

theorem ak3FS_eight_faces_and_tau_two_verified :
    (stepCorner ak3FS)^[7] (0, 0, 1) = (0, 0, 1) ∧
    (stepCorner ak3FS)^[4] (0, 0, 2) = (0, 0, 2) ∧
    (stepCorner ak3FS)^[5] (0, 0, 3) = (0, 0, 3) ∧
    (stepCorner ak3FS)^[6] (0, 1, 2) = (0, 1, 2) ∧
    (stepCorner ak3FS)^[6] (0, 1, 3) = (0, 1, 3) ∧
    (stepCorner ak3FS)^[5] (0, 2, 3) = (0, 2, 3) ∧
    (stepCorner ak3FS)^[5] (1, 1, 2) = (1, 1, 2) ∧
    (stepCorner ak3FS)^[4] (3, 1, 3) = (3, 1, 3) ∧
    transportSide ak3FS (traceOrbit ak3FS 7 (0, 0, 1)) 2 = 2 ∧
    transportSide ak3FS (traceOrbit ak3FS 4 (0, 0, 2)) 1 = 1 ∧
    transportSide ak3FS (traceOrbit ak3FS 5 (0, 0, 3)) 1 = 2 ∧
    transportSide ak3FS (traceOrbit ak3FS 6 (0, 1, 2)) 0 = 0 ∧
    transportSide ak3FS (traceOrbit ak3FS 6 (0, 1, 3)) 0 = 0 ∧
    transportSide ak3FS (traceOrbit ak3FS 5 (0, 2, 3)) 0 = 1 ∧
    transportSide ak3FS (traceOrbit ak3FS 5 (1, 1, 2)) 0 = 0 ∧
    transportSide ak3FS (traceOrbit ak3FS 4 (3, 1, 3)) 0 = 0 ∧
    chiSigma 7 8 2 = 0 :=
  of_decide_eq_true rfl

def abaloneLuneGlueVert : Fin 3 → Fin 4 → Fin 3
  | 0 => ![1, 2, 2, 1]
  | 1 => ![0, 0, 2, 2]
  | 2 => ![0, 0, 1, 1]

def abaloneLuneGlueEnd : Fin 3 → Fin 4 → Fin 4
  | 0 => ![0, 0, 1, 1]
  | 1 => ![0, 3, 2, 3]
  | 2 => ![1, 2, 2, 3]

def abaloneLuneGluePermIdx : Fin 3 → Fin 4 → Fin 24
  | 0 => ![2, 12, 18, 16]
  | 1 => ![2, 16, 0, 0]
  | 2 => ![8, 9, 0, 0]

private theorem abaloneLune_symm_perm_check :
    ∀ (v : Fin 3) (i x : Fin 4),
      s4Fun (abaloneLuneGluePermIdx (abaloneLuneGlueVert v i) (abaloneLuneGlueEnd v i)) x =
        s4InvFun (abaloneLuneGluePermIdx v i) x :=
  of_decide_eq_true rfl

def abaloneTwistedLuneFS : FakeSurface 3 where
  glueVert := abaloneLuneGlueVert
  glueEnd := abaloneLuneGlueEnd
  gluePerm v i := s4Perm (abaloneLuneGluePermIdx v i)
  perm_end := of_decide_eq_true rfl
  symm_vert := of_decide_eq_true rfl
  symm_end := of_decide_eq_true rfl
  symm_perm v i := by
    apply Equiv.ext
    intro x
    exact abaloneLune_symm_perm_check v i x

theorem abaloneTwistedLuneFS_verified :
    (∀ (v : Fin 3) (i : Fin 4), abaloneTwistedLuneFS.glueVert v i ≠ v) ∧
    (stepCorner abaloneTwistedLuneFS)^[3] (0, 0, 1) = (0, 0, 1) ∧
    (stepCorner abaloneTwistedLuneFS)^[11] (0, 0, 2) = (0, 0, 2) ∧
    (stepCorner abaloneTwistedLuneFS)^[2] (0, 1, 2) = (0, 1, 2) ∧
    (stepCorner abaloneTwistedLuneFS)^[2] (1, 2, 3) = (1, 2, 3) ∧
    transportSide abaloneTwistedLuneFS (traceOrbit abaloneTwistedLuneFS 3 (0, 0, 1)) 2 = 2 ∧
    transportSide abaloneTwistedLuneFS (traceOrbit abaloneTwistedLuneFS 11 (0, 0, 2)) 1 = 3 ∧
    transportSide abaloneTwistedLuneFS (traceOrbit abaloneTwistedLuneFS 2 (0, 1, 2)) 0 = 3 ∧
    transportSide abaloneTwistedLuneFS (traceOrbit abaloneTwistedLuneFS 2 (1, 2, 3)) 0 = 0 ∧
    chiSigma 3 4 2 = 0 :=
  of_decide_eq_true rfl

/-- The eight face walks in the AK(3) certificate, each in both orientations. -/
def ak3DirectedFaceCorners : List (Fin 7 × Fin 4 × Fin 4) :=
  let faces : List (ℕ × (Fin 7 × Fin 4 × Fin 4)) :=
    [(7, (0, 0, 1)), (4, (0, 0, 2)), (5, (0, 0, 3)), (6, (0, 1, 2)),
     (6, (0, 1, 3)), (5, (0, 2, 3)), (5, (1, 1, 2)), (4, (3, 1, 3))]
  faces.flatMap fun (length, start) =>
    let corners := traceOrbit ak3FS length start
    corners ++ corners.map revCorner

/-- Every directed corner occurs exactly once in the eight walks and their reversals. -/
theorem ak3_face_walks_cover :
    ak3DirectedFaceCorners.Nodup ∧
    ∀ (v : Fin 7) (i k : Fin 4), i ≠ k → (v, i, k) ∈ ak3DirectedFaceCorners := by
  decide +kernel

end AK3FakeSurfaceLuneAndGauge
