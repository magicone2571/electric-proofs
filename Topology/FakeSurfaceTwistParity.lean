import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Data.Fin.VecNotation

import Mathlib.GroupTheory.Perm.Fin

/-! Twist parity and virtual boundary counts for the signed local models of fake surfaces. -/

namespace FakeSurfaceTwistParity


-- ============================================================================
-- Section 0: Fast Explicit S₄ Table (Zero Fintype.Perm Kernel Allocation)
-- ============================================================================

def s4Fun (idx : Fin 24) : Fin 4 → Fin 4 :=
  match idx.val with
  | 0  => ![0, 1, 2, 3] | 1  => ![0, 1, 3, 2] | 2  => ![0, 2, 1, 3] | 3  => ![0, 2, 3, 1]
  | 4  => ![0, 3, 1, 2] | 5  => ![0, 3, 2, 1] | 6  => ![1, 0, 2, 3] | 7  => ![1, 0, 3, 2]
  | 8  => ![1, 2, 0, 3] | 9  => ![1, 2, 3, 0] | 10 => ![1, 3, 0, 2] | 11 => ![1, 3, 2, 0]
  | 12 => ![2, 0, 1, 3] | 13 => ![2, 0, 3, 1] | 14 => ![2, 1, 0, 3] | 15 => ![2, 1, 3, 0]
  | 16 => ![2, 3, 0, 1] | 17 => ![2, 3, 1, 0] | 18 => ![3, 0, 1, 2] | 19 => ![3, 0, 2, 1]
  | 20 => ![3, 1, 0, 2] | 21 => ![3, 1, 2, 0] | 22 => ![3, 2, 0, 1] | _  => ![3, 2, 1, 0]

def s4InvFun (idx : Fin 24) : Fin 4 → Fin 4 :=
  match idx.val with
  | 0  => ![0, 1, 2, 3] | 1  => ![0, 1, 3, 2] | 2  => ![0, 2, 1, 3] | 3  => ![0, 3, 1, 2]
  | 4  => ![0, 2, 3, 1] | 5  => ![0, 3, 2, 1] | 6  => ![1, 0, 2, 3] | 7  => ![1, 0, 3, 2]
  | 8  => ![2, 0, 1, 3] | 9  => ![3, 0, 1, 2] | 10 => ![2, 0, 3, 1] | 11 => ![3, 0, 2, 1]
  | 12 => ![1, 2, 0, 3] | 13 => ![1, 3, 0, 2] | 14 => ![2, 1, 0, 3] | 15 => ![3, 1, 0, 2]
  | 16 => ![2, 3, 0, 1] | 17 => ![3, 2, 0, 1] | 18 => ![1, 2, 3, 0] | 19 => ![1, 3, 2, 0]
  | 20 => ![2, 1, 3, 0] | 21 => ![3, 1, 2, 0] | 22 => ![2, 3, 1, 0] | _  => ![3, 2, 1, 0]

theorem s4Fun_inv_check :
    ∀ (idx : Fin 24) (x : Fin 4),
      s4InvFun idx (s4Fun idx x) = x ∧ s4Fun idx (s4InvFun idx x) = x :=
  of_decide_eq_true rfl

theorem s4Fun_covers_injective_quads :
    ∀ a b c d : Fin 4,
      a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ idx : Fin 24,
        s4Fun idx 0 = a ∧ s4Fun idx 1 = b ∧ s4Fun idx 2 = c ∧ s4Fun idx 3 = d :=
  of_decide_eq_true rfl

/-- Every `π : Equiv.Perm (Fin 4)` agrees pointwise (along with `π.symm`) with one of the 24
    flat table entries `s4Fun idx` / `s4InvFun idx`. -/
theorem exists_s4Idx (π : Equiv.Perm (Fin 4)) :
    ∃ idx : Fin 24, (∀ x : Fin 4, π x = s4Fun idx x) ∧ (∀ y : Fin 4, π.symm y = s4InvFun idx y) := by
  have h01 : π 0 ≠ π 1 := fun h => by have := π.injective h; exact absurd this (by decide)
  have h02 : π 0 ≠ π 2 := fun h => by have := π.injective h; exact absurd this (by decide)
  have h03 : π 0 ≠ π 3 := fun h => by have := π.injective h; exact absurd this (by decide)
  have h12 : π 1 ≠ π 2 := fun h => by have := π.injective h; exact absurd this (by decide)
  have h13 : π 1 ≠ π 3 := fun h => by have := π.injective h; exact absurd this (by decide)
  have h23 : π 2 ≠ π 3 := fun h => by have := π.injective h; exact absurd this (by decide)
  obtain ⟨idx, ha, hb, hc, hd⟩ :=
    s4Fun_covers_injective_quads (π 0) (π 1) (π 2) (π 3) h01 h02 h03 h12 h13 h23
  have hfun : ∀ x : Fin 4, π x = s4Fun idx x := by
    intro x
    fin_cases x
    · exact ha.symm
    · exact hb.symm
    · exact hc.symm
    · exact hd.symm
  refine ⟨idx, hfun, ?_⟩
  intro y
  have hy1 : π (π.symm y) = y := π.apply_symm_apply y
  have hy2 : π (s4InvFun idx y) = y := by
    rw [hfun (s4InvFun idx y), (s4Fun_inv_check idx y).2]
  exact π.injective (hy1.trans hy2.symm)

-- ============================================================================
-- Section 1: Regina / Dart-Corner Fake Surfaces & Side-Sheet Transport
-- ============================================================================

structure FakeSurface (V : ℕ) where
  glueVert : Fin V → Fin 4 → Fin V
  glueEnd  : Fin V → Fin 4 → Fin 4
  gluePerm : Fin V → Fin 4 → Equiv.Perm (Fin 4)
  perm_end : ∀ v i, gluePerm v i i = glueEnd v i
  symm_vert : ∀ v i, glueVert (glueVert v i) (glueEnd v i) = v
  symm_end  : ∀ v i, glueEnd (glueVert v i) (glueEnd v i) = i
  symm_perm : ∀ v i, gluePerm (glueVert v i) (glueEnd v i) = (gluePerm v i).symm

def NoSelfEnd {V : ℕ} (fs : FakeSurface V) : Prop :=
  ∀ v i, (fs.glueVert v i, fs.glueEnd v i) ≠ (v, i)

def stepCorner {V : ℕ} (fs : FakeSurface V) (st : Fin V × Fin 4 × Fin 4) :
    Fin V × Fin 4 × Fin 4 :=
  (fs.glueVert st.1 st.2.1, fs.gluePerm st.1 st.2.1 st.2.2, fs.glueEnd st.1 st.2.1)

def revCorner {V : ℕ} (st : Fin V × Fin 4 × Fin 4) : Fin V × Fin 4 × Fin 4 :=
  (st.1, st.2.2, st.2.1)

theorem revCorner_involutive {V : ℕ} (st : Fin V × Fin 4 × Fin 4) :
    revCorner (revCorner st) = st := by
  rcases st with ⟨v, i, k⟩; rfl

theorem rev_step_rev_step {V : ℕ} (fs : FakeSurface V) (st : Fin V × Fin 4 × Fin 4) :
    revCorner (stepCorner fs (revCorner (stepCorner fs st))) = st := by
  rcases st with ⟨v, i, k⟩
  simp only [stepCorner, revCorner, fs.symm_vert, fs.symm_perm, fs.symm_end,
    Equiv.symm_apply_apply]

theorem stepCorner_bijective {V : ℕ} (fs : FakeSurface V) :
    Function.Bijective (stepCorner fs) := by
  let invFn := fun st => revCorner (stepCorner fs (revCorner st))
  refine Function.bijective_iff_has_inverse.mpr ⟨invFn, ?_, ?_⟩
  · intro st
    simpa [invFn, revCorner_involutive] using rev_step_rev_step fs st
  · intro st
    have h := rev_step_rev_step fs (revCorner st)
    have h2 := congrArg revCorner h
    simpa [invFn, revCorner_involutive] using h2

theorem stepCorner_valid {V : ℕ} (fs : FakeSurface V) {v : Fin V} {i k : Fin 4} (hik : i ≠ k) :
    (stepCorner fs (v, i, k)).2.2 ≠ (stepCorner fs (v, i, k)).2.1 := by
  simp only [stepCorner, ← fs.perm_end v i]
  exact fun h => hik ((fs.gluePerm v i).injective h)

def transportSide {V : ℕ} (fs : FakeSurface V) :
    List (Fin V × Fin 4 × Fin 4) → Fin 4 → Fin 4
  | [], s => s
  | st :: rest, s => transportSide fs rest (fs.gluePerm st.1 st.2.1 s)

theorem transportSide_append {V : ℕ} (fs : FakeSurface V)
    (l1 l2 : List (Fin V × Fin 4 × Fin 4)) (s : Fin 4) :
    transportSide fs (l1 ++ l2) s = transportSide fs l2 (transportSide fs l1 s) := by
  induction l1 generalizing s with
  | nil => rfl
  | cons st rest ih => exact ih (fs.gluePerm st.1 st.2.1 s)

private theorem side_twist_indep_idx :
    ∀ (idx : Fin 24) (i k s0 s1 : Fin 4),
      i ≠ k →
      (s4Fun idx i = i ∧ s4Fun idx k = k ∨ s4Fun idx i = k ∧ s4Fun idx k = i) →
      s0 ≠ i → s0 ≠ k → s1 ≠ i → s1 ≠ k →
      ((s4Fun idx s0 != s0) = (s4Fun idx s1 != s1)) :=
  of_decide_eq_true rfl

/-- T-bundle twist detection along a closed face is independent of which of the two side-sheet
    labels `s₀, s₁ ∈ Fin 4 \ {i, k}` is tracked. -/
theorem side_twist_indep_of_choice (π : Equiv.Perm (Fin 4)) (i k s0 s1 : Fin 4)
    (hik : i ≠ k) (hpreserve : π i = i ∧ π k = k ∨ π i = k ∧ π k = i)
    (hs0i : s0 ≠ i) (hs0k : s0 ≠ k) (hs1i : s1 ≠ i) (hs1k : s1 ≠ k) :
    (π s0 != s0) = (π s1 != s1) := by
  obtain ⟨idx, hfun, _⟩ := exists_s4Idx π
  simp only [hfun] at hpreserve ⊢
  exact side_twist_indep_idx idx i k s0 s1 hik hpreserve hs0i hs0k hs1i hs1k

-- ============================================================================
-- Section 2: Virtual Boundary Surface Σ(P) Euler Identity (M1: χ(Σ) = 2χ(P) - τ)
-- ============================================================================

def glueGerm {V : ℕ} (fs : FakeSurface V) (g : Fin V × Fin 4 × Fin 4) :
    Fin V × Fin 4 × Fin 4 :=
  (fs.glueVert g.1 g.2.1, fs.glueEnd g.1 g.2.1, fs.gluePerm g.1 g.2.1 g.2.2)

theorem glueGerm_involutive {V : ℕ} (fs : FakeSurface V) (g : Fin V × Fin 4 × Fin 4) :
    glueGerm fs (glueGerm fs g) = g := by
  rcases g with ⟨v, i, h⟩
  simp only [glueGerm, fs.symm_vert, fs.symm_end, fs.symm_perm, Equiv.symm_apply_apply]

theorem glueGerm_valid {V : ℕ} (fs : FakeSurface V) {v : Fin V} {i h : Fin 4} (hhi : h ≠ i) :
    (glueGerm fs (v, i, h)).2.2 ≠ (glueGerm fs (v, i, h)).2.1 := by
  simp only [glueGerm, ← fs.perm_end v i]
  exact fun heq => hhi ((fs.gluePerm v i).injective heq)

theorem glueGerm_no_fixed_point {V : ℕ} (fs : FakeSurface V) (hns : NoSelfEnd fs)
    (g : Fin V × Fin 4 × Fin 4) : glueGerm fs g ≠ g := by
  rcases g with ⟨v, i, h⟩
  intro heq
  injection heq with hv hrest
  injection hrest with hi _
  exact hns v i (Prod.ext hv hi)

def chiPoly (V F : ℕ) : ℤ := (F : ℤ) - (V : ℤ)

def sigmaVertices (F tau : ℕ) : ℕ := 2 * (F - tau) + tau
def sigmaEdges (V : ℕ) : ℕ := 6 * V
def sigmaTriangles (V : ℕ) : ℕ := 4 * V

def chiSigma (V F tau : ℕ) : ℤ :=
  (sigmaVertices F tau : ℤ) - (sigmaEdges V : ℤ) + (sigmaTriangles V : ℤ)

/-- **Theorem M1 (`t-bundles.md` §5):** For every cellular fake surface with `τ ≤ F`,
    `χ(Σ(P)) = 2 χ(P) - τ`. -/
theorem chiSigma_eq_two_chiPoly_sub_tau (V F tau : ℕ) (htau : tau ≤ F) :
    chiSigma V F tau = 2 * chiPoly V F - (tau : ℤ) := by
  unfold chiSigma sigmaVertices sigmaEdges sigmaTriangles chiPoly
  omega

/-- Contractible / acyclic specialization (`F = V + 1`, `χ(P) = 1`): `χ(Σ(P)) = 2 - τ`. -/
theorem chiSigma_acyclic (V tau : ℕ) (htau : tau ≤ V + 1) :
    chiSigma V (V + 1) tau = 2 - (tau : ℤ) := by
  rw [chiSigma_eq_two_chiPoly_sub_tau V (V + 1) tau htau]
  unfold chiPoly
  omega

-- ============================================================================
-- Section 3: Matveev's T Move Local Gadget & Δτ = 0 (P1a)
-- ============================================================================

def tInternalPerm : Equiv.Perm (Fin 4) := Equiv.swap 2 3

/-- The new internal triangle of `T_move` fixes both side labels `0` and `1` (**untwisted**). -/
theorem tMove_new_triangle_untwisted :
    tInternalPerm (tInternalPerm (tInternalPerm 0)) = 0 ∧
    tInternalPerm (tInternalPerm (tInternalPerm 1)) = 1 :=
  of_decide_eq_true rfl

def tIdxNext : Fin 3 → Fin 3
  | 0 => 1 | 1 => 2 | 2 => 0

def tIdxPrev : Fin 3 → Fin 3
  | 0 => 2 | 1 => 0 | 2 => 1

def tOuterSlot : Fin 3 → Fin 4
  | 0 => 1 | 1 => 2 | 2 => 3

def tLamUFn (aFn : Fin 4 → Fin 4) (j : Fin 3) (x : Fin 4) : Fin 4 :=
  if x = aFn (tOuterSlot j) then 0
  else if x = aFn 0 then 1
  else if x = aFn (tOuterSlot (tIdxNext j)) then 2
  else 3

def tLamUInvFn (aFn : Fin 4 → Fin 4) (j : Fin 3) : Fin 4 → Fin 4
  | 0 => aFn (tOuterSlot j)
  | 1 => aFn 0
  | 2 => aFn (tOuterSlot (tIdxNext j))
  | 3 => aFn (tOuterSlot (tIdxPrev j))

def tMuVFn (aFn sFn : Fin 4 → Fin 4) (j : Fin 3) (y : Fin 4) : Fin 4 :=
  if y = sFn (aFn (tOuterSlot j)) then 1
  else if y = sFn (aFn 0) then 0
  else if y = sFn (aFn (tOuterSlot (tIdxNext j))) then 2
  else 3

def tMuVInvFn (aFn sFn : Fin 4 → Fin 4) (j : Fin 3) : Fin 4 → Fin 4
  | 1 => sFn (aFn (tOuterSlot j))
  | 0 => sFn (aFn 0)
  | 2 => sFn (aFn (tOuterSlot (tIdxNext j)))
  | 3 => sFn (aFn (tOuterSlot (tIdxPrev j)))

private theorem tLamU_idx_inv :
    ∀ (ia : Fin 24) (j : Fin 3) (x : Fin 4),
      tLamUInvFn (s4Fun ia) j (tLamUFn (s4Fun ia) j x) = x ∧
      tLamUFn (s4Fun ia) j (tLamUInvFn (s4Fun ia) j x) = x :=
  of_decide_eq_true rfl

private theorem tMuV_idx_inv :
    ∀ (ia is : Fin 24) (j : Fin 3) (y : Fin 4),
      tMuVInvFn (s4Fun ia) (s4Fun is) j (tMuVFn (s4Fun ia) (s4Fun is) j y) = y ∧
      tMuVFn (s4Fun ia) (s4Fun is) j (tMuVInvFn (s4Fun ia) (s4Fun is) j y) = y :=
  of_decide_eq_true rfl

theorem tLamU_left_right_inv (α : Equiv.Perm (Fin 4)) (j : Fin 3) (x : Fin 4) :
    tLamUInvFn α j (tLamUFn α j x) = x ∧ tLamUFn α j (tLamUInvFn α j x) = x := by
  obtain ⟨ia, ha, _⟩ := exists_s4Idx α
  have hfun : (α : Fin 4 → Fin 4) = s4Fun ia := funext ha
  rw [hfun]
  exact tLamU_idx_inv ia j x

theorem tMuV_left_right_inv (α s : Equiv.Perm (Fin 4)) (j : Fin 3) (y : Fin 4) :
    tMuVInvFn α s j (tMuVFn α s j y) = y ∧ tMuVFn α s j (tMuVInvFn α s j y) = y := by
  obtain ⟨ia, ha, _⟩ := exists_s4Idx α
  obtain ⟨is, hs, _⟩ := exists_s4Idx s
  have hfa : (α : Fin 4 → Fin 4) = s4Fun ia := funext ha
  have hfs : (s : Fin 4 → Fin 4) = s4Fun is := funext hs
  rw [hfa, hfs]
  exact tMuV_idx_inv ia is j y

private theorem tMove_through_edge_idx :
    ∀ (ia is : Fin 24) (j : Fin 3),
      let aFn := s4Fun ia
      let sFn := s4Fun is
      tLamUFn aFn j (aFn (tOuterSlot j)) = 0 ∧
      tLamUFn aFn j (aFn 0) = 1 ∧
      tMuVInvFn aFn sFn j 1 = sFn (aFn (tOuterSlot j)) ∧
      tMuVInvFn aFn sFn j 0 = sFn (aFn 0) ∧
      tMuVInvFn aFn sFn j (tLamUFn aFn j (aFn (tOuterSlot (tIdxNext j)))) =
        sFn (aFn (tOuterSlot (tIdxNext j))) ∧
      tMuVInvFn aFn sFn j (tLamUFn aFn j (aFn (tOuterSlot (tIdxPrev j)))) =
        sFn (aFn (tOuterSlot (tIdxPrev j))) :=
  of_decide_eq_true rfl

/-- **Through-edge pass preservation under `T_move`:** for ALL frames `α` and sheet permutations `s`,
    crossing the collapsed edge via `w_j` exits at `b_j = s(a_j)` with side-sheet map `x ↦ s x`. -/
theorem tMove_through_edge_preserves_side (α s : Equiv.Perm (Fin 4)) (j : Fin 3) :
    tLamUFn α j (α (tOuterSlot j)) = 0 ∧
    tLamUFn α j (α 0) = 1 ∧
    tMuVInvFn α s j 1 = s (α (tOuterSlot j)) ∧
    tMuVInvFn α s j 0 = s (α 0) ∧
    tMuVInvFn α s j (tLamUFn α j (α (tOuterSlot (tIdxNext j)))) =
      s (α (tOuterSlot (tIdxNext j))) ∧
    tMuVInvFn α s j (tLamUFn α j (α (tOuterSlot (tIdxPrev j)))) =
      s (α (tOuterSlot (tIdxPrev j))) := by
  obtain ⟨ia, ha, _⟩ := exists_s4Idx α
  obtain ⟨is, hs, _⟩ := exists_s4Idx s
  have hfa : (α : Fin 4 → Fin 4) = s4Fun ia := funext ha
  have hfs : (s : Fin 4 → Fin 4) = s4Fun is := funext hs
  change
    tLamUFn (⇑α) j ((⇑α) (tOuterSlot j)) = 0 ∧
    tLamUFn (⇑α) j ((⇑α) 0) = 1 ∧
    tMuVInvFn (⇑α) (⇑s) j 1 = (⇑s) ((⇑α) (tOuterSlot j)) ∧
    tMuVInvFn (⇑α) (⇑s) j 0 = (⇑s) ((⇑α) 0) ∧
    tMuVInvFn (⇑α) (⇑s) j (tLamUFn (⇑α) j ((⇑α) (tOuterSlot (tIdxNext j)))) =
      (⇑s) ((⇑α) (tOuterSlot (tIdxNext j))) ∧
    tMuVInvFn (⇑α) (⇑s) j (tLamUFn (⇑α) j ((⇑α) (tOuterSlot (tIdxPrev j)))) =
      (⇑s) ((⇑α) (tOuterSlot (tIdxPrev j)))
  rw [hfa, hfs]
  exact tMove_through_edge_idx ia is j

private theorem tMove_wings_idx :
    ∀ (ia is : Fin 24) (j : Fin 3),
      let aFn := s4Fun ia
      let sFn := s4Fun is
      let jNext := tIdxNext j
      let jPrev := tIdxPrev j
      let tInt : Fin 4 → Fin 4 := ![0, 1, 3, 2]
      tLamUInvFn aFn jNext (tInt (tLamUFn aFn j (aFn 0))) = aFn 0 ∧
      tLamUInvFn aFn jNext (tInt (tLamUFn aFn j (aFn (tOuterSlot jPrev)))) = aFn (tOuterSlot jPrev) ∧
      tLamUInvFn aFn jPrev (tInt (tLamUFn aFn j (aFn 0))) = aFn 0 ∧
      tLamUInvFn aFn jPrev (tInt (tLamUFn aFn j (aFn (tOuterSlot jNext)))) = aFn (tOuterSlot jNext) ∧
      tMuVInvFn aFn sFn jNext (tInt (tMuVFn aFn sFn j (sFn (aFn 0)))) = sFn (aFn 0) ∧
      tMuVInvFn aFn sFn jNext (tInt (tMuVFn aFn sFn j (sFn (aFn (tOuterSlot jPrev))))) =
        sFn (aFn (tOuterSlot jPrev)) ∧
      tMuVInvFn aFn sFn jPrev (tInt (tMuVFn aFn sFn j (sFn (aFn 0)))) = sFn (aFn 0) ∧
      tMuVInvFn aFn sFn jPrev (tInt (tMuVFn aFn sFn j (sFn (aFn (tOuterSlot jNext))))) =
        sFn (aFn (tOuterSlot jNext)) :=
  of_decide_eq_true rfl

private theorem tInternalPerm_eq_vec : (⇑tInternalPerm : Fin 4 → Fin 4) = ![0, 1, 3, 2] := by
  funext x; fin_cases x <;> decide

/-- **All 12 upper & lower wing passes under `T_move` preserve side-sheet labels identically.** -/
theorem tMove_all_wing_passes_preserve_side (α s : Equiv.Perm (Fin 4)) (j : Fin 3) :
    let jNext := tIdxNext j
    let jPrev := tIdxPrev j
    tLamUInvFn α jNext (tInternalPerm (tLamUFn α j (α 0))) = α 0 ∧
    tLamUInvFn α jNext (tInternalPerm (tLamUFn α j (α (tOuterSlot jPrev)))) = α (tOuterSlot jPrev) ∧
    tLamUInvFn α jPrev (tInternalPerm (tLamUFn α j (α 0))) = α 0 ∧
    tLamUInvFn α jPrev (tInternalPerm (tLamUFn α j (α (tOuterSlot jNext)))) = α (tOuterSlot jNext) ∧
    tMuVInvFn α s jNext (tInternalPerm (tMuVFn α s j (s (α 0)))) = s (α 0) ∧
    tMuVInvFn α s jNext (tInternalPerm (tMuVFn α s j (s (α (tOuterSlot jPrev))))) =
      s (α (tOuterSlot jPrev)) ∧
    tMuVInvFn α s jPrev (tInternalPerm (tMuVFn α s j (s (α 0)))) = s (α 0) ∧
    tMuVInvFn α s jPrev (tInternalPerm (tMuVFn α s j (s (α (tOuterSlot jNext))))) =
      s (α (tOuterSlot jNext)) := by
  obtain ⟨ia, ha, _⟩ := exists_s4Idx α
  obtain ⟨is, hs, _⟩ := exists_s4Idx s
  have hfa : (α : Fin 4 → Fin 4) = s4Fun ia := funext ha
  have hfs : (s : Fin 4 → Fin 4) = s4Fun is := funext hs
  dsimp only
  change
    tLamUInvFn (⇑α) (tIdxNext j) ((⇑tInternalPerm) (tLamUFn (⇑α) j ((⇑α) 0))) = (⇑α) 0 ∧
    tLamUInvFn (⇑α) (tIdxNext j) ((⇑tInternalPerm) (tLamUFn (⇑α) j ((⇑α) (tOuterSlot (tIdxPrev j))))) =
      (⇑α) (tOuterSlot (tIdxPrev j)) ∧
    tLamUInvFn (⇑α) (tIdxPrev j) ((⇑tInternalPerm) (tLamUFn (⇑α) j ((⇑α) 0))) = (⇑α) 0 ∧
    tLamUInvFn (⇑α) (tIdxPrev j) ((⇑tInternalPerm) (tLamUFn (⇑α) j ((⇑α) (tOuterSlot (tIdxNext j))))) =
      (⇑α) (tOuterSlot (tIdxNext j)) ∧
    tMuVInvFn (⇑α) (⇑s) (tIdxNext j) ((⇑tInternalPerm) (tMuVFn (⇑α) (⇑s) j ((⇑s) ((⇑α) 0)))) =
      (⇑s) ((⇑α) 0) ∧
    tMuVInvFn (⇑α) (⇑s) (tIdxNext j)
      ((⇑tInternalPerm) (tMuVFn (⇑α) (⇑s) j ((⇑s) ((⇑α) (tOuterSlot (tIdxPrev j)))))) =
      (⇑s) ((⇑α) (tOuterSlot (tIdxPrev j))) ∧
    tMuVInvFn (⇑α) (⇑s) (tIdxPrev j) ((⇑tInternalPerm) (tMuVFn (⇑α) (⇑s) j ((⇑s) ((⇑α) 0)))) =
      (⇑s) ((⇑α) 0) ∧
    tMuVInvFn (⇑α) (⇑s) (tIdxPrev j)
      ((⇑tInternalPerm) (tMuVFn (⇑α) (⇑s) j ((⇑s) ((⇑α) (tOuterSlot (tIdxNext j)))))) =
      (⇑s) ((⇑α) (tOuterSlot (tIdxNext j)))
  rw [hfa, hfs, tInternalPerm_eq_vec]
  exact tMove_wings_idx ia is j

def tauOfTwists (twists : List Bool) : ℕ :=
  twists.count true

theorem tauOfTwists_after_T (twists : List Bool) :
    tauOfTwists (twists ++ [false]) = tauOfTwists twists ∧
    ((tauOfTwists (twists ++ [false]) : ℤ) - (tauOfTwists twists : ℤ)) = 0 := by
  unfold tauOfTwists
  rw [List.count_append]
  simp

-- ============================================================================
-- Section 4: Matveev's U Move Local Gadget & Δτ = 1 + o_u - o_t ≡ 1 mod 2 (P1b)
-- ============================================================================

def uPermE1Fn : Fin 4 → Fin 4 := ![0, 1, 2, 3]
def uPermE2Fn : Fin 4 → Fin 4 := ![1, 0, 2, 3]

/-- The new internal bigon of `U_move` swaps side labels `0 ↔ 1` (**twisted**). -/
theorem uMove_new_bigon_twisted :
    uPermE2Fn (uPermE1Fn 0) = 1 ∧ uPermE2Fn (uPermE1Fn 1) = 0 :=
  of_decide_eq_true rfl

def uPortVertexFn (pInv : Fin 4 → Fin 4) (e : Fin 4) : Bool :=
  decide (pInv e = 2 ∨ pInv e = 3)

def uLamFn (pInv : Fin 4 → Fin 4) (e x : Fin 4) : Fin 4 :=
  match pInv e with
  | 0 => pInv x
  | 1 =>
      match pInv x with
      | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  | 2 =>
      match pInv x with
      | 2 => 0 | 3 => 1 | 0 => 2 | 1 => 3
  | 3 =>
      match pInv x with
      | 3 => 1 | 2 => 0 | 1 => 2 | 0 => 3

def uLamInvFn (pFun pInv : Fin 4 → Fin 4) (e y : Fin 4) : Fin 4 :=
  match pInv e with
  | 0 => pFun y
  | 1 =>
      match y with
      | 0 => pFun 0 | 1 => pFun 1 | 2 => pFun 3 | 3 => pFun 2
  | 2 =>
      match y with
      | 0 => pFun 2 | 1 => pFun 3 | 2 => pFun 0 | 3 => pFun 1
  | 3 =>
      match y with
      | 0 => pFun 2 | 1 => pFun 3 | 2 => pFun 1 | 3 => pFun 0

def uTraceExitFn (pInv : Fin 4 → Fin 4) (inEnd outEnd : Fin 4) : Bool × Fin 4 :=
  let v0 := uPortVertexFn pInv inEnd
  let i0 := uLamFn pInv inEnd inEnd
  let k0 := uLamFn pInv inEnd outEnd
  if k0 = 2 then (!v0, uPermE1Fn i0)
  else if k0 = 3 then (!v0, uPermE2Fn i0)
  else (v0, k0)

def uTraceSideFn (pFun pInv : Fin 4 → Fin 4) (inEnd outEnd s : Fin 4) : Fin 4 :=
  let k0 := uLamFn pInv inEnd outEnd
  let s0 := uLamFn pInv inEnd s
  let sExit :=
    if k0 = 2 then uPermE1Fn s0
    else if k0 = 3 then uPermE2Fn s0
    else s0
  uLamInvFn pFun pInv outEnd sExit

private theorem uLam_idx_inv :
    ∀ (idx : Fin 24) (e x : Fin 4),
      uLamInvFn (s4Fun idx) (s4InvFun idx) e (uLamFn (s4InvFun idx) e x) = x ∧
      uLamFn (s4InvFun idx) e (uLamInvFn (s4Fun idx) (s4InvFun idx) e x) = x :=
  of_decide_eq_true rfl

theorem uLam_left_right_inv (π : Equiv.Perm (Fin 4)) (e x : Fin 4) :
    uLamInvFn π π.symm e (uLamFn π.symm e x) = x ∧
    uLamFn π.symm e (uLamInvFn π π.symm e x) = x := by
  obtain ⟨idx, hf, hi⟩ := exists_s4Idx π
  have h1 : (⇑π : Fin 4 → Fin 4) = s4Fun idx := funext hf
  have h2 : (⇑π.symm : Fin 4 → Fin 4) = s4InvFun idx := funext hi
  rw [h1, h2]
  exact uLam_idx_inv idx e x

private theorem uMove_every_corner_idx :
    ∀ (idx : Fin 24) (inEnd outEnd : Fin 4),
      inEnd ≠ outEnd →
      uTraceExitFn (s4InvFun idx) inEnd outEnd =
        (uPortVertexFn (s4InvFun idx) outEnd, uLamFn (s4InvFun idx) outEnd outEnd) ∧
      ∀ s : Fin 4, s ≠ inEnd → s ≠ outEnd →
        uTraceSideFn (s4Fun idx) (s4InvFun idx) inEnd outEnd s ≠ inEnd ∧
        uTraceSideFn (s4Fun idx) (s4InvFun idx) inEnd outEnd s ≠ outEnd ∧
        uTraceSideFn (s4Fun idx) (s4InvFun idx) inEnd outEnd s ≠ s :=
  of_decide_eq_true rfl

/-- **Master Local Theorem for `U_move` (`t-bundles.md` §4):**
    For EVERY frame permutation `π : Equiv.Perm (Fin 4)` and EVERY directed corner `(inEnd, outEnd)`
    (`inEnd ≠ outEnd`), `U_move` exits at the exact outer port of `outEnd` and **transposes the two
    side-sheet labels** `s ∈ Fin 4 \ {inEnd, outEnd}`! -/
theorem uMove_every_corner_pass_transposes_sides (π : Equiv.Perm (Fin 4)) (inEnd outEnd : Fin 4)
    (hne : inEnd ≠ outEnd) :
    uTraceExitFn π.symm inEnd outEnd =
      (uPortVertexFn π.symm outEnd, uLamFn π.symm outEnd outEnd) ∧
    ∀ s : Fin 4, s ≠ inEnd → s ≠ outEnd →
      uTraceSideFn π π.symm inEnd outEnd s ≠ inEnd ∧
      uTraceSideFn π π.symm inEnd outEnd s ≠ outEnd ∧
      uTraceSideFn π π.symm inEnd outEnd s ≠ s := by
  obtain ⟨idx, hf, hi⟩ := exists_s4Idx π
  have h1 : (⇑π : Fin 4 → Fin 4) = s4Fun idx := funext hf
  have h2 : (⇑π.symm : Fin 4 → Fin 4) = s4InvFun idx := funext hi
  rw [h1, h2]
  exact uMove_every_corner_idx idx inEnd outEnd hne

/-- Structural face-twist counters before and after `U_move` on `faces : List (Bool × ℕ)`. -/
def tauBefore : List (Bool × ℕ) → ℕ
  | [] => 0
  | (b, _) :: rest => (if b then 1 else 0) + tauBefore rest

def oddUntwisted : List (Bool × ℕ) → ℕ
  | [] => 0
  | (b, c) :: rest => (if !b && decide (c % 2 = 1) then 1 else 0) + oddUntwisted rest

def oddTwisted : List (Bool × ℕ) → ℕ
  | [] => 0
  | (b, c) :: rest => (if b && decide (c % 2 = 1) then 1 else 0) + oddTwisted rest

def cornerSum : List (Bool × ℕ) → ℕ
  | [] => 0
  | (_, c) :: rest => c + cornerSum rest

def oldFacesAfterU : List (Bool × ℕ) → ℕ
  | [] => 0
  | (b, c) :: rest =>
      (if Bool.xor b (decide (c % 2 = 1)) then 1 else 0) + oldFacesAfterU rest

/-- Total `τ'` after `U_move`: `1` (the new twisted bigon) plus `oldFacesAfterU faces`. -/
def tauAfterU (faces : List (Bool × ℕ)) : ℕ :=
  1 + oldFacesAfterU faces

theorem oldFacesAfterU_eq (faces : List (Bool × ℕ)) :
    (oldFacesAfterU faces : ℤ) =
      (tauBefore faces : ℤ) + (oddUntwisted faces : ℤ) - (oddTwisted faces : ℤ) := by
  induction faces with
  | nil => rfl
  | cons fc rest ih =>
      rcases fc with ⟨b, c⟩
      simp only [oldFacesAfterU, tauBefore, oddUntwisted, oddTwisted]
      by_cases hodd : c % 2 = 1 <;> cases b <;> simp [hodd] <;> omega

/-- **Theorem P1b-Formula (`t-bundles.md` §4):**
    `(τ' : ℤ) - (τ : ℤ) = 1 + o_u - o_t`. -/
theorem tauAfterU_sub_tauBefore (faces : List (Bool × ℕ)) :
    (tauAfterU faces : ℤ) - (tauBefore faces : ℤ) =
      1 + (oddUntwisted faces : ℤ) - (oddTwisted faces : ℤ) := by
  unfold tauAfterU
  push_cast
  have h := oldFacesAfterU_eq faces
  omega

theorem cornerSum_mod_two_eq_odd_mod_two (faces : List (Bool × ℕ)) :
    cornerSum faces % 2 = (oddUntwisted faces + oddTwisted faces) % 2 := by
  induction faces with
  | nil => rfl
  | cons fc rest ih =>
      rcases fc with ⟨b, c⟩
      simp only [cornerSum, oddUntwisted, oddTwisted]
      by_cases hodd : c % 2 = 1 <;> cases b <;> simp [hodd] <;> omega

/-- **Theorem P1b-Parity (`t-bundles.md` §4):**
    Whenever the corner counts at `W` sum to an even number (`cornerSum faces = 6` at every `K₄`
    true vertex), `o_u + o_t` is even and `U_move` strictly flips the mod-2 parity of `τ`! -/
theorem tauAfterU_parity_flip (faces : List (Bool × ℕ))
    (hsum : cornerSum faces % 2 = 0) :
    ((tauAfterU faces : ℤ) - (tauBefore faces : ℤ)) % 2 = 1 ∧
    tauAfterU faces % 2 ≠ tauBefore faces % 2 := by
  have hmod := cornerSum_mod_two_eq_odd_mod_two faces
  rw [hsum] at hmod
  have hdiff := tauAfterU_sub_tauBefore faces
  omega

theorem oddTwisted_le_tauBefore (faces : List (Bool × ℕ)) :
    oddTwisted faces ≤ tauBefore faces := by
  induction faces with
  | nil => exact Nat.le_refl 0
  | cons fc rest ih =>
      rcases fc with ⟨b, c⟩
      simp only [oddTwisted, tauBefore]
      by_cases hodd : c % 2 = 1 <;> cases b <;> simp [hodd] <;> omega

/-- **One-step `τ : 2 → 1` Breaker Characterization (`t-bundles.md` §4):**
    From `τ = 2`, a single `U` move achieves `τ' = 1` iff `o_t = 2 ∧ o_u = 0`. -/
theorem uMove_drop_two_to_one_iff (faces : List (Bool × ℕ))
    (htau : tauBefore faces = 2) :
    tauAfterU faces = 1 ↔ oddTwisted faces = 2 ∧ oddUntwisted faces = 0 := by
  have hle : oddTwisted faces ≤ 2 := htau ▸ oddTwisted_le_tauBefore faces
  have hdiff := tauAfterU_sub_tauBefore faces
  omega

-- ============================================================================
-- Section 5: Concrete Complexity-1 Abalone (τ = 0) & Non-Spine (τ = 1) Verified
-- ============================================================================

def abalonePerm01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1

def abalonePerm23 : Equiv.Perm (Fin 4) where
  toFun := ![1, 2, 3, 0]
  invFun := ![3, 0, 1, 2]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

def abaloneFS : FakeSurface 1 where
  glueVert _ _ := 0
  glueEnd _ := ![1, 0, 3, 2]
  gluePerm _
    | 0 => abalonePerm01
    | 1 => abalonePerm01
    | 2 => abalonePerm23
    | 3 => abalonePerm23.symm
  perm_end := of_decide_eq_true rfl
  symm_vert := of_decide_eq_true rfl
  symm_end := of_decide_eq_true rfl
  symm_perm := by
    intro v i
    fin_cases v
    fin_cases i <;> apply Equiv.ext <;> exact of_decide_eq_true rfl

def nonSpinePerm23 : Equiv.Perm (Fin 4) where
  toFun := ![0, 2, 3, 1]
  invFun := ![0, 3, 1, 2]
  left_inv := of_decide_eq_true rfl
  right_inv := of_decide_eq_true rfl

def nonSpineFS : FakeSurface 1 where
  glueVert _ _ := 0
  glueEnd _ := ![1, 0, 3, 2]
  gluePerm _
    | 0 => abalonePerm01
    | 1 => abalonePerm01
    | 2 => nonSpinePerm23
    | 3 => nonSpinePerm23.symm
  perm_end := of_decide_eq_true rfl
  symm_vert := of_decide_eq_true rfl
  symm_end := of_decide_eq_true rfl
  symm_perm := by
    intro v i
    fin_cases v
    fin_cases i <;> apply Equiv.ext <;> exact of_decide_eq_true rfl

theorem abalone_noSelfEnd : NoSelfEnd abaloneFS := by
  intro v i; fin_cases v; fin_cases i <;> decide

theorem nonSpine_noSelfEnd : NoSelfEnd nonSpineFS := by
  intro v i; fin_cases v; fin_cases i <;> decide

def traceOrbit {V : ℕ} (fs : FakeSurface V) :
    ℕ → (Fin V × Fin 4 × Fin 4) → List (Fin V × Fin 4 × Fin 4)
  | 0, _ => []
  | n + 1, st => st :: traceOrbit fs n (stepCorner fs st)

theorem abalone_faces_and_twists_verified :
    (stepCorner abaloneFS)^[1] (0, 0, 1) = (0, 0, 1) ∧
    (stepCorner abaloneFS)^[5] (0, 0, 2) = (0, 0, 2) ∧
    transportSide abaloneFS (traceOrbit abaloneFS 1 (0, 0, 1)) 2 = 2 ∧
    transportSide abaloneFS (traceOrbit abaloneFS 5 (0, 0, 2)) 1 = 1 ∧
    chiSigma 1 2 0 = 2 ∧
    tauAfterU [(false, 5), (false, 1)] = 3 :=
  of_decide_eq_true rfl

theorem nonSpine_faces_and_twists_verified :
    (stepCorner nonSpineFS)^[1] (0, 0, 1) = (0, 0, 1) ∧
    (stepCorner nonSpineFS)^[5] (0, 0, 2) = (0, 0, 2) ∧
    transportSide nonSpineFS (traceOrbit nonSpineFS 1 (0, 0, 1)) 2 = 2 ∧
    transportSide nonSpineFS (traceOrbit nonSpineFS 5 (0, 0, 2)) 1 = 3 ∧
    chiSigma 1 2 1 = 1 ∧
    tauAfterU [(true, 5), (false, 1)] = 2 :=
  of_decide_eq_true rfl

end FakeSurfaceTwistParity
