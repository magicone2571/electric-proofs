import Bluepug.Invariant
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-! Rank-two Nielsen theory and the algebraic steps of the relative quadratic argument. The final implication takes the surface statement as a hypothesis. -/
namespace RelativeQuadratic

open Matrix

abbrev F := FreeGroup (Fin 2)
abbrev Atom := Fin 2 × Bool

abbrev gx : F := FreeGroup.of 0
abbrev gy : F := FreeGroup.of 1

/-! ## Section 1: Exact Cancellation Splitting on Reduced Free-Group Words -/

def invAtom (p : Atom) : Atom := (p.1, !p.2)

@[simp] private theorem invAtom_invAtom (p : Atom) : invAtom (invAtom p) = p := by
  rcases p with ⟨i, b⟩; simp [invAtom]

private theorem invRev_singleton (p : Atom) : FreeGroup.invRev [p] = [invAtom p] := by
  rcases p with ⟨i, b⟩; rfl

private theorem invRev_cons' (p : Atom) (L : List Atom) :
    FreeGroup.invRev (p :: L) = FreeGroup.invRev L ++ [invAtom p] := by
  rw [FreeGroup.invRev_cons, invRev_singleton]

private theorem isReduced_prefix {L₁ L₂ : List Atom} (h : FreeGroup.IsReduced (L₁ ++ L₂)) :
    FreeGroup.IsReduced L₁ :=
  h.infix ⟨[], L₂, by simp⟩

private theorem isReduced_suffix {L₁ L₂ : List Atom} (h : FreeGroup.IsReduced (L₁ ++ L₂)) :
    FreeGroup.IsReduced L₂ :=
  h.infix ⟨L₁, [], by simp⟩

private theorem isReduced_invRev {L : List Atom} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  rw [FreeGroup.isReduced_iff_reduce_eq] at h ⊢
  rw [FreeGroup.reduce_invRev, h]

private theorem isReduced_glue {init : List Atom} {x y : Atom} {rest : List Atom}
    (h1 : FreeGroup.IsReduced (init ++ [x]))
    (h2 : FreeGroup.IsReduced (y :: rest))
    (hne : x ≠ invAtom y) :
    FreeGroup.IsReduced ((init ++ [x]) ++ (y :: rest)) := by
  have hxy : FreeGroup.IsReduced ([x] ++ (y :: rest)) := by
    change FreeGroup.IsReduced (x :: y :: rest)
    rw [FreeGroup.isReduced_cons_cons]
    refine ⟨?_, h2⟩
    intro heq1
    rcases x with ⟨ix, bx⟩
    rcases y with ⟨iy, by_⟩
    dsimp at heq1
    subst heq1
    by_contra hne2
    apply hne
    unfold invAtom
    dsimp
    cases bx <;> cases by_ <;> simp_all
  have hgl := FreeGroup.IsReduced.append_overlap h1 hxy (by simp)
  simpa [List.append_assoc] using hgl

private theorem not_isReduced_inv_seam (P : List Atom) (hP : P ≠ []) :
    ¬ FreeGroup.IsReduced (FreeGroup.invRev P ++ P) := by
  rcases P with _ | ⟨a, rest⟩
  · exact absurd rfl hP
  · intro hred
    have heq := hred.reduce_eq
    rw [FreeGroup.reduce_invRev_left_cancel] at heq
    have hlen := congrArg List.length heq
    simp at hlen

private theorem red_step_invAtom (L₁ L₂ : List Atom) (y : Atom) :
    FreeGroup.Red.Step ((L₁ ++ [invAtom y]) ++ (y :: L₂)) (L₁ ++ L₂) := by
  rcases y with ⟨iy, _ | _⟩
  · simpa [invAtom, List.append_assoc] using (@FreeGroup.Red.Step.not_rev (Fin 2) L₁ L₂ iy false)
  · simpa [invAtom, List.append_assoc] using (@FreeGroup.Red.Step.not_rev (Fin 2) L₁ L₂ iy true)

/-- Exact cancellation decomposition for multiplying two reduced words. -/
theorem exists_cancel_split :
    ∀ (L₁ L₂ : List Atom),
      FreeGroup.IsReduced L₁ → FreeGroup.IsReduced L₂ →
      ∃ A P B : List Atom,
        L₁ = A ++ FreeGroup.invRev P ∧
        L₂ = P ++ B ∧
        FreeGroup.reduce (L₁ ++ L₂) = A ++ B ∧
        FreeGroup.IsReduced (A ++ B) := by
  intro L₁ L₂
  induction L₂ generalizing L₁ with
  | nil =>
    intro h1 _
    refine ⟨L₁, [], [], by simp, rfl, ?_, by simpa using h1⟩
    simp [h1.reduce_eq]
  | cons y rest ih =>
    intro h1 h2
    have hrest : FreeGroup.IsReduced rest := isReduced_suffix (L₁ := [y]) h2
    rcases List.eq_nil_or_concat L₁ with rfl | ⟨init, x, rfl⟩
    · refine ⟨[], [], y :: rest, rfl, rfl, ?_, h2⟩
      simpa using h2.reduce_eq
    · rw [List.concat_eq_append] at h1 ⊢
      have hinit : FreeGroup.IsReduced init := isReduced_prefix h1
      by_cases hinv : x = invAtom y
      · subst hinv
        obtain ⟨A, P', B, hA, hB, hred, hAB_red⟩ := ih init hinit hrest
        refine ⟨A, y :: P', B, ?_, ?_, ?_, hAB_red⟩
        · rw [invRev_cons', ← List.append_assoc, ← hA]
        · simp [hB]
        · rw [FreeGroup.reduce.Step.eq (red_step_invAtom init rest y), hred]
      · have hAB_red : FreeGroup.IsReduced ((init ++ [x]) ++ (y :: rest)) :=
          isReduced_glue h1 h2 hinv
        exact ⟨init ++ [x], [], y :: rest, by simp, rfl, hAB_red.reduce_eq, hAB_red⟩

private theorem reduce_cancel_middle_any (P Q B : List Atom) :
    FreeGroup.reduce ((P ++ FreeGroup.invRev Q) ++ (Q ++ B)) = FreeGroup.reduce (P ++ B) := by
  induction Q with
  | nil => simp
  | cons z Q ih =>
    rw [invRev_cons']
    have hstep : FreeGroup.Red.Step
        ((P ++ (FreeGroup.invRev Q ++ [invAtom z])) ++ (z :: Q ++ B))
        ((P ++ FreeGroup.invRev Q) ++ (Q ++ B)) := by
      simpa [List.append_assoc] using red_step_invAtom (P ++ FreeGroup.invRev Q) (Q ++ B) z
    rw [FreeGroup.reduce.Step.eq hstep, ih]

private theorem reduce_cancel_middle {A Q B : List Atom}
    (hred : FreeGroup.IsReduced (A ++ B)) :
    FreeGroup.reduce ((A ++ FreeGroup.invRev Q) ++ (Q ++ B)) = A ++ B := by
  rw [reduce_cancel_middle_any, hred.reduce_eq]

/-! ## Section 2: Base-4 Tie-Breaking Code on `List Atom` -/

def atomDigit (p : Atom) : ℕ :=
  2 * p.1.val + (if p.2 then 0 else 1)

private theorem atomDigit_lt_four (p : Atom) : atomDigit p < 4 := by
  rcases p with ⟨⟨i, hi⟩, b⟩
  cases b <;> (dsimp [atomDigit]; omega)

private theorem atomDigit_injective {p q : Atom} (h : atomDigit p = atomDigit q) : p = q := by
  rcases p with ⟨⟨i, hi⟩, bi⟩
  rcases q with ⟨⟨j, hj⟩, bj⟩
  dsimp [atomDigit] at h
  cases bi <;> cases bj
  · have hij : i = j := by simp at h; omega
    subst hij; rfl
  · simp at h; omega
  · simp at h; omega
  · have hij : i = j := by simp at h; omega
    subst hij; rfl

def b4 : List Atom → ℕ
  | [] => 0
  | p :: rest => atomDigit p * 4 ^ rest.length + b4 rest

private theorem b4_lt_pow (L : List Atom) : b4 L < 4 ^ L.length := by
  induction L with
  | nil => decide
  | cons p rest ih =>
    dsimp [b4]
    have hd := atomDigit_lt_four p
    have hexp : 4 ^ (rest.length + 1) = 4 * 4 ^ rest.length := by ring
    rw [hexp]
    nlinarith

private theorem b4_append (P Q : List Atom) :
    b4 (P ++ Q) = b4 P * 4 ^ Q.length + b4 Q := by
  induction P with
  | nil => simp [b4]
  | cons p rest ih =>
    simp only [List.cons_append, b4, List.length_append, ih]
    have hexp : 4 ^ (rest.length + Q.length) = 4 ^ rest.length * 4 ^ Q.length := by
      rw [pow_add]
    rw [hexp]
    ring

private theorem b4_eq_iff_of_length_eq :
    ∀ {P₁ P₂ : List Atom}, P₁.length = P₂.length → (b4 P₁ = b4 P₂ ↔ P₁ = P₂)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | p₁ :: r₁, p₂ :: r₂, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    constructor
    · intro hb
      dsimp [b4] at hb
      rw [h] at hb
      have hr1 := b4_lt_pow r₁
      have hr2 := b4_lt_pow r₂
      rw [h] at hr1
      have hd_eq : atomDigit p₁ = atomDigit p₂ := by nlinarith
      have hr_eq : b4 r₁ = b4 r₂ := by nlinarith
      rw [atomDigit_injective hd_eq, (b4_eq_iff_of_length_eq h).mp hr_eq]
    · intro heq; rw [heq]

private theorem b4_append_lt_of_prefix_lt {P₁ P₂ Q₁ Q₂ : List Atom}
    (hQ : Q₁.length = Q₂.length) (hlt : b4 P₁ < b4 P₂) :
    b4 (P₁ ++ Q₁) < b4 (P₂ ++ Q₂) := by
  rw [b4_append, b4_append, hQ]
  have hQ1 := b4_lt_pow Q₁
  rw [hQ] at hQ1
  have hQ2 : 0 ≤ b4 Q₂ := Nat.zero_le _
  nlinarith

abbrev wLen (w : F) : ℕ := w.toWord.length
def m4 (w : F) : ℕ := max (b4 w.toWord) (b4 w⁻¹.toWord)

@[simp] private theorem wLen_inv (w : F) : wLen w⁻¹ = wLen w := by
  simp [wLen, FreeGroup.toWord_inv]

@[simp] private theorem m4_inv (w : F) : m4 w⁻¹ = m4 w := by
  simp [m4, max_comm]

/-! ## Section 3: Elementary Nielsen Automorphisms & Generation of `Aut(F₂)` -/

def autOf (u v : F) (u' v' : F)
    (hx1 : FreeGroup.lift ![u', v'] u = gx)
    (hy1 : FreeGroup.lift ![u', v'] v = gy)
    (hx2 : FreeGroup.lift ![u, v] u' = gx)
    (hy2 : FreeGroup.lift ![u, v] v' = gy) : F ≃* F where
  toFun := FreeGroup.lift ![u, v]
  invFun := FreeGroup.lift ![u', v']
  left_inv w := DFunLike.congr_fun
    (show (FreeGroup.lift ![u', v']).comp (FreeGroup.lift ![u, v]) = MonoidHom.id F by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simpa [gx] using hx1
      · simpa [gy] using hy1) w
  right_inv w := DFunLike.congr_fun
    (show (FreeGroup.lift ![u, v]).comp (FreeGroup.lift ![u', v']) = MonoidHom.id F by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · simpa [gx] using hx2
      · simpa [gy] using hy2) w
  map_mul' := (FreeGroup.lift ![u, v]).map_mul'

@[simp] theorem autOf_gx (u v u' v' : F) (hx1 hy1 hx2 hy2) :
    autOf u v u' v' hx1 hy1 hx2 hy2 gx = u := by
  change FreeGroup.lift ![u, v] (FreeGroup.of 0) = u
  simp

@[simp] theorem autOf_gy (u v u' v' : F) (hx1 hy1 hx2 hy2) :
    autOf u v u' v' hx1 hy1 hx2 hy2 gy = v := by
  change FreeGroup.lift ![u, v] (FreeGroup.of 1) = v
  simp

@[simp] theorem autOf_symm_gx (u v u' v' : F) (hx1 hy1 hx2 hy2) :
    (autOf u v u' v' hx1 hy1 hx2 hy2).symm gx = u' := by
  change FreeGroup.lift ![u', v'] (FreeGroup.of 0) = u'
  simp

@[simp] theorem autOf_symm_gy (u v u' v' : F) (hx1 hy1 hx2 hy2) :
    (autOf u v u' v' hx1 hy1 hx2 hy2).symm gy = v' := by
  change FreeGroup.lift ![u', v'] (FreeGroup.of 1) = v'
  simp

def autSwap : F ≃* F :=
  autOf gy gx gy gx (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

def autInv0 : F ≃* F :=
  autOf gx⁻¹ gy gx⁻¹ gy (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

def autMul01 : F ≃* F :=
  autOf (gx * gy) gy (gx * gy⁻¹) gy
    (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

@[simp] theorem autSwap_gx : autSwap gx = gy := by simp [autSwap]
@[simp] theorem autSwap_gy : autSwap gy = gx := by simp [autSwap]
@[simp] theorem autInv0_gx : autInv0 gx = gx⁻¹ := by simp [autInv0]
@[simp] theorem autInv0_gy : autInv0 gy = gy := by simp [autInv0]
@[simp] theorem autMul01_gx : autMul01 gx = gx * gy := by simp [autMul01]
@[simp] theorem autMul01_gy : autMul01 gy = gy := by simp [autMul01]
@[simp] theorem autMul01_symm_gx : autMul01.symm gx = gx * gy⁻¹ := by simp [autMul01]
@[simp] theorem autMul01_symm_gy : autMul01.symm gy = gy := by simp [autMul01]

def ElemAut : Subgroup (F ≃* F) :=
  Subgroup.closure ({autSwap, autInv0, autMul01} : Set (F ≃* F))

private theorem mem_elemAut_swap : autSwap ∈ ElemAut :=
  Subgroup.subset_closure (by simp)

private theorem mem_elemAut_inv0 : autInv0 ∈ ElemAut :=
  Subgroup.subset_closure (by simp)

private theorem mem_elemAut_mul01 : autMul01 ∈ ElemAut :=
  Subgroup.subset_closure (by simp)

private theorem trans_elemAut {α β : F ≃* F} (hα : α ∈ ElemAut) (hβ : β ∈ ElemAut) :
    α.trans β ∈ ElemAut :=
  ElemAut.mul_mem hβ hα

def autInv1 : F ≃* F := autSwap.trans (autInv0.trans autSwap)
def autLeftMul01 : F ≃* F := autInv0.trans (autMul01.symm.trans autInv0)
def autLeftMulInv01 : F ≃* F := autInv0.trans (autMul01.trans autInv0)

private theorem mem_elemAut_inv1 : autInv1 ∈ ElemAut :=
  trans_elemAut mem_elemAut_swap (trans_elemAut mem_elemAut_inv0 mem_elemAut_swap)

private theorem mem_elemAut_leftMul01 : autLeftMul01 ∈ ElemAut :=
  trans_elemAut mem_elemAut_inv0 (trans_elemAut (ElemAut.inv_mem mem_elemAut_mul01) mem_elemAut_inv0)

private theorem mem_elemAut_leftMulInv01 : autLeftMulInv01 ∈ ElemAut :=
  trans_elemAut mem_elemAut_inv0 (trans_elemAut mem_elemAut_mul01 mem_elemAut_inv0)

@[simp] private theorem autInv1_gx : autInv1 gx = gx := by simp [autInv1]
@[simp] private theorem autInv1_gy : autInv1 gy = gy⁻¹ := by simp [autInv1]
@[simp] private theorem autLeftMul01_gx : autLeftMul01 gx = gy * gx := by simp [autLeftMul01]
@[simp] private theorem autLeftMul01_gy : autLeftMul01 gy = gy := by simp [autLeftMul01]
@[simp] private theorem autLeftMulInv01_gx : autLeftMulInv01 gx = gy⁻¹ * gx := by simp [autLeftMulInv01]
@[simp] private theorem autLeftMulInv01_gy : autLeftMulInv01 gy = gy := by simp [autLeftMulInv01]

/-- Evaluation of a signed generator atom under an automorphism `ψ`. -/
def valAtom (ψ : F ≃* F) (p : Atom) : F :=
  let g := if p.1 = 0 then ψ gx else ψ gy
  if p.2 then g else g⁻¹

private theorem valAtom_invAtom (ψ : F ≃* F) (p : Atom) :
    valAtom ψ (invAtom p) = (valAtom ψ p)⁻¹ := by
  rcases p with ⟨i, b⟩
  cases b <;> simp [valAtom, invAtom]

private theorem psi_mk_cons (ψ : F ≃* F) (p : Atom) (rest : List Atom) :
    ψ (FreeGroup.mk (p :: rest)) = valAtom ψ p * ψ (FreeGroup.mk rest) := by
  have hsplit : FreeGroup.mk (p :: rest) = FreeGroup.mk [p] * FreeGroup.mk rest := by
    rw [FreeGroup.mul_mk]; rfl
  rw [hsplit, map_mul]
  congr 1
  rcases p with ⟨⟨_ | _ | k, hk⟩, b⟩
  · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    rw [hk0]
    cases b
    · have hs : FreeGroup.mk [((0 : Fin 2), false)] = gx⁻¹ := rfl
      rw [hs, map_inv]; rfl
    · have hs : FreeGroup.mk [((0 : Fin 2), true)] = gx := rfl
      rw [hs]; rfl
  · have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1]
    cases b
    · have hs : FreeGroup.mk [((1 : Fin 2), false)] = gy⁻¹ := rfl
      rw [hs, map_inv]; rfl
    · have hs : FreeGroup.mk [((1 : Fin 2), true)] = gy := rfl
      rw [hs]; rfl
  · omega

private theorem valAtom_ne_one (ψ : F ≃* F) (p : Atom) : valAtom ψ p ≠ 1 := by
  intro h1
  rcases p with ⟨⟨_ | _ | k, hk⟩, b⟩
  · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    rw [hk0] at h1
    cases b <;> simp [valAtom] at h1
  · have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    rw [hk1] at h1
    cases b <;> simp [valAtom] at h1
  · omega

private theorem no_reduced_eq_invRev :
    ∀ (M : List Atom), FreeGroup.IsReduced M → FreeGroup.invRev M = M → M = [] := by
  intro M
  induction hlen : M.length using Nat.strong_induction_on generalizing M with
  | h n ih =>
    intro hred hinv
    rcases M with _ | ⟨p, rest⟩
    · rfl
    · exfalso
      rcases rest with _ | ⟨r0, rtail⟩
      · rcases p with ⟨ip, bp⟩
        simp [invRev_cons', invAtom] at hinv
      · rcases hcat : List.eq_nil_or_concat (r0 :: rtail) with hnil | ⟨mid, q, hmid_eq⟩
        · simp at hnil
        · clear hcat
          rw [List.concat_eq_append] at hmid_eq
          have hM_eq : p :: r0 :: rtail = p :: (mid ++ [q]) := congrArg (List.cons p) hmid_eq
          rw [hM_eq] at hinv hred hlen
          have hinv_expand : FreeGroup.invRev (p :: (mid ++ [q])) =
              invAtom q :: (FreeGroup.invRev mid ++ [invAtom p]) := by
            rw [invRev_cons', FreeGroup.invRev_append, invRev_singleton]
            simp
          rw [hinv_expand] at hinv
          have hpq : invAtom q = p := (List.cons.inj hinv).1
          have htail_eq : FreeGroup.invRev mid ++ [invAtom p] = mid ++ [q] := (List.cons.inj hinv).2
          have hmid_inv : FreeGroup.invRev mid = mid := by
            have ht := congrArg (List.take mid.length) htail_eq
            have ht1 : (FreeGroup.invRev mid ++ [invAtom p]).take mid.length = FreeGroup.invRev mid := by
              have hl : (FreeGroup.invRev mid).length = mid.length := FreeGroup.invRev_length
              rw [← hl, List.take_left]
            have ht2 : (mid ++ [q]).take mid.length = mid := List.take_left
            rwa [ht1, ht2] at ht
          have hmid_red : FreeGroup.IsReduced mid :=
            hred.infix ⟨[p], [q], by simp⟩
          have hmid_len : mid.length < n := by simp at hlen; omega
          have hmid_nil := ih mid.length hmid_len mid rfl hmid_red hmid_inv
          subst hmid_nil
          subst hpq
          exact not_isReduced_inv_seam [q] (by simp) hred

/-- Nielsen-reduced property `(N1)` + `(N2)` for `(ψ gx, ψ gy)`. -/
def IsNielsenReduced (ψ : F ≃* F) : Prop :=
  (∀ p q : Atom, p.1 ≠ q.1 →
    wLen (valAtom ψ p) ≤ wLen (valAtom ψ p * valAtom ψ q) ∧
    wLen (valAtom ψ q) ≤ wLen (valAtom ψ p * valAtom ψ q)) ∧
  (∀ p q r : Atom, p ≠ invAtom q → q ≠ invAtom r →
    wLen (valAtom ψ p) + wLen (valAtom ψ r) <
      wLen (valAtom ψ p * valAtom ψ q) + wLen (valAtom ψ q * valAtom ψ r))

private theorem nielsen_same_gen_len (u : F) (hu : u ≠ 1) :
    wLen u ≤ wLen (u * u) ∧ wLen (u * u) > wLen u := by
  have hlen_pos : 1 ≤ u.toWord.length := by
    rcases hp : u.toWord with _ | ⟨a, rest⟩
    · exfalso; exact hu (FreeGroup.toWord_eq_nil_iff.mp hp)
    · simp
  obtain ⟨A, P, B, h1, h2, hred, _⟩ :=
    exists_cancel_split u.toWord u.toWord FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have hlen1 := congrArg List.length h1
  have hlen2 := congrArg List.length h2
  simp only [List.length_append, FreeGroup.invRev_length] at hlen1 hlen2
  have h2P_lt : 2 * P.length < u.toWord.length := by
    by_contra hge
    have hAB_le : A.length ≤ P.length := by omega
    have hex : ∃ M, P = A ++ M := by
      have ht := congrArg (List.take A.length) (h1.symm.trans h2)
      rw [List.take_left, List.take_append_of_le_length hAB_le] at ht
      refine ⟨P.drop A.length, ?_⟩
      calc P = P.take A.length ++ P.drop A.length := (List.take_append_drop A.length P).symm
        _ = A ++ P.drop A.length := by rw [← ht]
    obtain ⟨M, rfl⟩ := hex
    rw [FreeGroup.invRev_append, ← List.append_assoc] at h1
    have hM_nil : M = [] := by
      have hM_inv : FreeGroup.invRev M = M := by
        have hd := congrArg (fun L => (L.drop A.length).take M.length) (h1.symm.trans h2)
        dsimp only at hd
        have hd1 : (((A ++ FreeGroup.invRev M) ++ FreeGroup.invRev A).drop A.length).take M.length =
            FreeGroup.invRev M := by
          rw [List.append_assoc, List.drop_left]
          have hl : (FreeGroup.invRev M).length = M.length := FreeGroup.invRev_length
          rw [← hl, List.take_left]
        have hd2 : (((A ++ M) ++ B).drop A.length).take M.length = M := by
          rw [List.append_assoc, List.drop_left, List.take_left]
        rwa [hd1, hd2] at hd
      have hM_red : FreeGroup.IsReduced M := by
        have hu_red : FreeGroup.IsReduced ((A ++ M) ++ B) := by
          rw [← h2]; exact FreeGroup.isReduced_toWord
        exact hu_red.infix ⟨A, B, by simp [List.append_assoc]⟩
      exact no_reduced_eq_invRev M hM_red hM_inv
    subst hM_nil
    simp at h1 hlen1
    have hA_len : 2 * A.length = u.toWord.length := by omega
    have hA_ne : A ≠ [] := by
      intro hAnil; simp [hAnil] at hA_len; omega
    have hinvA_ne : FreeGroup.invRev A ≠ [] :=
      fun hnil => hA_ne (FreeGroup.invRev_injective hnil)
    have hu_red : FreeGroup.IsReduced (FreeGroup.invRev (FreeGroup.invRev A) ++ FreeGroup.invRev A) := by
      rw [FreeGroup.invRev_invRev, ← h1]; exact FreeGroup.isReduced_toWord
    exact not_isReduced_inv_seam (FreeGroup.invRev A) hinvA_ne hu_red
  have hmul_len : wLen (u * u) = A.length + B.length := by
    simp [wLen, FreeGroup.toWord_mul, hred]
  have hgt : wLen u < wLen (u * u) := by
    rw [hmul_len]; dsimp [wLen]; omega
  exact ⟨Nat.le_of_lt hgt, hgt⟩

private theorem nielsen_pair_noncancel {ψ : F ≃* F} (hNR : IsNielsenReduced ψ)
    {p q : Atom} (hne : p ≠ invAtom q) :
    wLen (valAtom ψ p) ≤ wLen (valAtom ψ p * valAtom ψ q) ∧
    wLen (valAtom ψ q) ≤ wLen (valAtom ψ p * valAtom ψ q) := by
  by_cases hgen : p.1 = q.1
  · have hpq_eq : p = q := by
      rcases p with ⟨ip, bp⟩; rcases q with ⟨iq, bq⟩
      dsimp at hgen; subst hgen
      cases bp <;> cases bq
      · rfl
      · exfalso; exact hne rfl
      · exfalso; exact hne rfl
      · rfl
    subst hpq_eq
    have h := (nielsen_same_gen_len (valAtom ψ p) (valAtom_ne_one ψ p)).1
    exact ⟨h, h⟩
  · exact hNR.1 p q hgen

private theorem nielsen_step_bound {ψ : F ≃* F} (hNR : IsNielsenReduced ψ) :
    ∀ (tail : List Atom) (p : Atom) (r_prev : ℕ) (Pref : List Atom),
      FreeGroup.IsReduced (p :: tail) →
      (r_prev = 0 ∨ ∃ p₀ : Atom, p₀ ≠ invAtom p ∧
        wLen (valAtom ψ p₀ * valAtom ψ p) = wLen (valAtom ψ p₀) + wLen (valAtom ψ p) - 2 * r_prev ∧
        2 * r_prev ≤ wLen (valAtom ψ p₀) ∧ 2 * r_prev ≤ wLen (valAtom ψ p)) →
      FreeGroup.IsReduced (Pref ++ (valAtom ψ p).toWord.drop r_prev) →
      wLen (valAtom ψ p) ≤ (Pref ++ (valAtom ψ p).toWord.drop r_prev).length →
      ∃ Out : List Atom,
        Out = FreeGroup.reduce ((Pref ++ (valAtom ψ p).toWord.drop r_prev) ++
          (ψ (FreeGroup.mk tail)).toWord) ∧
        (Pref ++ (valAtom ψ p).toWord.drop r_prev).length ≤ Out.length ∧
        (∀ z ∈ p :: tail, wLen (valAtom ψ z) ≤ Out.length) := by
  intro tail
  induction tail with
  | nil =>
    intro p r_prev Pref _ _ hW_red hlen_p
    refine ⟨Pref ++ (valAtom ψ p).toWord.drop r_prev, ?_, le_rfl, ?_⟩
    · have h1 : (ψ (FreeGroup.mk [])).toWord = [] := by change (ψ 1).toWord = []; simp
      rw [h1, List.append_nil, hW_red.reduce_eq]
    · intro z hz; simp at hz; subst hz; exact hlen_p
  | cons q rest ih =>
    intro p r_prev Pref hred_w hprev hW_red hlen_p
    have hpq_ne : p ≠ invAtom q := by
      intro heq
      rw [FreeGroup.isReduced_cons_cons] at hred_w
      rcases q with ⟨iq, bq⟩
      subst heq
      have := hred_w.1 rfl
      cases bq <;> simp [invAtom] at this
    have hrest_red : FreeGroup.IsReduced (q :: rest) :=
      (FreeGroup.isReduced_cons_cons.mp hred_w).2
    obtain ⟨A₂, Q, B₂, hLp, hLq, hred_pq, hAB_red⟩ :=
      exists_cancel_split (valAtom ψ p).toWord (valAtom ψ q).toWord
        FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
    have hlen_Lp : wLen (valAtom ψ p) = A₂.length + Q.length := by
      have := congrArg List.length hLp; simpa [wLen] using this
    have hlen_Lq : wLen (valAtom ψ q) = Q.length + B₂.length := by
      have := congrArg List.length hLq; simpa [wLen] using this
    have hlen_pq : wLen (valAtom ψ p * valAtom ψ q) = A₂.length + B₂.length := by
      simp [wLen, FreeGroup.toWord_mul, hred_pq]
    obtain ⟨hge_p, hge_q⟩ := nielsen_pair_noncancel hNR hpq_ne
    have h2Q_p : 2 * Q.length ≤ wLen (valAtom ψ p) := by omega
    have h2Q_q : 2 * Q.length ≤ wLen (valAtom ψ q) := by omega
    have hr_lt_A2 : r_prev < A₂.length := by
      rcases hprev with rfl | ⟨p₀, hp0_ne, hp0_len, hp0_le1, hp0_le2⟩
      · by_cases hQ0 : Q.length = 0
        · have hne1 := valAtom_ne_one ψ p
          have hpos : 1 ≤ wLen (valAtom ψ p) := by
            rcases hp_w : (valAtom ψ p).toWord with _ | ⟨_, _⟩
            · exact absurd (FreeGroup.toWord_eq_nil_iff.mp hp_w) hne1
            · simp [wLen, hp_w]
          omega
        · omega
      · have hn2 := hNR.2 p₀ p q hp0_ne hpq_ne
        omega
    let M : List Atom := A₂.drop r_prev
    have hM_ne : M ≠ [] := by
      intro hMnil
      have : M.length = 0 := by simp [hMnil]
      have hMlen : M.length = A₂.length - r_prev := List.length_drop
      omega
    have hdrop_p : (valAtom ψ p).toWord.drop r_prev = M ++ FreeGroup.invRev Q := by
      rw [hLp, List.drop_append_of_le_length (by omega)]
    have hdrop_q : (valAtom ψ q).toWord.drop Q.length = B₂ := by
      rw [hLq, List.drop_left]
    let Pref' : List Atom := Pref ++ M
    have hPref'_red : FreeGroup.IsReduced (Pref' ++ (valAtom ψ q).toWord.drop Q.length) := by
      rw [hdrop_q]
      have h1 : FreeGroup.IsReduced (Pref ++ M) := by
        rw [hdrop_p, ← List.append_assoc] at hW_red
        exact isReduced_prefix hW_red
      have h2 : FreeGroup.IsReduced (M ++ B₂) := by
        have hA2_split : A₂ = A₂.take r_prev ++ M := (List.take_append_drop r_prev A₂).symm
        rw [hA2_split, List.append_assoc] at hAB_red
        exact isReduced_suffix hAB_red
      exact FreeGroup.IsReduced.append_overlap h1 h2 hM_ne
    have hPref'_len : wLen (valAtom ψ q) ≤ (Pref' ++ (valAtom ψ q).toWord.drop Q.length).length := by
      rw [hdrop_q]
      simp only [Pref', List.length_append, M, List.length_drop]
      simp only [List.length_append, hdrop_p, FreeGroup.invRev_length, M, List.length_drop] at hlen_p
      omega
    have hprev' : Q.length = 0 ∨ ∃ p₀ : Atom, p₀ ≠ invAtom q ∧
        wLen (valAtom ψ p₀ * valAtom ψ q) = wLen (valAtom ψ p₀) + wLen (valAtom ψ q) - 2 * Q.length ∧
        2 * Q.length ≤ wLen (valAtom ψ p₀) ∧ 2 * Q.length ≤ wLen (valAtom ψ q) :=
      Or.inr ⟨p, hpq_ne, by omega, h2Q_p, h2Q_q⟩
    obtain ⟨Out, hOut_eq, hOut_ge, hOut_all⟩ := ih q Q.length Pref' hrest_red hprev' hPref'_red hPref'_len
    refine ⟨Out, ?_, ?_, ?_⟩
    · have hPB_red : FreeGroup.IsReduced (Pref' ++ B₂) := by
        rwa [hdrop_q] at hPref'_red
      have hmid : FreeGroup.reduce ((Pref ++ (valAtom ψ p).toWord.drop r_prev) ++ (valAtom ψ q).toWord) =
          Pref' ++ (valAtom ψ q).toWord.drop Q.length := by
        have hmid_lhs : (Pref ++ (valAtom ψ p).toWord.drop r_prev) ++ (valAtom ψ q).toWord =
            (Pref' ++ FreeGroup.invRev Q) ++ (Q ++ B₂) := by
          rw [hdrop_p, hLq]; simp [Pref', List.append_assoc]
        rw [hmid_lhs, hdrop_q]
        exact reduce_cancel_middle hPB_red
      have hZ_red : FreeGroup.reduce (ψ (FreeGroup.mk rest)).toWord = (ψ (FreeGroup.mk rest)).toWord :=
        FreeGroup.isReduced_toWord.reduce_eq
      calc Out
          = FreeGroup.reduce ((Pref' ++ (valAtom ψ q).toWord.drop Q.length) ++
              (ψ (FreeGroup.mk rest)).toWord) := hOut_eq
        _ = FreeGroup.reduce (FreeGroup.reduce ((Pref ++ (valAtom ψ p).toWord.drop r_prev) ++
              (valAtom ψ q).toWord) ++ FreeGroup.reduce (ψ (FreeGroup.mk rest)).toWord) := by
              rw [hmid, hZ_red]
        _ = FreeGroup.reduce (((Pref ++ (valAtom ψ p).toWord.drop r_prev) ++ (valAtom ψ q).toWord) ++
              (ψ (FreeGroup.mk rest)).toWord) := FreeGroup.reduce_append_reduce_reduce
        _ = FreeGroup.reduce ((Pref ++ (valAtom ψ p).toWord.drop r_prev) ++
              ((valAtom ψ q).toWord ++ (ψ (FreeGroup.mk rest)).toWord)) := by rw [List.append_assoc]
        _ = FreeGroup.reduce (FreeGroup.reduce (Pref ++ (valAtom ψ p).toWord.drop r_prev) ++
              FreeGroup.reduce ((valAtom ψ q).toWord ++ (ψ (FreeGroup.mk rest)).toWord)) := by
              rw [FreeGroup.reduce_append_reduce_reduce]
        _ = FreeGroup.reduce ((Pref ++ (valAtom ψ p).toWord.drop r_prev) ++
              FreeGroup.reduce ((valAtom ψ q).toWord ++ (ψ (FreeGroup.mk rest)).toWord)) := by
              rw [hW_red.reduce_eq]
        _ = FreeGroup.reduce ((Pref ++ (valAtom ψ p).toWord.drop r_prev) ++
              (ψ (FreeGroup.mk (q :: rest))).toWord) := by
              rw [psi_mk_cons, FreeGroup.toWord_mul]
    · calc (Pref ++ (valAtom ψ p).toWord.drop r_prev).length
          ≤ (Pref' ++ (valAtom ψ q).toWord.drop Q.length).length := by
            rw [hdrop_p, hdrop_q]
            simp only [Pref', List.length_append, FreeGroup.invRev_length]
            omega
        _ ≤ Out.length := hOut_ge
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact le_trans hlen_p (le_trans (by
          rw [hdrop_p, hdrop_q]
          simp only [Pref', List.length_append, FreeGroup.invRev_length]
          omega) hOut_ge)
      · exact hOut_all z hz'

private theorem nielsen_full_word_bound {ψ : F ≃* F} (hNR : IsNielsenReduced ψ)
    {W : List Atom} (hW : FreeGroup.IsReduced W) {z : Atom} (hz : z ∈ W) :
    wLen (valAtom ψ z) ≤ wLen (ψ (FreeGroup.mk W)) := by
  rcases W with _ | ⟨p, tail⟩
  · cases hz
  · obtain ⟨Out, hOut_eq, _, hOut_all⟩ :=
      nielsen_step_bound hNR tail p 0 [] hW (Or.inl rfl)
        (by simpa using FreeGroup.isReduced_toWord) (by simp [wLen])
    have hreduce_eq : Out = (ψ (FreeGroup.mk (p :: tail))).toWord := by
      rw [hOut_eq, List.nil_append, List.drop_zero, psi_mk_cons, FreeGroup.toWord_mul]
    change (valAtom ψ z).toWord.length ≤ (ψ (FreeGroup.mk (p :: tail))).toWord.length
    rw [← hreduce_eq]
    exact hOut_all z hz

/-- Symmetry transformations preserving `lenSum` and `m4Sum` while normalizing atom indices. -/
private theorem isNielsenReduced_of_minimal (ψ : F ≃* F)
    (hlen_min : ∀ ε ∈ ElemAut,
      wLen (ψ gx) + wLen (ψ gy) ≤ wLen ((ε.trans ψ) gx) + wLen ((ε.trans ψ) gy))
    (hm4_min : ∀ ε ∈ ElemAut,
      wLen ((ε.trans ψ) gx) + wLen ((ε.trans ψ) gy) = wLen (ψ gx) + wLen (ψ gy) →
      m4 (ψ gx) + m4 (ψ gy) ≤ m4 ((ε.trans ψ) gx) + m4 ((ε.trans ψ) gy)) :
    IsNielsenReduced ψ := by
  have hN1 : ∀ p q : Atom, p.1 ≠ q.1 →
      wLen (valAtom ψ p) ≤ wLen (valAtom ψ p * valAtom ψ q) ∧
      wLen (valAtom ψ q) ≤ wLen (valAtom ψ p * valAtom ψ q) := by
    have hrow0 : wLen (ψ gx) ≤ wLen (ψ gx * ψ gy) ∧
        wLen (ψ gx) ≤ wLen (ψ gx * (ψ gy)⁻¹) ∧
        wLen (ψ gx) ≤ wLen (ψ gy * ψ gx) ∧
        wLen (ψ gx) ≤ wLen ((ψ gy)⁻¹ * ψ gx) := by
      have h1 := hlen_min autMul01 mem_elemAut_mul01
      have h2 := hlen_min autMul01.symm (ElemAut.inv_mem mem_elemAut_mul01)
      have h3 := hlen_min autLeftMul01 mem_elemAut_leftMul01
      have h4 := hlen_min autLeftMulInv01 mem_elemAut_leftMulInv01
      simp only [MulEquiv.trans_apply, autMul01_gx, autMul01_gy, autMul01_symm_gx, autMul01_symm_gy,
        autLeftMul01_gx, autLeftMul01_gy, autLeftMulInv01_gx, autLeftMulInv01_gy, map_mul, map_inv] at h1 h2 h3 h4
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hrow1 : wLen (ψ gy) ≤ wLen (ψ gy * ψ gx) ∧
        wLen (ψ gy) ≤ wLen (ψ gy * (ψ gx)⁻¹) ∧
        wLen (ψ gy) ≤ wLen (ψ gx * ψ gy) ∧
        wLen (ψ gy) ≤ wLen ((ψ gx)⁻¹ * ψ gy) := by
      have h1 := hlen_min (autSwap.trans (autMul01.trans autSwap))
        (trans_elemAut mem_elemAut_swap (trans_elemAut mem_elemAut_mul01 mem_elemAut_swap))
      have h2 := hlen_min (autSwap.trans (autMul01.symm.trans autSwap))
        (trans_elemAut mem_elemAut_swap (trans_elemAut (ElemAut.inv_mem mem_elemAut_mul01) mem_elemAut_swap))
      have h3 := hlen_min (autSwap.trans (autLeftMul01.trans autSwap))
        (trans_elemAut mem_elemAut_swap (trans_elemAut mem_elemAut_leftMul01 mem_elemAut_swap))
      have h4 := hlen_min (autSwap.trans (autLeftMulInv01.trans autSwap))
        (trans_elemAut mem_elemAut_swap (trans_elemAut mem_elemAut_leftMulInv01 mem_elemAut_swap))
      simp only [MulEquiv.trans_apply, autSwap_gx, autSwap_gy, autMul01_gx, autMul01_gy,
        autMul01_symm_gx, autMul01_symm_gy, autLeftMul01_gx, autLeftMul01_gy,
        autLeftMulInv01_gx, autLeftMulInv01_gy, map_mul, map_inv] at h1 h2 h3 h4
      exact ⟨by omega, by omega, by omega, by omega⟩
    intro p q hpq
    rcases p with ⟨ip, bp⟩
    rcases q with ⟨iq, bq⟩
    fin_cases ip <;> fin_cases iq
    · exfalso; exact hpq rfl
    · cases bp <;> cases bq <;> (dsimp [valAtom]; try simp only [wLen_inv])
      · have e : (ψ gx)⁻¹ * (ψ gy)⁻¹ = (ψ gy * ψ gx)⁻¹ := by group
        rw [e, wLen_inv]; exact ⟨hrow0.2.2.1, hrow1.1⟩
      · refine ⟨?_, hrow1.2.2.2⟩
        have e : (ψ gx)⁻¹ * ψ gy = ((ψ gy)⁻¹ * ψ gx)⁻¹ := by group
        rw [e, wLen_inv]; exact hrow0.2.2.2
      · refine ⟨hrow0.2.1, ?_⟩
        have e : ψ gx * (ψ gy)⁻¹ = (ψ gy * (ψ gx)⁻¹)⁻¹ := by group
        rw [e, wLen_inv]; exact hrow1.2.1
      · exact ⟨hrow0.1, hrow1.2.2.1⟩
    · cases bp <;> cases bq <;> (dsimp [valAtom]; try simp only [wLen_inv])
      · have e : (ψ gy)⁻¹ * (ψ gx)⁻¹ = (ψ gx * ψ gy)⁻¹ := by group
        rw [e, wLen_inv]; exact ⟨hrow1.2.2.1, hrow0.1⟩
      · refine ⟨?_, hrow0.2.2.2⟩
        have e : (ψ gy)⁻¹ * ψ gx = ((ψ gx)⁻¹ * ψ gy)⁻¹ := by group
        rw [e, wLen_inv]; exact hrow1.2.2.2
      · refine ⟨hrow1.2.1, ?_⟩
        have e : ψ gy * (ψ gx)⁻¹ = (ψ gx * (ψ gy)⁻¹)⁻¹ := by group
        rw [e, wLen_inv]; exact hrow0.2.1
      · exact ⟨hrow1.1, hrow0.2.2.1⟩
    · exfalso; exact hpq rfl
  refine ⟨hN1, ?_⟩
  -- `(N2)`: suppose by contradiction `wLen p + wLen r ≥ wLen (p * q) + wLen (q * r)`
  intro p q r hpq hqr
  by_contra hnot
  obtain ⟨A₁, P, B₁, hLp, hLq1, hred1, _⟩ :=
    exists_cancel_split (valAtom ψ p).toWord (valAtom ψ q).toWord
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  obtain ⟨A₂, R, B₂, hLq2, hLr, hred2, _⟩ :=
    exists_cancel_split (valAtom ψ q).toWord (valAtom ψ r).toWord
      FreeGroup.isReduced_toWord FreeGroup.isReduced_toWord
  have hlen_p : wLen (valAtom ψ p) = A₁.length + P.length := by
    have := congrArg List.length hLp; simpa [wLen] using this
  have hlen_q1 : wLen (valAtom ψ q) = P.length + B₁.length := by
    have := congrArg List.length hLq1; simpa [wLen] using this
  have hlen_q2 : wLen (valAtom ψ q) = A₂.length + R.length := by
    have := congrArg List.length hLq2; simpa [wLen] using this
  have hlen_r : wLen (valAtom ψ r) = R.length + B₂.length := by
    have := congrArg List.length hLr; simpa [wLen] using this
  have hlen_pq : wLen (valAtom ψ p * valAtom ψ q) = A₁.length + B₁.length := by
    simp [wLen, FreeGroup.toWord_mul, hred1]
  have hlen_qr : wLen (valAtom ψ q * valAtom ψ r) = A₂.length + B₂.length := by
    simp [wLen, FreeGroup.toWord_mul, hred2]
  -- Check `p.1 ≠ q.1` and `r.1 ≠ q.1`: if `p.1 = q.1`, then `p = q` and `2 * P.length < wLen q`,
  -- while `2 * R.length ≤ wLen q`, contradicting `2 * P.length + 2 * R.length ≥ 2 * wLen q`!
  have h2R_le : 2 * R.length ≤ wLen (valAtom ψ q) := by
    by_cases hqr_gen : q.1 = r.1
    · have hqr_eq : q = r := by
        rcases q with ⟨iq, bq⟩; rcases r with ⟨ir, br⟩
        dsimp at hqr_gen; subst hqr_gen
        cases bq <;> cases br <;> [rfl; exact absurd rfl hqr; exact absurd rfl hqr; rfl]
      subst hqr_eq
      have hgt := (nielsen_same_gen_len (valAtom ψ q) (valAtom_ne_one ψ q)).2
      omega
    · have hge := (hN1 q r hqr_gen).2
      omega
  have h2P_le : 2 * P.length ≤ wLen (valAtom ψ q) := by
    by_cases hpq_gen : p.1 = q.1
    · have hpq_eq : p = q := by
        rcases p with ⟨ip, bp⟩; rcases q with ⟨iq, bq⟩
        dsimp at hpq_gen; subst hpq_gen
        cases bp <;> cases bq <;> [rfl; exact absurd rfl hpq; exact absurd rfl hpq; rfl]
      subst hpq_eq
      have hgt := (nielsen_same_gen_len (valAtom ψ p) (valAtom_ne_one ψ p)).2
      omega
    · have hge := (hN1 p q hpq_gen).1
      omega
  have hpq_gen_ne : p.1 ≠ q.1 := by
    intro hgen
    have hpq_eq : p = q := by
      rcases p with ⟨ip, bp⟩; rcases q with ⟨iq, bq⟩
      dsimp at hgen; subst hgen
      cases bp <;> cases bq <;> [rfl; exact absurd rfl hpq; exact absurd rfl hpq; rfl]
    subst hpq_eq
    have hgt := (nielsen_same_gen_len (valAtom ψ p) (valAtom_ne_one ψ p)).2
    omega
  have hqr_gen_ne : q.1 ≠ r.1 := by
    intro hgen
    have hqr_eq : q = r := by
      rcases q with ⟨iq, bq⟩; rcases r with ⟨ir, br⟩
      dsimp at hgen; subst hgen
      cases bq <;> cases br <;> [rfl; exact absurd rfl hqr; exact absurd rfl hqr; rfl]
    subst hqr_eq
    have hgt := (nielsen_same_gen_len (valAtom ψ q) (valAtom_ne_one ψ q)).2
    omega
  have hPR_eq : P.length = B₁.length ∧ R.length = P.length ∧ A₂.length = P.length := by omega
  have hP_pos : 1 ≤ P.length := by
    have hne1 := valAtom_ne_one ψ q
    rcases hq_w : (valAtom ψ q).toWord with _ | ⟨_, _⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.mp hq_w) hne1
    · have : 1 ≤ wLen (valAtom ψ q) := by simp [wLen, hq_w]
      omega
  have hB1_eq : B₁ = FreeGroup.invRev R := by
    have heq := hLq1.symm.trans hLq2
    have hd := congrArg (List.drop P.length) heq
    have hd1 : (P ++ B₁).drop P.length = B₁ := List.drop_left
    have hd2 : (A₂ ++ FreeGroup.invRev R).drop P.length = FreeGroup.invRev R := by
      rw [← hPR_eq.2.2, List.drop_left]
    rwa [hd1, hd2] at hd
  have hpr_gen : p.1 = r.1 := by
    have hp2 := p.1.isLt
    have hq2 := q.1.isLt
    have hr2 := r.1.isLt
    have hne1 : p.1.val ≠ q.1.val := fun h => hpq_gen_ne (Fin.ext h)
    have hne2 : q.1.val ≠ r.1.val := fun h => hqr_gen_ne (Fin.ext h)
    exact Fin.ext (by omega)
  -- `p` cannot be `invAtom r`: else `r = invAtom p`, forcing `R = P` and `q.toWord = P ++ invRev P`!
  have hpr_eq : p = r := by
    rcases p with ⟨ip, bp⟩; rcases r with ⟨ir, br⟩
    dsimp at hpr_gen; subst hpr_gen
    by_cases hb : bp = br
    · subst hb; rfl
    · exfalso
      have hrinv : (ip, br) = invAtom (ip, bp) := by
        cases bp <;> cases br <;> simp [invAtom] at hb ⊢
      have hw_inv : (valAtom ψ (ip, br)).toWord = FreeGroup.invRev (valAtom ψ (ip, bp)).toWord := by
        rw [hrinv, valAtom_invAtom, FreeGroup.toWord_inv]
      rw [hLp, FreeGroup.invRev_append, FreeGroup.invRev_invRev] at hw_inv
      have hRP : R = P := by
        have ht := congrArg (List.take P.length) (hLr.symm.trans hw_inv)
        have ht1 : (R ++ B₂).take P.length = R := by
          rw [← hPR_eq.2.1, List.take_left]
        have ht2 : (P ++ FreeGroup.invRev A₁).take P.length = P := List.take_left
        rwa [ht1, ht2] at ht
      rw [hRP] at hB1_eq
      rw [hB1_eq] at hLq1
      have hPne : P ≠ [] := by intro hnil; simp [hnil] at hP_pos
      have hinvP_ne : FreeGroup.invRev P ≠ [] := by
        intro hnil; apply hPne; exact FreeGroup.invRev_injective hnil
      have hq_red' : FreeGroup.IsReduced (FreeGroup.invRev (FreeGroup.invRev P) ++ FreeGroup.invRev P) := by
        rw [FreeGroup.invRev_invRev, ← hLq1]; exact FreeGroup.isReduced_toWord
      exact not_isReduced_inv_seam (FreeGroup.invRev P) hinvP_ne hq_red'
  subst hpr_eq
  -- Now set up symmetry automorphism `σ ∈ ElemAut` sending `(0, true) ↦ p` and `(1, true) ↦ q`
  let σ : F ≃* F :=
    let s1 : F ≃* F := if p.2 then MulEquiv.refl F else autInv0
    let s2 : F ≃* F := if q.2 then MulEquiv.refl F else autInv1
    let sw : F ≃* F := if p.1 = 0 then MulEquiv.refl F else autSwap
    (s1.trans s2).trans sw
  have hσ_mem : σ ∈ ElemAut := by
    dsimp only [σ]
    apply trans_elemAut
    · apply trans_elemAut
      · split_ifs <;> [exact ElemAut.one_mem; exact mem_elemAut_inv0]
      · split_ifs <;> [exact ElemAut.one_mem; exact mem_elemAut_inv1]
    · split_ifs <;> [exact ElemAut.one_mem; exact mem_elemAut_swap]
  let ψ' : F ≃* F := σ.trans ψ
  have hψ'_xy : ψ' gx = valAtom ψ p ∧ ψ' gy = valAtom ψ q := by
    dsimp only [ψ', σ]
    rcases p with ⟨ip, bp⟩
    rcases q with ⟨iq, bq⟩
    fin_cases ip <;> fin_cases iq
    · exact absurd rfl hpq_gen_ne
    · cases bp <;> cases bq <;> simp [valAtom]
    · cases bp <;> cases bq <;> simp [valAtom]
    · exact absurd rfl hpq_gen_ne
  have hψ'_x : ψ' gx = valAtom ψ p := hψ'_xy.1
  have hψ'_y : ψ' gy = valAtom ψ q := hψ'_xy.2
  have hψ'_len : wLen (ψ' gx) + wLen (ψ' gy) = wLen (ψ gx) + wLen (ψ gy) := by
    rw [hψ'_x, hψ'_y]
    rcases p with ⟨ip, bp⟩
    rcases q with ⟨iq, bq⟩
    fin_cases ip <;> fin_cases iq
    · exact absurd rfl hpq_gen_ne
    · cases bp <;> cases bq <;> simp [valAtom]
    · cases bp <;> cases bq <;> simp [valAtom, Nat.add_comm]
    · exact absurd rfl hpq_gen_ne
  have hψ'_m4 : m4 (ψ' gx) + m4 (ψ' gy) = m4 (ψ gx) + m4 (ψ gy) := by
    rw [hψ'_x, hψ'_y]
    rcases p with ⟨ip, bp⟩
    rcases q with ⟨iq, bq⟩
    fin_cases ip <;> fin_cases iq
    · exact absurd rfl hpq_gen_ne
    · cases bp <;> cases bq <;> simp [valAtom]
    · cases bp <;> cases bq <;> simp [valAtom, Nat.add_comm]
    · exact absurd rfl hpq_gen_ne
  set a := ψ' gx
  set b := ψ' gy
  have ha_eq : a = valAtom ψ p := hψ'_x
  have hb_eq : b = valAtom ψ q := hψ'_y
  rw [← ha_eq] at hLp hLr hred1 hred2 hlen_p hlen_r hlen_pq hlen_qr
  rw [← hb_eq] at hLq1 hLq2 hred1 hred2 hlen_q1 hlen_q2 hlen_pq hlen_qr
  rw [hB1_eq] at hLq1 hlen_pq hlen_q1
  simp only [FreeGroup.invRev_length] at hlen_pq hlen_q1
  -- Show `a.toWord.length > 2 * P.length`:
  have ha_ge_b : 2 * P.length ≤ a.toWord.length := by
    have hge := (hN1 p q hpq_gen_ne).2
    rw [← ha_eq, ← hb_eq] at hge
    have h1 : b.toWord.length = P.length + R.length := hlen_q1
    have h2 : (a * b).toWord.length = A₁.length + R.length := hlen_pq
    have h3 : a.toWord.length = A₁.length + P.length := hlen_p
    have h4 : b.toWord.length ≤ (a * b).toWord.length := hge
    omega
  have ha_gt_2P : 2 * P.length < a.toWord.length := by
    by_contra hle
    have ha_2P : a.toWord.length = 2 * P.length := by omega
    have hA1_len : A₁.length = P.length := by dsimp [wLen] at hlen_p; omega
    have hA1_R : A₁ = R := by
      have ht := congrArg (List.take P.length) (hLp.symm.trans hLr)
      have ht1 : (A₁ ++ FreeGroup.invRev P).take P.length = A₁ := by rw [← hA1_len, List.take_left]
      have ht2 : (R ++ B₂).take P.length = R := by rw [← hPR_eq.2.1, List.take_left]
      rwa [ht1, ht2] at ht
    have hab_inv : a = b⁻¹ := by
      apply FreeGroup.toWord_injective
      rw [FreeGroup.toWord_inv, hLq1, FreeGroup.invRev_append, FreeGroup.invRev_invRev, hLp, hA1_R]
    have hx_yinv : gx = gy⁻¹ := ψ'.injective (by simpa [a, b] using hab_inv)
    have hw := congrArg FreeGroup.toWord hx_yinv
    revert hw; decide
  -- Decompose `a.toWord = R ++ C ++ invRev P` with `C := A₁.drop P.length`
  let C : List Atom := A₁.drop P.length
  have hA1_split : A₁ = R ++ C := by
    have ht : A₁.take P.length = R := by
      have h := congrArg (List.take P.length) (hLp.symm.trans hLr)
      have ht1 : (A₁ ++ FreeGroup.invRev P).take P.length = A₁.take P.length :=
        List.take_append_of_le_length (by dsimp [wLen] at hlen_p; omega)
      have ht2 : (R ++ B₂).take P.length = R := by rw [← hPR_eq.2.1, List.take_left]
      rwa [ht1, ht2] at h
    calc A₁ = A₁.take P.length ++ A₁.drop P.length := (List.take_append_drop P.length A₁).symm
      _ = R ++ C := by rw [ht]
  have hB2_split : B₂ = C ++ FreeGroup.invRev P := by
    have hd := congrArg (List.drop P.length) (hLr.symm.trans hLp)
    have hd1 : (R ++ B₂).drop P.length = B₂ := by rw [← hPR_eq.2.1, List.drop_left]
    have hd2 : (A₁ ++ FreeGroup.invRev P).drop P.length = C ++ FreeGroup.invRev P := by
      rw [hA1_split, List.append_assoc, ← hPR_eq.2.1, List.drop_left]
    rwa [hd1, hd2] at hd
  have ha_word : a.toWord = R ++ C ++ FreeGroup.invRev P := by rw [hLp, hA1_split]
  have hainv_word : a⁻¹.toWord = P ++ FreeGroup.invRev C ++ FreeGroup.invRev R := by
    rw [FreeGroup.toWord_inv, ha_word, FreeGroup.invRev_append, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc]
  -- Check `(a * b).toWord = R ++ C ++ invRev R` and `(b * a).toWord = P ++ C ++ invRev P`
  have hab_len_ge : a.toWord.length ≤ (a * b).toWord.length := by
    have hge := (hN1 p q hpq_gen_ne).1
    rwa [← ha_eq, ← hb_eq] at hge
  have hba_len_ge : a.toWord.length ≤ (b * a).toWord.length := by
    have hge := (hN1 q p hpq_gen_ne.symm).2
    rwa [← ha_eq, ← hb_eq] at hge
  have hab_word : (a * b).toWord = R ++ C ++ FreeGroup.invRev R := by
    rw [FreeGroup.toWord_mul, hred1, hA1_split, hB1_eq]
  have hab_inv_word : (a * b)⁻¹.toWord = R ++ FreeGroup.invRev C ++ FreeGroup.invRev R := by
    rw [FreeGroup.toWord_inv, hab_word, FreeGroup.invRev_append, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc]
  have hba_red : FreeGroup.IsReduced (P ++ C ++ FreeGroup.invRev P) := by
    by_contra hnot_red
    obtain ⟨L', hstep⟩ := Classical.not_forall.mp (mt FreeGroup.isReduced_iff_not_step.mpr hnot_red)
    rw [Classical.not_not] at hstep
    have hred_ba : FreeGroup.reduce (b.toWord ++ a.toWord) = FreeGroup.reduce L' := by
      rw [hLq1, ha_word]
      have heq1 : FreeGroup.reduce ((P ++ FreeGroup.invRev R) ++ (R ++ C ++ FreeGroup.invRev P)) =
          FreeGroup.reduce (P ++ (C ++ FreeGroup.invRev P)) := by
        simpa [List.append_assoc] using reduce_cancel_middle_any P R (C ++ FreeGroup.invRev P)
      rw [heq1, ← List.append_assoc, FreeGroup.reduce.Step.eq hstep]
    have hlen_ba_lt : (b * a).toWord.length < a.toWord.length := by
      rw [FreeGroup.toWord_mul, hred_ba]
      have hle1 : (FreeGroup.reduce L').length ≤ L'.length := FreeGroup.reduce.red.length_le
      have hst_len := FreeGroup.Red.Step.length hstep
      simp only [ha_word, List.length_append, FreeGroup.invRev_length, hPR_eq.2.1] at hst_len ⊢
      omega
    omega
  have hba_word : (b * a).toWord = P ++ C ++ FreeGroup.invRev P := by
    rw [FreeGroup.toWord_mul, hLq1, ha_word]
    have h1 : ((P ++ FreeGroup.invRev R) ++ (R ++ C ++ FreeGroup.invRev P)) =
        (P ++ FreeGroup.invRev R) ++ (R ++ (C ++ FreeGroup.invRev P)) := by simp [List.append_assoc]
    rw [h1, reduce_cancel_middle (by simpa [List.append_assoc] using hba_red)]
    simp [List.append_assoc]
  have hba_inv_word : (b * a)⁻¹.toWord = P ++ FreeGroup.invRev C ++ FreeGroup.invRev P := by
    rw [FreeGroup.toWord_inv, hba_word, FreeGroup.invRev_append, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc]
  have hPR_ne : P ≠ R := by
    intro heq; subst heq
    have hPne : P ≠ [] := by intro hnil; simp [hnil] at hP_pos
    have hinvP_ne : FreeGroup.invRev P ≠ [] := fun hnil => hPne (FreeGroup.invRev_injective hnil)
    have hq_red' : FreeGroup.IsReduced (FreeGroup.invRev (FreeGroup.invRev P) ++ FreeGroup.invRev P) := by
      rw [FreeGroup.invRev_invRev, ← hLq1]; exact FreeGroup.isReduced_toWord
    exact not_isReduced_inv_seam (FreeGroup.invRev P) hinvP_ne hq_red'
  have hb4_ne : b4 P ≠ b4 R :=
    fun heq => hPR_ne ((b4_eq_iff_of_length_eq hPR_eq.2.1.symm).mp heq)
  rcases lt_or_gt_of_ne hb4_ne with hP_lt_R | hR_lt_P
  · -- `b4 P < b4 R`: `b * a` (`autLeftMul01.trans ψ'`) has same length and strictly smaller `m4`!
    have hm4_lt : m4 (b * a) < m4 a := by
      have h1 : b4 (b * a).toWord < b4 a.toWord := by
        rw [hba_word, ha_word, List.append_assoc P, List.append_assoc R]
        exact b4_append_lt_of_prefix_lt (by simp) hP_lt_R
      have h2 : b4 (b * a)⁻¹.toWord < b4 a.toWord := by
        rw [hba_inv_word, ha_word, List.append_assoc P, List.append_assoc R]
        exact b4_append_lt_of_prefix_lt (by simp) hP_lt_R
      have hmax : max (b4 (b * a).toWord) (b4 (b * a)⁻¹.toWord) < b4 a.toWord :=
        max_lt h1 h2
      exact lt_of_lt_of_le hmax (le_max_left _ _)
    let ε : F ≃* F := autLeftMul01.trans σ
    have hε_mem : ε ∈ ElemAut := trans_elemAut mem_elemAut_leftMul01 hσ_mem
    have hε_x : (ε.trans ψ) gx = b * a := by
      change ψ' (autLeftMul01 gx) = b * a
      simp [a, b]
    have hε_y : (ε.trans ψ) gy = b := by
      change ψ' (autLeftMul01 gy) = b
      simp [b]
    have hlen_eq : wLen ((ε.trans ψ) gx) + wLen ((ε.trans ψ) gy) = wLen (ψ gx) + wLen (ψ gy) := by
      rw [hε_x, hε_y, ← hψ'_len]
      change (b * a).toWord.length + b.toWord.length = a.toWord.length + b.toWord.length
      simp [hba_word, ha_word, hPR_eq.2.1]
    have hm4_ge := hm4_min ε hε_mem hlen_eq
    rw [hε_x, hε_y, ← hψ'_m4] at hm4_ge
    change m4 a + m4 b ≤ m4 (b * a) + m4 b at hm4_ge
    omega
  · -- `b4 R < b4 P`: `a * b` (`autMul01.trans ψ'`) has same length and strictly smaller `m4`!
    have hm4_lt : m4 (a * b) < m4 a := by
      have h1 : b4 (a * b).toWord < b4 a⁻¹.toWord := by
        rw [hab_word, hainv_word, List.append_assoc R, List.append_assoc P]
        exact b4_append_lt_of_prefix_lt (by simp [hPR_eq.2.1]) hR_lt_P
      have h2 : b4 (a * b)⁻¹.toWord < b4 a⁻¹.toWord := by
        rw [hab_inv_word, hainv_word, List.append_assoc R, List.append_assoc P]
        exact b4_append_lt_of_prefix_lt (by simp [hPR_eq.2.1]) hR_lt_P
      have hmax : max (b4 (a * b).toWord) (b4 (a * b)⁻¹.toWord) < b4 a⁻¹.toWord :=
        max_lt h1 h2
      exact lt_of_lt_of_le hmax (le_max_right _ _)
    let ε : F ≃* F := autMul01.trans σ
    have hε_mem : ε ∈ ElemAut := trans_elemAut mem_elemAut_mul01 hσ_mem
    have hε_x : (ε.trans ψ) gx = a * b := by
      change ψ' (autMul01 gx) = a * b
      simp [a, b]
    have hε_y : (ε.trans ψ) gy = b := by
      change ψ' (autMul01 gy) = b
      simp [b]
    have hlen_eq : wLen ((ε.trans ψ) gx) + wLen ((ε.trans ψ) gy) = wLen (ψ gx) + wLen (ψ gy) := by
      rw [hε_x, hε_y, ← hψ'_len]
      change (a * b).toWord.length + b.toWord.length = a.toWord.length + b.toWord.length
      simp [hab_word, ha_word, hPR_eq.2.1]
    have hm4_ge := hm4_min ε hε_mem hlen_eq
    rw [hε_x, hε_y, ← hψ'_m4] at hm4_ge
    change m4 a + m4 b ≤ m4 (a * b) + m4 b at hm4_ge
    omega

private theorem mem_zpowers_of_no_gen0 :
    ∀ (W : List Atom), (∀ z ∈ W, z.1 ≠ 0) → FreeGroup.mk W ∈ Subgroup.zpowers gy
  | [], _ => by change (1 : F) ∈ _; exact Subgroup.one_mem _
  | ⟨⟨0, hk⟩, b⟩ :: _, hno => absurd rfl (hno (⟨0, hk⟩, b) (by simp))
  | ⟨⟨1, hk⟩, b⟩ :: rest, hno => by
    have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    have hsplit : FreeGroup.mk ((⟨1, hk⟩, b) :: rest) =
        FreeGroup.mk [(1, b)] * FreeGroup.mk rest := by
      rw [hk1, FreeGroup.mul_mk]; rfl
    rw [hsplit]
    apply Subgroup.mul_mem
    · cases b
      · have : FreeGroup.mk [((1 : Fin 2), false)] = gy⁻¹ := rfl
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers gy)
      · have : FreeGroup.mk [((1 : Fin 2), true)] = gy := rfl
        rw [this]; exact Subgroup.mem_zpowers gy
    · exact mem_zpowers_of_no_gen0 rest (fun z hz => hno z (by simp [hz]))
  | ⟨⟨_ + 2, hk⟩, _⟩ :: _, _ => by omega

private theorem mem_zpowers_of_no_gen1 :
    ∀ (W : List Atom), (∀ z ∈ W, z.1 ≠ 1) → FreeGroup.mk W ∈ Subgroup.zpowers gx
  | [], _ => by change (1 : F) ∈ _; exact Subgroup.one_mem _
  | ⟨⟨0, hk⟩, b⟩ :: rest, hno => by
    have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    have hsplit : FreeGroup.mk ((⟨0, hk⟩, b) :: rest) =
        FreeGroup.mk [(0, b)] * FreeGroup.mk rest := by
      rw [hk0, FreeGroup.mul_mk]; rfl
    rw [hsplit]
    apply Subgroup.mul_mem
    · cases b
      · have : FreeGroup.mk [((0 : Fin 2), false)] = gx⁻¹ := rfl
        rw [this]; exact Subgroup.inv_mem _ (Subgroup.mem_zpowers gx)
      · have : FreeGroup.mk [((0 : Fin 2), true)] = gx := rfl
        rw [this]; exact Subgroup.mem_zpowers gx
    · exact mem_zpowers_of_no_gen1 rest (fun z hz => hno z (by simp [hz]))
  | ⟨⟨1, hk⟩, b⟩ :: _, hno => absurd rfl (hno (⟨1, hk⟩, b) (by simp))
  | ⟨⟨_ + 2, hk⟩, _⟩ :: _, _ => by omega

private theorem elem_of_wLen_one {w : F} (h : wLen w = 1) :
    w = gx ∨ w = gx⁻¹ ∨ w = gy ∨ w = gy⁻¹ := by
  rcases hw : w.toWord with _ | ⟨⟨⟨_ | _ | k, hk⟩, b⟩, _ | _⟩
  · simp [wLen, hw] at h
  · have hk0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
    rw [hw, hk0] at hmk
    cases b
    · right; left; exact hmk.symm
    · left; exact hmk.symm
  · simp [wLen, hw] at h
  · have hk1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    have hmk : FreeGroup.mk w.toWord = w := FreeGroup.mk_toWord
    rw [hw, hk1] at hmk
    cases b
    · right; right; right; exact hmk.symm
    · right; right; left; exact hmk.symm
  · simp [wLen, hw] at h
  · omega
  · omega

/-- **Nielsen's Basis Generation Theorem for `F₂`:** `ElemAut = ⊤`. -/
theorem elemAut_eq_top : ElemAut = ⊤ := by
  rw [eq_top_iff]
  intro φ _
  classical
  have hexL : ∃ L : ℕ, ∃ ε ∈ ElemAut, wLen ((ε.trans φ) gx) + wLen ((ε.trans φ) gy) = L :=
    ⟨_, 1, ElemAut.one_mem, rfl⟩
  let minL := Nat.find hexL
  have hminL_spec : ∃ ε ∈ ElemAut, wLen ((ε.trans φ) gx) + wLen ((ε.trans φ) gy) = minL :=
    Nat.find_spec hexL
  have hexM : ∃ M : ℕ, ∃ ε ∈ ElemAut,
      wLen ((ε.trans φ) gx) + wLen ((ε.trans φ) gy) = minL ∧
      m4 ((ε.trans φ) gx) + m4 ((ε.trans φ) gy) = M := by
    obtain ⟨ε, hε, hL⟩ := hminL_spec
    exact ⟨_, ε, hε, hL, rfl⟩
  let minM := Nat.find hexM
  obtain ⟨ε₀, hε₀_mem, hε₀_L, hε₀_M⟩ := Nat.find_spec hexM
  let ψ : F ≃* F := ε₀.trans φ
  have hNR : IsNielsenReduced ψ := by
    apply isNielsenReduced_of_minimal ψ
    · intro δ hδ
      have hmem : δ.trans ε₀ ∈ ElemAut := trans_elemAut hδ hε₀_mem
      have hnot_lt := Nat.find_min hexL (m := wLen ((δ.trans ψ) gx) + wLen ((δ.trans ψ) gy))
      rw [hε₀_L]
      by_contra hlt
      exact hnot_lt (by omega) ⟨δ.trans ε₀, hmem, rfl⟩
    · intro δ hδ hlen_eq
      have hmem : δ.trans ε₀ ∈ ElemAut := trans_elemAut hδ hε₀_mem
      have hnot_lt := Nat.find_min hexM (m := m4 ((δ.trans ψ) gx) + m4 ((δ.trans ψ) gy))
      rw [hε₀_M]
      by_contra hlt
      exact hnot_lt (by omega) ⟨δ.trans ε₀, hmem, hlen_eq.trans hε₀_L, rfl⟩
  -- Both generator indices 0 and 1 must occur in `(ψ.symm gx).toWord` or `(ψ.symm gy).toWord`
  let Wx := (ψ.symm gx).toWord
  let Wy := (ψ.symm gy).toWord
  have hgx_ne_gy_comm : gx * gy ≠ gy * gx := by
    intro hc
    have hw := congrArg FreeGroup.toWord hc
    revert hw; decide
  have hex0 : (∃ z ∈ Wx, z.1 = 0) ∨ (∃ z ∈ Wy, z.1 = 0) := by
    by_contra hnone
    have hnone1 : ∀ z ∈ Wx, z.1 ≠ 0 := fun z hz h0 => hnone (Or.inl ⟨z, hz, h0⟩)
    have hnone2 : ∀ z ∈ Wy, z.1 ≠ 0 := fun z hz h0 => hnone (Or.inr ⟨z, hz, h0⟩)
    obtain ⟨⟨mx, hmx⟩, ⟨my, hmy⟩⟩ :
        ψ.symm gx ∈ Subgroup.zpowers gy ∧ ψ.symm gy ∈ Subgroup.zpowers gy := by
      constructor
      · rw [← FreeGroup.mk_toWord (x := ψ.symm gx)]
        exact mem_zpowers_of_no_gen0 Wx hnone1
      · rw [← FreeGroup.mk_toWord (x := ψ.symm gy)]
        exact mem_zpowers_of_no_gen0 Wy hnone2
    have hcomm : ψ.symm gx * ψ.symm gy = ψ.symm gy * ψ.symm gx := by
      rw [← hmx, ← hmy, ← zpow_add, ← zpow_add, add_comm]
    apply hgx_ne_gy_comm
    exact ψ.symm.injective (by simpa [map_mul] using hcomm)
  have hex1 : (∃ z ∈ Wx, z.1 = 1) ∨ (∃ z ∈ Wy, z.1 = 1) := by
    by_contra hnone
    have hnone1 : ∀ z ∈ Wx, z.1 ≠ 1 := fun z hz h1 => hnone (Or.inl ⟨z, hz, h1⟩)
    have hnone2 : ∀ z ∈ Wy, z.1 ≠ 1 := fun z hz h1 => hnone (Or.inr ⟨z, hz, h1⟩)
    obtain ⟨⟨mx, hmx⟩, ⟨my, hmy⟩⟩ :
        ψ.symm gx ∈ Subgroup.zpowers gx ∧ ψ.symm gy ∈ Subgroup.zpowers gx := by
      constructor
      · rw [← FreeGroup.mk_toWord (x := ψ.symm gx)]
        exact mem_zpowers_of_no_gen1 Wx hnone1
      · rw [← FreeGroup.mk_toWord (x := ψ.symm gy)]
        exact mem_zpowers_of_no_gen1 Wy hnone2
    have hcomm : ψ.symm gx * ψ.symm gy = ψ.symm gy * ψ.symm gx := by
      rw [← hmx, ← hmy, ← zpow_add, ← zpow_add, add_comm]
    apply hgx_ne_gy_comm
    exact ψ.symm.injective (by simpa [map_mul] using hcomm)
  have hlen_x_le1 : wLen (ψ gx) ≤ 1 := by
    rcases hex0 with ⟨z, hz, hz0⟩ | ⟨z, hz, hz0⟩
    · have hb := nielsen_full_word_bound hNR FreeGroup.isReduced_toWord hz
      rw [FreeGroup.mk_toWord, MulEquiv.apply_symm_apply] at hb
      have hz_len : wLen (valAtom ψ z) = wLen (ψ gx) := by
        rcases z with ⟨i, bz⟩; dsimp at hz0; subst hz0; cases bz <;> simp [valAtom]
      simpa [hz_len, wLen, gx] using hb
    · have hb := nielsen_full_word_bound hNR FreeGroup.isReduced_toWord hz
      rw [FreeGroup.mk_toWord, MulEquiv.apply_symm_apply] at hb
      have hz_len : wLen (valAtom ψ z) = wLen (ψ gx) := by
        rcases z with ⟨i, bz⟩; dsimp at hz0; subst hz0; cases bz <;> simp [valAtom]
      simpa [hz_len, wLen, gy] using hb
  have hlen_y_le1 : wLen (ψ gy) ≤ 1 := by
    rcases hex1 with ⟨z, hz, hz1⟩ | ⟨z, hz, hz1⟩
    · have hb := nielsen_full_word_bound hNR FreeGroup.isReduced_toWord hz
      rw [FreeGroup.mk_toWord, MulEquiv.apply_symm_apply] at hb
      have hz_len : wLen (valAtom ψ z) = wLen (ψ gy) := by
        rcases z with ⟨i, bz⟩; dsimp at hz1; subst hz1; cases bz <;> simp [valAtom]
      simpa [hz_len, wLen, gx] using hb
    · have hb := nielsen_full_word_bound hNR FreeGroup.isReduced_toWord hz
      rw [FreeGroup.mk_toWord, MulEquiv.apply_symm_apply] at hb
      have hz_len : wLen (valAtom ψ z) = wLen (ψ gy) := by
        rcases z with ⟨i, bz⟩; dsimp at hz1; subst hz1; cases bz <;> simp [valAtom]
      simpa [hz_len, wLen, gy] using hb
  have hlen_x_pos : 1 ≤ wLen (ψ gx) := by
    have hne := valAtom_ne_one ψ (0, true)
    dsimp [valAtom] at hne
    rcases hw : (ψ gx).toWord with _ | ⟨_, _⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.mp hw) hne
    · simp [wLen, hw]
  have hlen_y_pos : 1 ≤ wLen (ψ gy) := by
    have hne := valAtom_ne_one ψ (1, true)
    dsimp [valAtom] at hne
    rcases hw : (ψ gy).toWord with _ | ⟨_, _⟩
    · exact absurd (FreeGroup.toWord_eq_nil_iff.mp hw) hne
    · simp [wLen, hw]
  have hx_cases := elem_of_wLen_one (le_antisymm hlen_x_le1 hlen_x_pos)
  have hy_cases := elem_of_wLen_one (le_antisymm hlen_y_le1 hlen_y_pos)
  -- Show `ψ ∈ ElemAut` across the 16 unit cases (8 impossible by injectivity, 8 in `{autSwap, autInv0, autInv1}`)
  have hψ_mem : ψ ∈ ElemAut := by
    have hne_xy : ψ gx ≠ ψ gy := fun h => by
      have hw := congrArg FreeGroup.toWord (ψ.injective h); revert hw; decide
    have hne_xyinv : ψ gx ≠ (ψ gy)⁻¹ := fun h => by
      have hw := congrArg FreeGroup.toWord (ψ.injective (h.trans (map_inv ψ gy).symm)); revert hw; decide
    have heq_of_gen : ∀ α : F ≃* F, α gx = ψ gx → α gy = ψ gy → ψ = α := by
      intro α h0 h1
      ext w
      have hhom : ψ.toMonoidHom = α.toMonoidHom := by
        apply FreeGroup.ext_hom; intro i; fin_cases i
        · exact h0.symm
        · exact h1.symm
      exact DFunLike.congr_fun hhom w
    rcases hx_cases with hx | hx | hx | hx <;> rcases hy_cases with hy | hy | hy | hy
    · exact absurd (hx.trans hy.symm) hne_xy
    · exact absurd (by rw [hx, hy, inv_inv]) hne_xyinv
    · rw [heq_of_gen 1 (by simpa using hx.symm) (by simpa using hy.symm)]
      exact ElemAut.one_mem
    · rw [heq_of_gen autInv1 (by simp [hx]) (by simp [hy])]
      exact mem_elemAut_inv1
    · exact absurd (by rw [hx, hy]) hne_xyinv
    · exact absurd (hx.trans hy.symm) hne_xy
    · rw [heq_of_gen autInv0 (by simp [hx]) (by simp [hy])]
      exact mem_elemAut_inv0
    · rw [heq_of_gen (autInv0.trans autInv1) (by simp [hx]) (by simp [hy])]
      exact trans_elemAut mem_elemAut_inv0 mem_elemAut_inv1
    · rw [heq_of_gen autSwap (by simp [hx]) (by simp [hy])]
      exact mem_elemAut_swap
    · rw [heq_of_gen (autSwap.trans autInv0) (by simp [hx]) (by simp [hy])]
      exact trans_elemAut mem_elemAut_swap mem_elemAut_inv0
    · exact absurd (hx.trans hy.symm) hne_xy
    · exact absurd (by rw [hx, hy, inv_inv]) hne_xyinv
    · rw [heq_of_gen (autInv0.trans autSwap) (by simp [hx]) (by simp [hy])]
      exact trans_elemAut mem_elemAut_inv0 mem_elemAut_swap
    · rw [heq_of_gen ((autInv0.trans autInv1).trans autSwap) (by simp [hx]) (by simp [hy])]
      exact trans_elemAut (trans_elemAut mem_elemAut_inv0 mem_elemAut_inv1) mem_elemAut_swap
    · exact absurd (by rw [hx, hy]) hne_xyinv
    · exact absurd (hx.trans hy.symm) hne_xy
  have hφ_eq : φ = ε₀.symm.trans ψ := by
    ext w; simp [ψ]
  rw [hφ_eq]
  exact trans_elemAut (ElemAut.inv_mem hε₀_mem) hψ_mem

/-! ## Section 4: `Out(F₂) → GL₂(ℤ)` Injectivity (`ker(Aut(F₂) → GL₂(ℤ)) = Inn(F₂)`) -/

def abMat (φ : F ≃* F) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![Bluepug.expSum 0 (φ gx), Bluepug.expSum 0 (φ gy);
     Bluepug.expSum 1 (φ gx), Bluepug.expSum 1 (φ gy)]

private theorem expSum_one_local (j : Fin 2) : Bluepug.expSum j (1 : F) = 0 := by
  have h := Bluepug.expSum_mul j (1 : F) (1 : F)
  rw [mul_one] at h
  linarith

private theorem expSum_map (φ : F ≃* F) (i : Fin 2) (w : F) :
    Bluepug.expSum i (φ w) =
      Bluepug.expSum i (φ gx) * Bluepug.expSum 0 w +
      Bluepug.expSum i (φ gy) * Bluepug.expSum 1 w := by
  induction w using FreeGroup.induction_on with
  | C1 =>
    rw [map_one, expSum_one_local, expSum_one_local, expSum_one_local]
    ring
  | of k =>
    fin_cases k <;> simp [gx, gy, Bluepug.expSum_of]
  | inv_of k ih =>
    fin_cases k <;> simp [gx, gy, Bluepug.expSum_inv, Bluepug.expSum_of]
  | mul u₁ u₂ ih1 ih2 =>
    simp only [map_mul, Bluepug.expSum_mul, ih1, ih2]
    ring

theorem abMat_trans (φ ψ : F ≃* F) : abMat (φ.trans ψ) = abMat ψ * abMat φ := by
  ext i j
  fin_cases i <;> fin_cases j <;> (
    dsimp [abMat]
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact expSum_map ψ _ _)

@[simp] theorem abMat_refl : abMat (MulEquiv.refl F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [abMat, gx, gy, Bluepug.expSum_of]

def IsInner (φ : F ≃* F) : Prop :=
  ∃ c : F, ∀ w : F, φ w = c * w * c⁻¹

def innAut (c : F) : F ≃* F := MulAut.conj c

private theorem isInner_refl : IsInner (MulEquiv.refl F) :=
  ⟨1, fun w => by simp⟩

private theorem isInner_trans {φ ψ : F ≃* F} (hφ : IsInner φ) (hψ : IsInner ψ) :
    IsInner (φ.trans ψ) := by
  obtain ⟨c₁, hc₁⟩ := hφ
  obtain ⟨c₂, hc₂⟩ := hψ
  refine ⟨c₂ * c₁, fun w => ?_⟩
  simp only [MulEquiv.trans_apply, hc₁, hc₂]
  group

private theorem isInner_symm {φ : F ≃* F} (hφ : IsInner φ) : IsInner φ.symm := by
  obtain ⟨c, hc⟩ := hφ
  refine ⟨c⁻¹, fun w => ?_⟩
  apply φ.injective
  rw [MulEquiv.apply_symm_apply, hc]
  group

private theorem isInner_conj_aut (α : F ≃* F) {φ : F ≃* F} (hφ : IsInner φ) :
    IsInner (α.symm.trans (φ.trans α)) := by
  obtain ⟨c, hc⟩ := hφ
  refine ⟨α c, fun w => ?_⟩
  simp only [MulEquiv.trans_apply, hc, map_mul, map_inv, MulEquiv.apply_symm_apply]

def RelInn (φ ψ : F ≃* F) : Prop := IsInner (φ.trans ψ.symm)

private theorem relInn_refl (φ : F ≃* F) : RelInn φ φ := by
  unfold RelInn
  have heq : φ.trans φ.symm = MulEquiv.refl F := by ext w; simp
  rw [heq]; exact isInner_refl

private theorem relInn_symm {φ ψ : F ≃* F} (h : RelInn φ ψ) : RelInn ψ φ := by
  have hi := isInner_symm h
  have heq : (φ.trans ψ.symm).symm = ψ.trans φ.symm := by ext w; simp
  rwa [heq] at hi

private theorem relInn_trans {φ ψ χ : F ≃* F} (h1 : RelInn φ ψ) (h2 : RelInn ψ χ) :
    RelInn φ χ := by
  have hi := isInner_trans h1 h2
  have heq : (φ.trans ψ.symm).trans (ψ.trans χ.symm) = φ.trans χ.symm := by
    ext w; simp
  rwa [heq] at hi

private theorem relInn_mul {φ₁ φ₂ ψ₁ ψ₂ : F ≃* F}
    (h1 : RelInn φ₁ φ₂) (h2 : RelInn ψ₁ ψ₂) :
    RelInn (φ₁.trans ψ₁) (φ₂.trans ψ₂) := by
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  refine ⟨φ₂.symm c₂ * c₁, fun w => ?_⟩
  change φ₂.symm (ψ₂.symm (ψ₁ (φ₁ w))) = (φ₂.symm c₂ * c₁) * w * (φ₂.symm c₂ * c₁)⁻¹
  have hs2 : ψ₂.symm (ψ₁ (φ₁ w)) = c₂ * φ₁ w * c₂⁻¹ := hc₂ (φ₁ w)
  have hs1 : φ₂.symm (φ₁ w) = c₁ * w * c₁⁻¹ := hc₁ w
  rw [hs2, map_mul, map_mul, map_inv, hs1]
  group

private theorem abMat_eq_of_isInner {φ : F ≃* F} (h : IsInner φ) : abMat φ = 1 := by
  obtain ⟨c, hc⟩ := h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [abMat, hc, gx, gy, Bluepug.expSum_mul, Bluepug.expSum_inv, Bluepug.expSum_of]

private theorem abMat_eq_of_relInn {φ ψ : F ≃* F} (h : RelInn φ ψ) : abMat φ = abMat ψ := by
  have h1 := abMat_eq_of_isInner h
  rw [abMat_trans] at h1
  have hinv : abMat ψ * abMat ψ.symm = 1 := by
    rw [← abMat_trans]
    have heq : ψ.symm.trans ψ = MulEquiv.refl F := by ext w; simp
    rw [heq, abMat_refl]
  calc abMat φ
      = 1 * abMat φ := (Matrix.one_mul _).symm
    _ = (abMat ψ * abMat ψ.symm) * abMat φ := by rw [hinv]
    _ = abMat ψ * (abMat ψ.symm * abMat φ) := Matrix.mul_assoc _ _ _
    _ = abMat ψ * 1 := by rw [h1]
    _ = abMat ψ := Matrix.mul_one _

/-- Explicit `SL₂(ℤ)` / `GL₂(ℤ)` lift generators `autS, autT, autJ : F ≃* F`.
Note composition order: `(α.trans β) w = β (α w)`, so `abMat (α.trans β) = abMat β * abMat α`. -/
def autS : F ≃* F :=
  autOf gy⁻¹ gx gy gx⁻¹
    (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

def autT : F ≃* F :=
  autOf gx (gy * gx) gx (gy * gx⁻¹)
    (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy]) (by simp [gx, gy])

def autJ : F ≃* F := autInv1

def autS2 : F ≃* F := autS.trans autS
def autV : F ≃* F := autT.trans autS
def autV2 : F ≃* F := autV.trans autV

private theorem aut_eq_iff {α β : F ≃* F} :
    α = β ↔ α gx = β gx ∧ α gy = β gy := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩
    ext w
    have hhom : α.toMonoidHom = β.toMonoidHom := by
      apply FreeGroup.ext_hom; intro i; fin_cases i
      · exact h0
      · exact h1
    exact DFunLike.congr_fun hhom w

@[simp] private theorem autS_gx : autS gx = gy⁻¹ := by simp [autS]
@[simp] private theorem autS_gy : autS gy = gx := by simp [autS]
@[simp] private theorem autT_gx : autT gx = gx := by simp [autT]
@[simp] private theorem autT_gy : autT gy = gy * gx := by simp [autT]

@[simp] private theorem trans_refl_aut (α : F ≃* F) : α.trans (MulEquiv.refl F) = α := by
  ext x; rfl

@[simp] private theorem refl_trans_aut (α : F ≃* F) : (MulEquiv.refl F).trans α = α := by
  ext x; rfl

private theorem autS2_gx : autS2 gx = gx⁻¹ := by simp [autS2]
private theorem autS2_gy : autS2 gy = gy⁻¹ := by simp [autS2]

private theorem autS4_eq_refl : autS2.trans autS2 = MulEquiv.refl F := by
  rw [aut_eq_iff]; simp [autS2_gx, autS2_gy]

private theorem autJ2_eq_refl : autJ.trans autJ = MulEquiv.refl F := by
  rw [aut_eq_iff]; simp [autJ]

private theorem autSwap_eq_SJ : autSwap = autS.trans autJ := by
  rw [aut_eq_iff]; simp [autJ]

private theorem autInv0_eq_JS2 : autInv0 = autJ.trans autS2 := by
  rw [aut_eq_iff]; simp [autJ, autS2_gx, autS2_gy]

private theorem autMul01_eq_swap_T_swap : autMul01 = autSwap.trans (autT.trans autSwap) := by
  rw [aut_eq_iff]; simp

private theorem autV3_eq_refl : (autV.trans autV).trans autV = MulEquiv.refl F := by
  rw [aut_eq_iff]
  simp only [autV, MulEquiv.trans_apply, MulEquiv.refl_apply, autT_gx, autT_gy, autS_gx, autS_gy, map_mul, map_inv]
  exact ⟨by group, by group⟩

private theorem relInn_V_S2 : RelInn (autV.trans autS2) (autS2.trans autV) := by
  refine ⟨gx⁻¹, fun w => ?_⟩
  have heq : (autV.trans autS2).trans (autS2.trans autV).symm = MulAut.conj gx⁻¹ := by
    rw [aut_eq_iff]
    refine ⟨?_, ?_⟩
    · apply (autS2.trans autV).injective
      change (autS2.trans autV) ((autS2.trans autV).symm ((autV.trans autS2) gx)) =
        (autS2.trans autV) ((MulAut.conj gx⁻¹) gx)
      rw [MulEquiv.apply_symm_apply, MulAut.conj_apply]
      simp only [MulEquiv.trans_apply, map_mul, map_inv, autV, autT_gx, autS_gx, autS2_gx, autS2_gy]
      group
    · apply (autS2.trans autV).injective
      change (autS2.trans autV) ((autS2.trans autV).symm ((autV.trans autS2) gy)) =
        (autS2.trans autV) ((MulAut.conj gx⁻¹) gy)
      rw [MulEquiv.apply_symm_apply, MulAut.conj_apply]
      simp only [MulEquiv.trans_apply, map_mul, map_inv, autV, autT_gx, autT_gy, autS_gx, autS_gy, autS2_gx, autS2_gy]
      group
  rw [heq, MulAut.conj_apply]

private theorem relInn_S2_comm (α : F ≃* F) (hα : α = autS ∨ α = autV ∨ α = autV2 ∨ α = autJ) :
    RelInn (α.trans autS2) (autS2.trans α) := by
  rcases hα with rfl | rfl | rfl | rfl
  · have heq : autS.trans autS2 = autS2.trans autS := by
      rw [aut_eq_iff]; simp [autS2_gx, autS2_gy]
    rw [heq]; exact relInn_refl _
  · exact relInn_V_S2
  · have hstep1 : RelInn (autV.trans (autV.trans autS2)) (autV.trans (autS2.trans autV)) :=
      relInn_mul (φ₁ := autV) (φ₂ := autV) (relInn_refl autV) relInn_V_S2
    have hstep2 : RelInn ((autV.trans autS2).trans autV) ((autS2.trans autV).trans autV) :=
      relInn_mul (φ₁ := autV.trans autS2) (φ₂ := autS2.trans autV) relInn_V_S2 (relInn_refl autV)
    exact relInn_trans hstep1 hstep2
  · have heq : autJ.trans autS2 = autS2.trans autJ := by
      rw [aut_eq_iff]; simp [autJ, autS2_gx, autS2_gy]
    rw [heq]; exact relInn_refl _

/-- Alternating normal form over `PSL₂(ℤ) = C₂ * C₃`:
letters are `Sum Unit Bool`, where `inl ()` denotes `autS` (`order 2` mod `autS2`) and
`inr false` denotes `autV`, `inr true` denotes `autV2` (`order 3`). -/
abbrev AltTok := Unit ⊕ Bool

def tokAut : AltTok → (F ≃* F)
  | .inl () => autS
  | .inr false => autV
  | .inr true => autV2

def evalAlt : List AltTok → (F ≃* F)
  | [] => MulEquiv.refl F
  | t :: ts => (tokAut t).trans (evalAlt ts)

def IsAltReduced : List AltTok → Prop
  | [] => True
  | [_] => True
  | .inl () :: .inl () :: _ => False
  | .inr _ :: .inr _ :: _ => False
  | _ :: rest => IsAltReduced rest

/-- Normal-form triple `(c, d, w)`: represents `(if c then autS2 else 1) ∘ evalAlt w ∘ (if d then autJ else 1)`
with `IsAltReduced w`. -/
structure NormAut where
  c : Bool
  d : Bool
  w : List AltTok

def evalNorm (nf : NormAut) : F ≃* F :=
  ((if nf.c then autS2 else MulEquiv.refl F).trans (evalAlt nf.w)).trans
    (if nf.d then autJ else MulEquiv.refl F)

/-- Prepend one token `t : AltTok` onto an `IsAltReduced` word `w`, returning `(flipS2, w')`. -/
def consAlt : AltTok → List AltTok → Bool × List AltTok
  | t, [] => (false, [t])
  | .inl (), .inl () :: rest => (true, rest)
  | .inl (), .inr b :: rest => (false, .inl () :: .inr b :: rest)
  | .inr b, .inl () :: rest => (false, .inr b :: .inl () :: rest)
  | .inr false, .inr false :: rest => (false, .inr true :: rest)
  | .inr false, .inr true :: rest => (false, rest)
  | .inr true, .inr false :: rest => (false, rest)
  | .inr true, .inr true :: rest => (false, .inr false :: rest)

private theorem consAlt_reduced (t : AltTok) :
    ∀ {w : List AltTok}, IsAltReduced w → IsAltReduced (consAlt t w).2
  | [], _ => trivial
  | [.inl ()], _ => by rcases t with ⟨⟩ | (_ | _) <;> trivial
  | [.inr b], _ => by rcases t with ⟨⟩ | (_ | _) <;> cases b <;> trivial
  | .inl () :: .inl () :: _, h => False.elim h
  | .inr _ :: .inr _ :: _, h => False.elim h
  | .inl () :: .inr b :: rest, h => by
    rcases t with ⟨⟩ | (_ | _)
    · exact h
    · exact h
    · exact h
  | .inr b :: .inl () :: rest, h => by
    rcases t with ⟨⟩ | (_ | _)
    · exact h
    · cases b <;> [exact h; exact h]
    · cases b <;> [exact h; exact h]

private theorem consAlt_spec (t : AltTok) (w : List AltTok) :
    (tokAut t).trans (evalAlt w) =
      (if (consAlt t w).1 then autS2 else MulEquiv.refl F).trans (evalAlt (consAlt t w).2) := by
  rcases w with _ | ⟨hd, rest⟩
  · simp [consAlt, evalAlt]
  · rcases t with ⟨⟩ | (_ | _) <;> rcases hd with ⟨⟩ | (_ | _)
    · simp [consAlt, evalAlt, tokAut, autS2]; rfl
    · simp [consAlt, evalAlt]
    · simp [consAlt, evalAlt]
    · simp [consAlt, evalAlt]
    · simp [consAlt, evalAlt, tokAut, autV2]; rfl
    · dsimp [consAlt, evalAlt, tokAut, autV2]
      have ha : autV.trans ((autV.trans autV).trans (evalAlt rest)) =
          ((autV.trans autV).trans autV).trans (evalAlt rest) := rfl
      rw [ha, autV3_eq_refl]
    · simp [consAlt, evalAlt]
    · dsimp [consAlt, evalAlt, tokAut, autV2]
      have ha : (autV.trans autV).trans (autV.trans (evalAlt rest)) =
          ((autV.trans autV).trans autV).trans (evalAlt rest) := rfl
      rw [ha, autV3_eq_refl]
    · dsimp [consAlt, evalAlt, tokAut]
      have hv4 : autV2.trans autV2 = autV := by
        calc autV2.trans autV2 = ((autV.trans autV).trans autV).trans autV := rfl
          _ = (MulEquiv.refl F).trans autV := by rw [autV3_eq_refl]
          _ = autV := by simp
      have ha : autV2.trans (autV2.trans (evalAlt rest)) =
          (autV2.trans autV2).trans (evalAlt rest) := rfl
      rw [ha, hv4]; simp

private theorem evalAlt_comm_S2 :
    ∀ (w : List AltTok), RelInn ((evalAlt w).trans autS2) (autS2.trans (evalAlt w))
  | [] => by simp [evalAlt]; exact relInn_refl _
  | t :: ts => by
    dsimp [evalAlt]
    have ht : RelInn ((tokAut t).trans autS2) (autS2.trans (tokAut t)) := by
      rcases t with ⟨⟩ | (_ | _)
      · exact relInn_S2_comm _ (Or.inl rfl)
      · exact relInn_S2_comm _ (Or.inr (Or.inl rfl))
      · exact relInn_S2_comm _ (Or.inr (Or.inr (Or.inl rfl)))
    have ih := evalAlt_comm_S2 ts
    have h1 : RelInn ((tokAut t).trans ((evalAlt ts).trans autS2))
        ((tokAut t).trans (autS2.trans (evalAlt ts))) :=
      relInn_mul (φ₁ := tokAut t) (φ₂ := tokAut t) (relInn_refl _) ih
    have h2 : RelInn (((tokAut t).trans autS2).trans (evalAlt ts))
        ((autS2.trans (tokAut t)).trans (evalAlt ts)) :=
      relInn_mul (φ₁ := (tokAut t).trans autS2) (φ₂ := autS2.trans (tokAut t)) ht (relInn_refl _)
    exact relInn_trans h1 h2

/-- Prepend `tokAut t` on the left of `evalNorm nf` modulo `RelInn`. -/
def prependTokNorm (t : AltTok) (nf : NormAut) : NormAut :=
  let (flip, w') := consAlt t nf.w
  ⟨xor nf.c flip, nf.d, w'⟩

private theorem prependTokNorm_spec (t : AltTok) {nf : NormAut} (hr : IsAltReduced nf.w) :
    IsAltReduced (prependTokNorm t nf).w ∧
    RelInn ((tokAut t).trans (evalNorm nf)) (evalNorm (prependTokNorm t nf)) := by
  refine ⟨consAlt_reduced t hr, ?_⟩
  have hcomm : RelInn ((tokAut t).trans (if nf.c then autS2 else MulEquiv.refl F))
      ((if nf.c then autS2 else MulEquiv.refl F).trans (tokAut t)) := by
    cases nf.c
    · simp; exact relInn_refl _
    · rcases t with ⟨⟩ | (_ | _)
      · exact relInn_S2_comm _ (Or.inl rfl)
      · exact relInn_S2_comm _ (Or.inr (Or.inl rfl))
      · exact relInn_S2_comm _ (Or.inr (Or.inr (Or.inl rfl)))
  have hstep1 : RelInn
      ((((tokAut t).trans (if nf.c then autS2 else MulEquiv.refl F)).trans (evalAlt nf.w)).trans
        (if nf.d then autJ else MulEquiv.refl F))
      ((((if nf.c then autS2 else MulEquiv.refl F).trans (tokAut t)).trans (evalAlt nf.w)).trans
        (if nf.d then autJ else MulEquiv.refl F)) :=
    relInn_mul
      (φ₁ := ((tokAut t).trans (if nf.c then autS2 else MulEquiv.refl F)).trans (evalAlt nf.w))
      (φ₂ := ((if nf.c then autS2 else MulEquiv.refl F).trans (tokAut t)).trans (evalAlt nf.w))
      (relInn_mul
        (φ₁ := (tokAut t).trans (if nf.c then autS2 else MulEquiv.refl F))
        (φ₂ := (if nf.c then autS2 else MulEquiv.refl F).trans (tokAut t))
        hcomm (relInn_refl _))
      (relInn_refl _)
  have hcons := consAlt_spec t nf.w
  have heq_rhs :
      (((if nf.c then autS2 else MulEquiv.refl F).trans ((tokAut t).trans (evalAlt nf.w))).trans
        (if nf.d then autJ else MulEquiv.refl F)) =
      evalNorm (prependTokNorm t nf) := by
    rw [hcons]
    unfold evalNorm prependTokNorm
    rcases hpair : consAlt t nf.w with ⟨flip, w'⟩
    simp only
    have hmerge : (if nf.c then autS2 else MulEquiv.refl F).trans (if flip then autS2 else MulEquiv.refl F) =
        if xor nf.c flip then autS2 else MulEquiv.refl F := by
      cases nf.c <;> cases flip <;> simp [autS4_eq_refl]
    have ha2 : ((if nf.c then autS2 else MulEquiv.refl F).trans
        ((if flip then autS2 else MulEquiv.refl F).trans (evalAlt w'))).trans
        (if nf.d then autJ else MulEquiv.refl F) =
      (((if nf.c then autS2 else MulEquiv.refl F).trans (if flip then autS2 else MulEquiv.refl F)).trans
        (evalAlt w')).trans (if nf.d then autJ else MulEquiv.refl F) := rfl
    rw [ha2, hmerge]
  have heq_lhs : (tokAut t).trans (evalNorm nf) =
      (((tokAut t).trans (if nf.c then autS2 else MulEquiv.refl F)).trans (evalAlt nf.w)).trans
        (if nf.d then autJ else MulEquiv.refl F) := rfl
  rw [heq_lhs, ← heq_rhs]
  exact hstep1

/-- Prepend `autJ` on the left of `evalNorm nf`:
`autJ ∘ autS = autS2 ∘ autS ∘ autJ`,
`autJ ∘ autV = autS2 ∘ autS ∘ autV2 ∘ autS ∘ autJ`,
`autJ ∘ autV2 = autS2 ∘ autS ∘ autV ∘ autS ∘ autJ` (with the `-I₂` central sign on all three!). -/
def prependJGo (c d : Bool) : List AltTok → NormAut
  | [] => ⟨c, !d, []⟩
  | .inl () :: ts =>
    let r := prependJGo c d ts
    let r1 := prependTokNorm (.inl ()) r
    ⟨!r1.c, r1.d, r1.w⟩
  | .inr false :: ts =>
    let r := prependJGo c d ts
    let r1 := prependTokNorm (.inl ()) (prependTokNorm (.inr true) (prependTokNorm (.inl ()) r))
    ⟨!r1.c, r1.d, r1.w⟩
  | .inr true :: ts =>
    let r := prependJGo c d ts
    let r1 := prependTokNorm (.inl ()) (prependTokNorm (.inr false) (prependTokNorm (.inl ()) r))
    ⟨!r1.c, r1.d, r1.w⟩

def prependJNorm (nf : NormAut) : NormAut :=
  prependJGo nf.c nf.d nf.w

private theorem evalNorm_flip_S2 (r : NormAut) :
    autS2.trans (evalNorm r) = evalNorm ⟨!r.c, r.d, r.w⟩ := by
  unfold evalNorm
  dsimp only
  have hm : autS2.trans (if r.c then autS2 else MulEquiv.refl F) =
      if !r.c then autS2 else MulEquiv.refl F := by
    cases r.c <;> simp [autS4_eq_refl]
  calc autS2.trans (((if r.c then autS2 else MulEquiv.refl F).trans (evalAlt r.w)).trans
        (if r.d then autJ else MulEquiv.refl F))
      = (((autS2.trans (if r.c then autS2 else MulEquiv.refl F)).trans (evalAlt r.w)).trans
        (if r.d then autJ else MulEquiv.refl F)) := rfl
    _ = _ := by rw [hm]

private theorem prependJNorm_spec {nf : NormAut} :
    IsAltReduced (prependJNorm nf).w ∧
    RelInn (autJ.trans (evalNorm nf)) (evalNorm (prependJNorm nf)) := by
  unfold prependJNorm
  rcases nf with ⟨c, d, w⟩
  dsimp only
  induction w with
  | nil =>
    refine ⟨trivial, ?_⟩
    dsimp [prependJGo, evalNorm, evalAlt]
    have hcomm : autJ.trans (if c then autS2 else MulEquiv.refl F) =
        (if c then autS2 else MulEquiv.refl F).trans autJ := by
      cases c
      · simp
      · rw [aut_eq_iff]; simp [autJ, autS2_gx, autS2_gy]
    have hmerge : autJ.trans (if d then autJ else MulEquiv.refl F) =
        if !d then autJ else MulEquiv.refl F := by
      cases d <;> simp [autJ2_eq_refl]
    have heq : autJ.trans (((if c then autS2 else MulEquiv.refl F).trans (MulEquiv.refl F)).trans
        (if d then autJ else MulEquiv.refl F)) =
      ((if c then autS2 else MulEquiv.refl F).trans (MulEquiv.refl F)).trans
        (if !d then autJ else MulEquiv.refl F) := by
      simp only [trans_refl_aut]
      calc autJ.trans ((if c then autS2 else MulEquiv.refl F).trans (if d then autJ else MulEquiv.refl F))
          = (autJ.trans (if c then autS2 else MulEquiv.refl F)).trans (if d then autJ else MulEquiv.refl F) := rfl
        _ = ((if c then autS2 else MulEquiv.refl F).trans autJ).trans (if d then autJ else MulEquiv.refl F) := by
            rw [hcomm]
        _ = (if c then autS2 else MulEquiv.refl F).trans (autJ.trans (if d then autJ else MulEquiv.refl F)) := rfl
        _ = (if c then autS2 else MulEquiv.refl F).trans (if !d then autJ else MulEquiv.refl F) := by rw [hmerge]
    rw [heq]; exact relInn_refl _
  | cons t ts ih =>
    obtain ⟨ih_red, ih_rel⟩ := ih
    have hexpand_rel : RelInn (autJ.trans (evalNorm ⟨c, d, t :: ts⟩))
        ((autJ.trans (tokAut t)).trans (evalNorm ⟨c, d, ts⟩)) := by
      have ht_c : RelInn ((if c then autS2 else MulEquiv.refl F).trans (tokAut t))
          ((tokAut t).trans (if c then autS2 else MulEquiv.refl F)) := by
        cases c
        · simp; exact relInn_refl _
        · apply relInn_symm
          rcases t with ⟨⟩ | (_ | _)
          · exact relInn_S2_comm _ (Or.inl rfl)
          · exact relInn_S2_comm _ (Or.inr (Or.inl rfl))
          · exact relInn_S2_comm _ (Or.inr (Or.inr (Or.inl rfl)))
      have hJ_c : autJ.trans (if c then autS2 else MulEquiv.refl F) =
          (if c then autS2 else MulEquiv.refl F).trans autJ := by
        cases c
        · simp
        · rw [aut_eq_iff]; simp [autJ, autS2_gx, autS2_gy]
      have hmid_rel : RelInn
          (autJ.trans ((if c then autS2 else MulEquiv.refl F).trans (tokAut t)))
          ((autJ.trans (tokAut t)).trans (if c then autS2 else MulEquiv.refl F)) := by
        have hrhs : (autJ.trans (tokAut t)).trans (if c then autS2 else MulEquiv.refl F) =
            autJ.trans ((tokAut t).trans (if c then autS2 else MulEquiv.refl F)) := rfl
        rw [hrhs]
        exact relInn_mul (φ₁ := autJ) (φ₂ := autJ) (relInn_refl autJ) ht_c
      have _ := hJ_c
      exact relInn_mul
        (φ₁ := (autJ.trans ((if c then autS2 else MulEquiv.refl F).trans (tokAut t))).trans (evalAlt ts))
        (φ₂ := (((autJ.trans (tokAut t)).trans (if c then autS2 else MulEquiv.refl F)).trans (evalAlt ts)))
        (relInn_mul
          (φ₁ := autJ.trans ((if c then autS2 else MulEquiv.refl F).trans (tokAut t)))
          (φ₂ := (autJ.trans (tokAut t)).trans (if c then autS2 else MulEquiv.refl F))
          hmid_rel (relInn_refl (evalAlt ts)))
        (relInn_refl _)
    rcases t with ⟨⟩ | (_ | _)
    · dsimp only [prependJGo, tokAut] at hexpand_rel ⊢
      have heq_JS : autJ.trans autS = autS2.trans (autS.trans autJ) := by
        rw [aut_eq_iff]; simp [autJ, autS2_gx, autS2_gy]
      obtain ⟨hred1, hrel1⟩ := prependTokNorm_spec (.inl ()) ih_red
      refine ⟨hred1, ?_⟩
      rw [heq_JS] at hexpand_rel
      have hstep2 : RelInn (autS2.trans ((autS.trans autJ).trans (evalNorm ⟨c, d, ts⟩)))
          (autS2.trans (evalNorm (prependTokNorm (.inl ()) (prependJGo c d ts)))) :=
        relInn_mul (φ₁ := autS2) (φ₂ := autS2) (relInn_refl autS2)
          (relInn_trans
            (relInn_mul (φ₁ := autS) (φ₂ := autS) (relInn_refl autS) ih_rel)
            hrel1)
      rw [evalNorm_flip_S2] at hstep2
      exact relInn_trans hexpand_rel hstep2
    · dsimp only [prependJGo, tokAut] at hexpand_rel ⊢
      have heq_JV : autJ.trans autV = autS2.trans (autS.trans (autV2.trans (autS.trans autJ))) := by
        rw [aut_eq_iff]
        simp only [MulEquiv.trans_apply, autJ, autInv1_gx, autInv1_gy, autV2, autV,
          autT_gx, autT_gy, autS_gx, autS_gy, autS2_gx, autS2_gy, map_mul, map_inv]
        exact ⟨by group, by group⟩
      obtain ⟨hr_a, hrel_a⟩ := prependTokNorm_spec (.inl ()) ih_red
      obtain ⟨hr_b, hrel_b⟩ := prependTokNorm_spec (.inr true) hr_a
      obtain ⟨hr_c, hrel_c⟩ := prependTokNorm_spec (.inl ()) hr_b
      refine ⟨hr_c, ?_⟩
      rw [heq_JV] at hexpand_rel
      set r3 := prependTokNorm (.inl ()) (prependTokNorm (.inr true)
        (prependTokNorm (.inl ()) (prependJGo c d ts)))
      have hchain : RelInn ((autS.trans (autV2.trans (autS.trans autJ))).trans (evalNorm ⟨c, d, ts⟩))
          (evalNorm r3) :=
        relInn_trans
          (relInn_mul (φ₁ := autS) (φ₂ := autS) (relInn_refl autS)
            (relInn_trans
              (relInn_mul (φ₁ := autV2) (φ₂ := autV2) (relInn_refl autV2)
                (relInn_trans
                  (relInn_mul (φ₁ := autS) (φ₂ := autS) (relInn_refl autS) ih_rel)
                  hrel_a))
              hrel_b))
          hrel_c
      have hstep2 : RelInn (autS2.trans ((autS.trans (autV2.trans (autS.trans autJ))).trans (evalNorm ⟨c, d, ts⟩)))
          (autS2.trans (evalNorm r3)) :=
        relInn_mul (φ₁ := autS2) (φ₂ := autS2) (relInn_refl autS2) hchain
      rw [evalNorm_flip_S2] at hstep2
      exact relInn_trans hexpand_rel hstep2
    · dsimp only [prependJGo, tokAut] at hexpand_rel ⊢
      have heq_JV2 : autJ.trans autV2 = autS2.trans (autS.trans (autV.trans (autS.trans autJ))) := by
        rw [aut_eq_iff]
        simp only [MulEquiv.trans_apply, autJ, autInv1_gx, autInv1_gy, autV2, autV,
          autT_gx, autT_gy, autS_gx, autS_gy, autS2_gx, autS2_gy, map_mul, map_inv]
        exact ⟨by group, by group⟩
      obtain ⟨hr_a, hrel_a⟩ := prependTokNorm_spec (.inl ()) ih_red
      obtain ⟨hr_b, hrel_b⟩ := prependTokNorm_spec (.inr false) hr_a
      obtain ⟨hr_c, hrel_c⟩ := prependTokNorm_spec (.inl ()) hr_b
      refine ⟨hr_c, ?_⟩
      rw [heq_JV2] at hexpand_rel
      set r3 := prependTokNorm (.inl ()) (prependTokNorm (.inr false)
        (prependTokNorm (.inl ()) (prependJGo c d ts)))
      have hchain : RelInn ((autS.trans (autV.trans (autS.trans autJ))).trans (evalNorm ⟨c, d, ts⟩))
          (evalNorm r3) :=
        relInn_trans
          (relInn_mul (φ₁ := autS) (φ₂ := autS) (relInn_refl autS)
            (relInn_trans
              (relInn_mul (φ₁ := autV) (φ₂ := autV) (relInn_refl autV)
                (relInn_trans
                  (relInn_mul (φ₁ := autS) (φ₂ := autS) (relInn_refl autS) ih_rel)
                  hrel_a))
              hrel_b))
          hrel_c
      have hstep2 : RelInn (autS2.trans ((autS.trans (autV.trans (autS.trans autJ))).trans (evalNorm ⟨c, d, ts⟩)))
          (autS2.trans (evalNorm r3)) :=
        relInn_mul (φ₁ := autS2) (φ₂ := autS2) (relInn_refl autS2) hchain
      rw [evalNorm_flip_S2] at hstep2
      exact relInn_trans hexpand_rel hstep2

/-- Closure of normal-form representability under left-multiplication by `ElemAut` and hence all `F ≃* F`. -/
private theorem exists_normAut (φ : F ≃* F) :
    ∃ nf : NormAut, IsAltReduced nf.w ∧ RelInn φ (evalNorm nf) := by
  -- Show the set of `α` that can be prepended onto ANY normalized `nf` is closed under `.trans`, `1`, `.symm`!
  let Good (α : F ≃* F) : Prop :=
    ∀ nf : NormAut, IsAltReduced nf.w →
      ∃ nf' : NormAut, IsAltReduced nf'.w ∧ RelInn (α.trans (evalNorm nf)) (evalNorm nf')
  have hGood_S : Good autS := fun nf hr => ⟨_, prependTokNorm_spec (.inl ()) hr⟩
  have hGood_V : Good autV := fun nf hr => ⟨_, prependTokNorm_spec (.inr false) hr⟩
  have hGood_V2 : Good autV2 := fun nf hr => ⟨_, prependTokNorm_spec (.inr true) hr⟩
  have hGood_J : Good autJ := fun nf _ => ⟨_, prependJNorm_spec⟩
  have hGood_S2 : Good autS2 := by
    intro nf hr
    obtain ⟨nf1, hr1, hrel1⟩ := hGood_S nf hr
    obtain ⟨nf2, hr2, hrel2⟩ := hGood_S nf1 hr1
    refine ⟨nf2, hr2, ?_⟩
    have ha : autS2.trans (evalNorm nf) = autS.trans (autS.trans (evalNorm nf)) := rfl
    rw [ha]
    exact relInn_trans (relInn_mul (relInn_refl autS) hrel1) hrel2
  have hGood_one : Good 1 := fun nf hr => ⟨nf, hr, relInn_refl _⟩
  have hGood_mul : ∀ {α β : F ≃* F}, Good α → Good β → Good (α.trans β) := by
    intro α β hα hβ nf hr
    obtain ⟨nf1, hr1, hrel1⟩ := hβ nf hr
    obtain ⟨nf2, hr2, hrel2⟩ := hα nf1 hr1
    refine ⟨nf2, hr2, ?_⟩
    have ha : (α.trans β).trans (evalNorm nf) = α.trans (β.trans (evalNorm nf)) := rfl
    rw [ha]
    exact relInn_trans (relInn_mul (relInn_refl α) hrel1) hrel2
  -- Check `autT = autV.trans (autS.trans autS2)`!
  have hT_eq : autT = autV.trans (autS.trans autS2) := by
    rw [aut_eq_iff]; simp [autV, autS2_gx, autS2_gy]
  have hGood_T : Good autT := by
    rw [hT_eq]; exact hGood_mul hGood_V (hGood_mul hGood_S hGood_S2)
  have hGood_swap : Good autSwap := by
    rw [autSwap_eq_SJ]; exact hGood_mul hGood_S hGood_J
  have hGood_inv0 : Good autInv0 := by
    rw [autInv0_eq_JS2]; exact hGood_mul hGood_J hGood_S2
  have hGood_mul01 : Good autMul01 := by
    rw [autMul01_eq_swap_T_swap]; exact hGood_mul hGood_swap (hGood_mul hGood_T hGood_swap)
  have hGood_mul01_inv : Good autMul01.symm := by
    have heq : autMul01.symm = autInv1.trans (autMul01.trans autInv1) := by
      rw [aut_eq_iff]; simp [autInv1]
    rw [heq]; exact hGood_mul hGood_J (hGood_mul hGood_mul01 hGood_J)
  let Ggood : Subgroup (F ≃* F) :=
    { carrier := { α | Good α ∧ Good α.symm }
      one_mem' := ⟨hGood_one, hGood_one⟩
      mul_mem' := by
        intro α β hα hβ
        have hmul_eq : α * β = β.trans α := rfl
        have hinv_eq : (α * β).symm = α.symm.trans β.symm := rfl
        exact ⟨by rw [hmul_eq]; exact hGood_mul hβ.1 hα.1,
               by rw [hinv_eq]; exact hGood_mul hα.2 hβ.2⟩
      inv_mem' := by
        intro α hα
        exact ⟨hα.2, hα.1⟩ }
  have hle : ElemAut ≤ Ggood := by
    apply (Subgroup.closure_le _).mpr
    intro α hα
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hα
    rcases hα with rfl | rfl | rfl
    · have hs : autSwap.symm = autSwap := by rw [aut_eq_iff]; simp [autSwap]
      exact ⟨hGood_swap, by rw [hs]; exact hGood_swap⟩
    · have hi : autInv0.symm = autInv0 := by rw [aut_eq_iff]; simp [autInv0]
      exact ⟨hGood_inv0, by rw [hi]; exact hGood_inv0⟩
    · exact ⟨hGood_mul01, hGood_mul01_inv⟩
  have hmem : φ ∈ Ggood := hle (by rw [elemAut_eq_top]; exact Subgroup.mem_top φ)
  obtain ⟨nf, hr, hrel⟩ := hmem.1 ⟨false, false, []⟩ trivial
  refine ⟨nf, hr, ?_⟩
  have hid : evalNorm ⟨false, false, []⟩ = MulEquiv.refl F := rfl
  have hφ_id : φ.trans (evalNorm ⟨false, false, []⟩) = φ := by rw [hid]; rfl
  rwa [hφ_id] at hrel

/-! ### Positive-Cone `(1, -1)` Ping-Pong in `PSL₂(ℤ)` -/

private theorem abMat_autS : abMat autS = !![0, 1; -1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abMat, gx, gy, Bluepug.expSum_inv, Bluepug.expSum_of]

private theorem abMat_autT : abMat autT = !![1, 1; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abMat, gx, gy, Bluepug.expSum_mul, Bluepug.expSum_of]

private theorem abMat_autV : abMat autV = !![0, 1; -1, -1] := by
  rw [autV, abMat_trans, abMat_autS, abMat_autT]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem abMat_autV2 : abMat autV2 = !![-1, -1; 1, 0] := by
  rw [autV2, abMat_trans, abMat_autV]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem abMat_autS2 : abMat autS2 = -1 := by
  rw [autS2, abMat_trans, abMat_autS]
  ext i j; fin_cases i <;> fin_cases j <;> decide

private theorem abMat_autJ : abMat autJ = !![1, 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [abMat, autJ, gx, gy, Bluepug.expSum_inv, Bluepug.expSum_of]

private theorem evalAlt_append (xs ys : List AltTok) :
    evalAlt (xs ++ ys) = (evalAlt xs).trans (evalAlt ys) := by
  induction xs with
  | nil => simp [evalAlt]
  | cons x xs ih => simp [evalAlt, ih]; rfl

private theorem isAltReduced_sub {a : AltTok} {mid : List AltTok} {b : AltTok}
    (h : IsAltReduced (a :: (mid ++ [b]))) : IsAltReduced mid := by
  have htail : ∀ (x : AltTok) (L : List AltTok), IsAltReduced (x :: L) → IsAltReduced L := by
    intro x L hx
    rcases L with _ | ⟨y, rest⟩
    · trivial
    · rcases x with ⟨⟩ | _ <;> rcases y with ⟨⟩ | _
      · exact False.elim hx
      · exact hx
      · exact hx
      · exact False.elim hx
  have h1 := htail a (mid ++ [b]) h
  clear h
  induction mid with
  | nil => trivial
  | cons u us ih =>
    rcases us with _ | ⟨v, vs⟩
    · trivial
    · rcases u with ⟨⟩ | _ <;> rcases v with ⟨⟩ | _
      · exact False.elim h1
      · exact ih (htail (.inl ()) _ h1)
      · exact ih (htail _ _ h1)
      · exact False.elim h1

private def InConeMonoid (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  1 ≤ M 0 0 ∧ M 0 1 ≤ 0 ∧ M 1 0 ≤ 0 ∧ 1 ≤ M 1 1 ∧ M 0 1 + M 1 0 ≤ -1

private theorem inConeMonoid_mul {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (h1 : InConeMonoid M₁) (h2 : InConeMonoid M₂) :
    InConeMonoid (M₁ * M₂) := by
  obtain ⟨ha1, hb1, hc1, hd1, hs1⟩ := h1
  obtain ⟨ha2, hb2, hc2, hd2, hs2⟩ := h2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith

private theorem cone_step_blocks :
    ∀ (L : List AltTok),
      IsAltReduced L →
      L ≠ [] →
      (∃ rest, L = .inl () :: rest) →
      (∃ init b, L = init ++ [.inr b]) →
      ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ InConeMonoid (s • abMat (evalAlt L)) := by
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    intro hred _ ⟨rest, hhead⟩ ⟨init, blast, hlast⟩
    subst hhead
    rcases rest with _ | ⟨t2, tail⟩
    · have := congrArg List.getLast? hlast
      simp at this
    · rcases t2 with ⟨⟩ | b1
      · exact False.elim hred
      · have hpair_cone : ∃ s₀ : ℤ, (s₀ = 1 ∨ s₀ = -1) ∧
            InConeMonoid (s₀ • abMat (evalAlt [.inl (), .inr b1])) := by
          cases b1
          · refine ⟨-1, Or.inr rfl, ?_⟩
            have hM : abMat (evalAlt [.inl (), .inr false]) = !![-1, 0; 1, -1] := by
              simp only [evalAlt, tokAut, trans_refl_aut, abMat_trans, abMat_autV, abMat_autS]
              ext i j; fin_cases i <;> fin_cases j <;> decide
            rw [hM]; unfold InConeMonoid; decide
          · refine ⟨1, Or.inl rfl, ?_⟩
            have hM : abMat (evalAlt [.inl (), .inr true]) = !![1, -1; 0, 1] := by
              simp only [evalAlt, tokAut, trans_refl_aut, abMat_trans, abMat_autV2, abMat_autS]
              ext i j; fin_cases i <;> fin_cases j <;> decide
            rw [hM]; unfold InConeMonoid; decide
        rcases tail with _ | ⟨t3, tail2⟩
        · exact hpair_cone
        · have hred_sub : IsAltReduced (.inr b1 :: t3 :: tail2) := hred
          rcases t3 with ⟨⟩ | _
          · let L' := .inl () :: tail2
            have hred' : IsAltReduced L' := hred_sub
            have hlast' : ∃ init' b', L' = init' ++ [.inr b'] := by
              rcases List.eq_nil_or_concat L' with hnil | ⟨init', z, hcat⟩
              · simp [L'] at hnil
              · rw [List.concat_eq_append] at hcat
                have heq_end : .inl () :: .inr b1 :: (init' ++ [z]) = init ++ [.inr blast] := by
                  rw [← hcat]; exact hlast
                have hrev := congrArg List.reverse heq_end
                simp at hrev
                rw [hrev.1] at hcat
                exact ⟨init', blast, hcat⟩
            have hL'_lt : L'.length < n := by simp [L'] at hlen ⊢; omega
            have hL'_ne : L' ≠ [] := by simp [L']
            obtain ⟨s', hs', hcone'⟩ :=
              ih L'.length hL'_lt L' rfl hred' hL'_ne ⟨tail2, rfl⟩ hlast'
            obtain ⟨s₀, hs₀, hcone0⟩ := hpair_cone
            refine ⟨s' * s₀, ?_, ?_⟩
            · rcases hs' with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> simp
            · have heval : abMat (evalAlt (.inl () :: .inr b1 :: L')) =
                  abMat (evalAlt L') * abMat (evalAlt [.inl (), .inr b1]) := by
                have hsp : (.inl () :: .inr b1 :: L') = [.inl (), .inr b1] ++ L' := rfl
                rw [hsp, evalAlt_append, abMat_trans]
              have hsmul : (s' * s₀) • (abMat (evalAlt L') * abMat (evalAlt [.inl (), .inr b1])) =
                  (s' • abMat (evalAlt L')) * (s₀ • abMat (evalAlt [.inl (), .inr b1])) := by
                ext i j
                simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
                ring
              change InConeMonoid ((s' * s₀) • abMat (evalAlt (.inl () :: .inr b1 :: L')))
              rw [heval, hsmul]
              exact inConeMonoid_mul hcone' hcone0
          · exact False.elim hred_sub

private theorem not_pm_one_of_cone {M : Matrix (Fin 2) (Fin 2) ℤ} {s : ℤ}
    (hs : s = 1 ∨ s = -1) (hc : InConeMonoid (s • M)) :
    ¬ (M = 1 ∨ M = -1) := by
  rintro (rfl | rfl) <;> rcases hs with rfl | rfl <;>
    (unfold InConeMonoid at hc; revert hc; decide)

private def AltSeam : AltTok → AltTok → Prop
  | .inl (), .inr _ => True
  | .inr _, .inl () => True
  | _, _ => False

private theorem isAltReduced_append_right :
    ∀ (init : List AltTok) (b a : AltTok),
      IsAltReduced (init ++ [b]) →
      AltSeam b a →
      IsAltReduced ((init ++ [b]) ++ [a])
  | [], b, a, _, hseam => by
    rcases b with ⟨⟩ | _ <;> rcases a with ⟨⟩ | _ <;> simp_all [IsAltReduced, AltSeam]
  | [u], b, a, hmid, hseam => by
    dsimp at hmid ⊢
    rcases u with ⟨⟩ | _ <;> rcases b with ⟨⟩ | _ <;> rcases a with ⟨⟩ | _ <;>
      simp_all [IsAltReduced, AltSeam]
  | u :: v :: vs, b, a, hmid, hseam => by
    have hsub : IsAltReduced ((v :: vs) ++ [b]) := by
      dsimp at hmid
      rcases u with ⟨⟩ | _ <;> rcases v with ⟨⟩ | _
      · exact False.elim hmid
      · exact hmid
      · exact hmid
      · exact False.elim hmid
    have ih_res := isAltReduced_append_right (v :: vs) b a hsub hseam
    dsimp [List.cons_append] at hmid ⊢
    rcases u with ⟨⟩ | _ <;> rcases v with ⟨⟩ | _
    · exact False.elim hmid
    · exact ih_res
    · exact ih_res
    · exact False.elim hmid

private theorem isAltReduced_append_tok {mid : List AltTok} {a b : AltTok}
    (h1 : IsAltReduced (a :: mid))
    (hlast : ∃ init, mid = init ++ [b])
    (hseam : AltSeam b a) :
    IsAltReduced (mid ++ [a]) := by
  have hmid : IsAltReduced mid := by
    rcases mid with _ | ⟨y, rest⟩
    · trivial
    · rcases a with ⟨⟩ | _ <;> rcases y with ⟨⟩ | _
      · exact False.elim h1
      · exact h1
      · exact h1
      · exact False.elim h1
  obtain ⟨init, rfl⟩ := hlast
  exact isAltReduced_append_right init b a hmid hseam

set_option maxHeartbeats 800000 in
/-- Any `IsAltReduced` word `w` whose abelianized matrix is `±1` must be empty. -/
private theorem altReduced_eq_nil_of_abMat_pm_one :
    ∀ (w : List AltTok),
      IsAltReduced w →
      (abMat (evalAlt w) = 1 ∨ abMat (evalAlt w) = -1) →
      w = [] := by
  intro w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    intro hred hpm
    rcases w with _ | ⟨t1, rest⟩
    · rfl
    · exfalso
      rcases rest with _ | ⟨t2, tail⟩
      · -- Singleton `[t1]`: none of `M_S, M_V, M_V2` equals `1` or `-1`
        rcases t1 with ⟨⟩ | (_ | _) <;> (
          simp only [evalAlt, tokAut, trans_refl_aut, abMat_autS, abMat_autV, abMat_autV2] at hpm
          rcases hpm with h | h <;> (have h01 := congrFun (congrFun h 0) 1; revert h01; decide))
      · -- `w = t1 :: t2 :: tail` has a last element `tlast`: write `t2 :: tail = mid ++ [tlast]`
        rcases hcat : List.eq_nil_or_concat (t2 :: tail) with hnil | ⟨mid, tlast, hmid_eq⟩
        · simp at hnil
        · clear hcat
          rw [List.concat_eq_append] at hmid_eq
          have hw_eq : t1 :: t2 :: tail = t1 :: (mid ++ [tlast]) := congrArg (List.cons t1) hmid_eq
          have hmid_red : IsAltReduced mid := isAltReduced_sub (by rwa [← hw_eq])
          have hmid_len : mid.length < (t1 :: t2 :: tail).length := by
            have := congrArg List.length hmid_eq
            simp at this ⊢; omega
          have heval_w : abMat (evalAlt (t1 :: t2 :: tail)) =
              abMat (tokAut tlast) * abMat (evalAlt mid) * abMat (tokAut t1) := by
            rw [hw_eq]
            have hsp : t1 :: (mid ++ [tlast]) = [t1] ++ (mid ++ [tlast]) := rfl
            rw [hsp, evalAlt_append, evalAlt_append, abMat_trans, abMat_trans]
            have hs1 : evalAlt [t1] = tokAut t1 := by simp [evalAlt]
            have hs2 : evalAlt [tlast] = tokAut tlast := by simp [evalAlt]
            rw [hs1, hs2, Matrix.mul_assoc]
          rcases t1 with ⟨⟩ | b1 <;> rcases tlast with ⟨⟩ | blast
          · -- `t1 = .inl (), tlast = .inl ()`: `(-M_S) * (M_S * M_mid * M_S) * M_S = -M_mid`
            have hMS_sq : abMat autS * abMat autS = -1 := by
              rw [abMat_autS]; ext i j; fin_cases i <;> fin_cases j <;> decide
            have hmid_pm : abMat (evalAlt mid) = 1 ∨ abMat (evalAlt mid) = -1 := by
              dsimp [tokAut] at heval_w
              have hconj : abMat autS * abMat (evalAlt ( .inl () :: t2 :: tail )) * abMat autS =
                  abMat (evalAlt mid) := by
                calc abMat autS * abMat (evalAlt (.inl () :: t2 :: tail)) * abMat autS
                    = (abMat autS * abMat autS) * abMat (evalAlt mid) * (abMat autS * abMat autS) := by
                        rw [heval_w]; simp only [Matrix.mul_assoc]
                  _ = (-1) * abMat (evalAlt mid) * (-1) := by rw [hMS_sq]
                  _ = -(-abMat (evalAlt mid)) := by
                        rw [Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.mul_one]
                  _ = abMat (evalAlt mid) := _root_.neg_neg _
              rcases hpm with h | h
              · right; rw [← hconj, h]; simpa using hMS_sq
              · left; rw [← hconj, h]
                calc abMat autS * (-1) * abMat autS
                    = -(abMat autS * abMat autS) := by rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
                  _ = -(-1) := by rw [hMS_sq]
                  _ = 1 := _root_.neg_neg _
            have hmid_nil := ih mid.length (by rw [← hlen]; exact hmid_len) mid rfl hmid_red hmid_pm
            subst hmid_nil
            rw [hw_eq] at hred
            exact hred
          · -- `t1 = .inl (), tlast = .inr blast`: directly in `cone_step_blocks`!
            obtain ⟨s, hs, hcone⟩ := cone_step_blocks (.inl () :: t2 :: tail) hred (by simp)
              ⟨t2 :: tail, rfl⟩ ⟨.inl () :: mid, blast, by simp [hw_eq]⟩
            exact not_pm_one_of_cone hs hcone hpm
          · -- `t1 = .inr b1, tlast = .inl ()`: rotate 1 step to `(t2 :: tail) ++ [.inr b1]`!
            let w' := (t2 :: tail) ++ [.inr b1]
            have hw'_red : IsAltReduced w' :=
              isAltReduced_append_tok hred ⟨mid, hmid_eq⟩ trivial
            have hw'_head : ∃ rest', w' = .inl () :: rest' := by
              rcases t2 with ⟨⟩ | _
              · exact ⟨tail ++ [.inr b1], rfl⟩
              · exact False.elim hred
            have hw'_pm : abMat (evalAlt w') = 1 ∨ abMat (evalAlt w') = -1 := by
              have hw'_eval : abMat (evalAlt w') =
                  abMat (tokAut (.inr b1)) * abMat (evalAlt (t2 :: tail)) := by
                have h1 : evalAlt w' = (evalAlt (t2 :: tail)).trans (evalAlt [.inr b1]) :=
                  evalAlt_append (t2 :: tail) [.inr b1]
                have hs : evalAlt [.inr b1] = tokAut (.inr b1) := by simp [evalAlt]
                rw [h1, hs, abMat_trans]
              have hw_eval2 : abMat (evalAlt (.inr b1 :: t2 :: tail)) =
                  abMat (evalAlt (t2 :: tail)) * abMat (tokAut (.inr b1)) := by
                change abMat ((tokAut (.inr b1)).trans (evalAlt (t2 :: tail))) = _
                rw [abMat_trans]
              have hinv_V : abMat (tokAut (.inr (!b1))) * abMat (tokAut (.inr b1)) = 1 ∧
                  abMat (tokAut (.inr b1)) * abMat (tokAut (.inr (!b1))) = 1 := by
                cases b1 <;> (
                  simp only [Bool.not_false, Bool.not_true, tokAut, abMat_autV, abMat_autV2]
                  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide))
              have hconj : abMat (evalAlt w') =
                  abMat (tokAut (.inr b1)) * abMat (evalAlt (.inr b1 :: t2 :: tail)) *
                    abMat (tokAut (.inr (!b1))) := by
                rw [hw_eval2, hw'_eval, Matrix.mul_assoc, Matrix.mul_assoc, hinv_V.2, Matrix.mul_one]
              rcases hpm with h | h
              · left; rw [hconj, h, Matrix.mul_one, hinv_V.2]
              · right; rw [hconj, h]
                calc abMat (tokAut (.inr b1)) * (-1) * abMat (tokAut (.inr (!b1)))
                    = -(abMat (tokAut (.inr b1)) * abMat (tokAut (.inr (!b1)))) := by
                        rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
                  _ = -1 := by rw [hinv_V.2]
            obtain ⟨s, hs, hcone⟩ := cone_step_blocks w' hw'_red (by simp [w']) hw'_head ⟨t2 :: tail, b1, rfl⟩
            exact not_pm_one_of_cone hs hcone hw'_pm
          · -- `t1 = .inr b1, tlast = .inr blast`
            by_cases hb : b1 = blast
            · subst hb
              -- `mid` cannot be `[]` (else `[.inr b1, .inr b1]` violates `IsAltReduced`)
              rcases mid with _ | ⟨m0, mrest⟩
              · rw [hw_eq] at hred; exact hred
              · have hm0_inl : m0 = .inl () := by
                  rw [hw_eq] at hred
                  rcases m0 with ⟨⟩ | _
                  · rfl
                  · exact False.elim hred
                subst hm0_inl
                let w' := .inr (!b1) :: .inl () :: mrest
                have hw'_red : IsAltReduced w' := hmid_red
                have hw'_len : w'.length < n := by
                  rw [← hlen, hw_eq]; simp [w']
                have hprod_V : abMat (tokAut (.inr b1)) * abMat (tokAut (.inr b1)) =
                    abMat (tokAut (.inr (!b1))) := by
                  cases b1 <;> (
                    simp only [Bool.not_false, Bool.not_true, tokAut, abMat_autV, abMat_autV2]
                    ext i j; fin_cases i <;> fin_cases j <;> decide)
                have hinv_V : abMat (tokAut (.inr (!b1))) * abMat (tokAut (.inr b1)) = 1 ∧
                    abMat (tokAut (.inr b1)) * abMat (tokAut (.inr (!b1))) = 1 := by
                  cases b1 <;> (
                    simp only [Bool.not_false, Bool.not_true, tokAut, abMat_autV, abMat_autV2]
                    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide))
                have hw'_pm : abMat (evalAlt w') = 1 ∨ abMat (evalAlt w') = -1 := by
                  have hw'_eval : abMat (evalAlt w') =
                      abMat (evalAlt (.inl () :: mrest)) * abMat (tokAut (.inr (!b1))) := by
                    change abMat ((tokAut (.inr (!b1))).trans (evalAlt (.inl () :: mrest))) = _
                    rw [abMat_trans]
                  have hconj : abMat (tokAut (.inr (!b1))) *
                      abMat (evalAlt (.inr b1 :: t2 :: tail)) * abMat (tokAut (.inr b1)) =
                      abMat (evalAlt w') := by
                    rw [heval_w, hw'_eval]
                    calc abMat (tokAut (.inr (!b1))) *
                          (abMat (tokAut (.inr b1)) * abMat (evalAlt (.inl () :: mrest)) * abMat (tokAut (.inr b1))) *
                          abMat (tokAut (.inr b1))
                        = (abMat (tokAut (.inr (!b1))) * abMat (tokAut (.inr b1))) *
                            abMat (evalAlt (.inl () :: mrest)) *
                            (abMat (tokAut (.inr b1)) * abMat (tokAut (.inr b1))) := by
                            simp only [Matrix.mul_assoc]
                      _ = abMat (evalAlt (.inl () :: mrest)) * abMat (tokAut (.inr (!b1))) := by
                            rw [hinv_V.1, hprod_V, Matrix.one_mul]
                  rcases hpm with h | h
                  · left; rw [← hconj, h, Matrix.mul_one, hinv_V.1]
                  · right; rw [← hconj, h]
                    calc abMat (tokAut (.inr (!b1))) * (-1) * abMat (tokAut (.inr b1))
                        = -(abMat (tokAut (.inr (!b1))) * abMat (tokAut (.inr b1))) := by
                            rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
                      _ = -1 := by rw [hinv_V.1]
                have hnil := ih w'.length hw'_len w' rfl hw'_red hw'_pm
                simp [w'] at hnil
            · -- `b1 ≠ blast` (`blast = !b1`): `tokAut tlast` and `tokAut t1` are inverse matrices!
              have hblast : blast = !b1 := by cases b1 <;> cases blast <;> simp_all
              subst hblast
              have hinv_V : abMat (tokAut (.inr (!b1))) * abMat (tokAut (.inr b1)) = 1 ∧
                  abMat (tokAut (.inr b1)) * abMat (tokAut (.inr (!b1))) = 1 := by
                cases b1 <;> (
                  simp only [Bool.not_false, Bool.not_true, tokAut, abMat_autV, abMat_autV2]
                  constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> decide))
              have hmid_pm : abMat (evalAlt mid) = 1 ∨ abMat (evalAlt mid) = -1 := by
                have hconj : abMat (tokAut (.inr b1)) *
                    abMat (evalAlt (.inr b1 :: t2 :: tail)) * abMat (tokAut (.inr (!b1))) =
                    abMat (evalAlt mid) := by
                  rw [heval_w]
                  calc abMat (tokAut (.inr b1)) *
                        (abMat (tokAut (.inr (!b1))) * abMat (evalAlt mid) * abMat (tokAut (.inr b1))) *
                        abMat (tokAut (.inr (!b1)))
                      = (abMat (tokAut (.inr b1)) * abMat (tokAut (.inr (!b1)))) *
                          abMat (evalAlt mid) *
                          (abMat (tokAut (.inr b1)) * abMat (tokAut (.inr (!b1)))) := by
                          simp only [Matrix.mul_assoc]
                    _ = abMat (evalAlt mid) := by rw [hinv_V.2, Matrix.one_mul, Matrix.mul_one]
                rcases hpm with h | h
                · left; rw [← hconj, h, Matrix.mul_one, hinv_V.2]
                · right; rw [← hconj, h]
                  calc abMat (tokAut (.inr b1)) * (-1) * abMat (tokAut (.inr (!b1)))
                      = -(abMat (tokAut (.inr b1)) * abMat (tokAut (.inr (!b1)))) := by
                          rw [Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul]
                    _ = -1 := by rw [hinv_V.2]
              have hmid_nil := ih mid.length (by rw [← hlen]; exact hmid_len) mid rfl hmid_red hmid_pm
              subst hmid_nil
              rw [hw_eq] at hred
              exact hred

private theorem det_abMat_evalAlt : ∀ (w : List AltTok), (abMat (evalAlt w)).det = 1
  | [] => by simp [evalAlt]
  | t :: ts => by
    rw [evalAlt, abMat_trans, Matrix.det_mul, det_abMat_evalAlt ts, one_mul]
    rcases t with ⟨⟩ | (_ | _)
    · dsimp [tokAut]; rw [abMat_autS]; decide
    · dsimp [tokAut]; rw [abMat_autV]; decide
    · dsimp [tokAut]; rw [abMat_autV2]; decide

/-- **Nielsen's Kernel Theorem (`ker(Aut(F₂) → GL₂(ℤ)) = Inn(F₂)`):**
Every automorphism of `FreeGroup (Fin 2)` inducing the identity matrix on `ℤ²` is inner. -/
theorem isInner_of_abMat_eq_one {φ : F ≃* F} (h : abMat φ = 1) : IsInner φ := by
  obtain ⟨nf, hr, hrel⟩ := exists_normAut φ
  have hM : abMat (evalNorm nf) = 1 := by
    rw [← abMat_eq_of_relInn hrel, h]
  -- Check determinant to force `nf.d = false`
  have hdet : (abMat (evalNorm nf)).det = 1 := by rw [hM]; decide
  unfold evalNorm at hdet hM
  rw [abMat_trans, abMat_trans, Matrix.det_mul, Matrix.det_mul, det_abMat_evalAlt] at hdet
  have hdet_c : (abMat (if nf.c then autS2 else MulEquiv.refl F)).det = 1 := by
    cases nf.c
    · simp
    · simp only [↓reduceIte, abMat_autS2]; decide
  rw [hdet_c] at hdet
  have hd_false : nf.d = false := by
    cases hnd : nf.d
    · rfl
    · rw [hnd] at hdet
      simp only [↓reduceIte, abMat_autJ, mul_one] at hdet
      revert hdet; decide
  rw [hd_false] at hM
  simp only [Bool.false_eq_true, ↓reduceIte, trans_refl_aut] at hM
  rw [abMat_trans] at hM
  have hw_pm : abMat (evalAlt nf.w) = 1 ∨ abMat (evalAlt nf.w) = -1 := by
    cases hnc : nf.c
    · rw [hnc] at hM; simp at hM; exact Or.inl hM
    · rw [hnc] at hM; simp only [↓reduceIte, abMat_autS2, Matrix.mul_neg, Matrix.mul_one] at hM
      right
      calc abMat (evalAlt nf.w) = -(-abMat (evalAlt nf.w)) := (neg_neg _).symm
        _ = -1 := by rw [hM]
  have hw_nil : nf.w = [] := altReduced_eq_nil_of_abMat_pm_one nf.w hr hw_pm
  rw [hw_nil] at hM
  simp only [evalAlt, abMat_refl, Matrix.one_mul] at hM
  have hc_false : nf.c = false := by
    cases hnc : nf.c
    · rfl
    · rw [hnc] at hM
      simp only [↓reduceIte, abMat_autS2] at hM
      have h00 := congrFun (congrFun hM 0) 0
      revert h00; decide
  have hnf_refl : evalNorm nf = MulEquiv.refl F := by
    rcases nf with ⟨c, d, w⟩
    dsimp at hd_false hc_false hw_nil
    subst hd_false; subst hc_false; subst hw_nil
    rfl
  rw [hnf_refl] at hrel
  simpa [RelInn] using hrel

theorem isInner_iff_abMat_eq_one (φ : F ≃* F) : IsInner φ ↔ abMat φ = 1 :=
  ⟨abMat_eq_of_isInner, isInner_of_abMat_eq_one⟩

/-! ## Section 5: `primitive_conj_of_expSum` & Unconditional Slope-Primitive Lemmas -/

def IsPrimitive (w : F) : Prop :=
  ∃ φ : F ≃* F, φ (FreeGroup.of 0) = w

private theorem det_abMat_unit (φ : F ≃* F) :
    (abMat φ).det = 1 ∨ (abMat φ).det = -1 := by
  have hmul : abMat φ * abMat φ.symm = 1 := by
    rw [← abMat_trans]
    have heq : φ.symm.trans φ = MulEquiv.refl F := by ext w; simp
    rw [heq, abMat_refl]
  have hdet : (abMat φ).det * (abMat φ.symm).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact Int.eq_one_or_neg_one_of_mul_eq_one hdet

private def autShearY (k : ℤ) : F ≃* F :=
  autOf gx (gy * gx ^ (-k)) gx (gy * gx ^ k)
    (by simp [gx, gy])
    (by
      have h1 : FreeGroup.lift ![gx, gy * gx ^ k] (gx ^ (-k)) = gx ^ (-k) := by
        rw [map_zpow]; simp [gx]
      simp only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_zero]
      change (gy * gx ^ k) * FreeGroup.lift ![gx, gy * gx ^ k] (gx ^ (-k)) = gy
      rw [h1]; group)
    (by simp [gx, gy])
    (by
      have h1 : FreeGroup.lift ![gx, gy * gx ^ (-k)] (gx ^ k) = gx ^ k := by
        rw [map_zpow]; simp [gx]
      simp only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_zero]
      change (gy * gx ^ (-k)) * FreeGroup.lift ![gx, gy * gx ^ (-k)] (gx ^ k) = gy
      rw [h1]; group)

private theorem expSum_pow_local (i : Fin 2) (w : F) (m : ℕ) :
    Bluepug.expSum i (w ^ m) = (m : ℤ) * Bluepug.expSum i w := by
  induction m with
  | zero =>
    rw [pow_zero, expSum_one_local]
    ring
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

/-- **Nielsen's Primitive Uniqueness Theorem (`T4.01`):**
Two primitive elements of `FreeGroup (Fin 2)` with identical `(expSum 0, expSum 1)` are conjugate. -/
theorem primitive_conj_of_expSum (u v : F)
    (hu : IsPrimitive u) (hv : IsPrimitive v)
    (h0 : Bluepug.expSum 0 u = Bluepug.expSum 0 v)
    (h1 : Bluepug.expSum 1 u = Bluepug.expSum 1 v) :
    IsConj u v := by
  obtain ⟨φ₁, hφ₁⟩ := hu
  obtain ⟨φ₂₀, hφ₂₀⟩ := hv
  -- Match determinant signs using `autJ` (`x ↦ x, y ↦ y⁻¹`) if needed
  let φ₂ : F ≃* F :=
    if (abMat φ₁).det = (abMat φ₂₀).det then φ₂₀ else autJ.trans φ₂₀
  have hφ₂ : φ₂ gx = v := by
    dsimp [φ₂]
    split_ifs
    · exact hφ₂₀
    · simp [autJ, gx, hφ₂₀]
  have hdet_eq : (abMat φ₁).det = (abMat φ₂).det := by
    dsimp [φ₂]
    split_ifs with heq
    · exact heq
    · rw [abMat_trans, Matrix.det_mul, abMat_autJ]
      have hdJ : (!![1, (0 : ℤ); 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).det = -1 := by decide
      rw [hdJ]
      rcases det_abMat_unit φ₁ with h1' | h1' <;> rcases det_abMat_unit φ₂₀ with h2' | h2' <;> omega
  set a := Bluepug.expSum 0 u
  set c := Bluepug.expSum 1 u
  set b₁ := Bluepug.expSum 0 (φ₁ gy)
  set d₁ := Bluepug.expSum 1 (φ₁ gy)
  set b₂ := Bluepug.expSum 0 (φ₂ gy)
  set d₂ := Bluepug.expSum 1 (φ₂ gy)
  have hφ₁_gx : φ₁ gx = u := hφ₁
  have hdet1 : (abMat φ₁).det = a * d₁ - b₁ * c := by
    simp [abMat, Matrix.det_fin_two, hφ₁_gx, a, c, b₁, d₁]
  have hdet2 : (abMat φ₂).det = a * d₂ - b₂ * c := by
    simp [abMat, Matrix.det_fin_two, hφ₂, ← h0, ← h1, a, c, b₂, d₂]
  set ε := (abMat φ₁).det
  have hε_sq : ε * ε = 1 := by
    rcases det_abMat_unit φ₁ with h | h <;> (dsimp [ε]; rw [h]; ring)
  let k : ℤ := ε * (d₁ * (b₂ - b₁) - b₁ * (d₂ - d₁))
  have hk_b : b₂ - k * a = b₁ := by
    have heq_det : a * d₁ - b₁ * c = a * d₂ - b₂ * c := hdet1.symm.trans (hdet_eq.trans hdet2)
    have hε_def : ε = a * d₁ - b₁ * c := hdet1
    dsimp [k]
    calc b₂ - ε * (d₁ * (b₂ - b₁) - b₁ * (d₂ - d₁)) * a
        = b₂ - ε * (d₁ * a * (b₂ - b₁) - b₁ * (a * (d₂ - d₁))) := by ring
      _ = b₂ - ε * (d₁ * a * (b₂ - b₁) - b₁ * (c * (b₂ - b₁))) := by
            have had : a * (d₂ - d₁) = c * (b₂ - b₁) := by linarith
            rw [had]
      _ = b₂ - (ε * (a * d₁ - b₁ * c)) * (b₂ - b₁) := by ring
      _ = b₂ - (ε * ε) * (b₂ - b₁) := by rw [← hε_def]
      _ = b₁ := by rw [hε_sq]; ring
  have hk_d : d₂ - k * c = d₁ := by
    have heq_det : a * d₁ - b₁ * c = a * d₂ - b₂ * c := hdet1.symm.trans (hdet_eq.trans hdet2)
    have hε_def : ε = a * d₁ - b₁ * c := hdet1
    dsimp [k]
    calc d₂ - ε * (d₁ * (b₂ - b₁) - b₁ * (d₂ - d₁)) * c
        = d₂ - ε * (d₁ * (c * (b₂ - b₁)) - b₁ * c * (d₂ - d₁)) := by ring
      _ = d₂ - ε * (d₁ * (a * (d₂ - d₁)) - b₁ * c * (d₂ - d₁)) := by
            have had : c * (b₂ - b₁) = a * (d₂ - d₁) := by linarith
            rw [had]
      _ = d₂ - (ε * (a * d₁ - b₁ * c)) * (d₂ - d₁) := by ring
      _ = d₂ - (ε * ε) * (d₂ - d₁) := by rw [← hε_def]
      _ = d₁ := by rw [hε_sq]; ring
  let ψ : F ≃* F := (autShearY k).trans φ₂
  have hψ_gx : ψ gx = v := by
    change φ₂ (autShearY k gx) = v
    have hsx : autShearY k gx = gx := by simp [autShearY]
    rw [hsx, hφ₂]
  have hψ_gy : ψ gy = φ₂ gy * v ^ (-k) := by
    change φ₂ (autShearY k gy) = φ₂ gy * v ^ (-k)
    have hsy : autShearY k gy = gy * gx ^ (-k) := by simp [autShearY]
    rw [hsy, map_mul, map_zpow, hφ₂]
  have hab_eq : abMat ψ = abMat φ₁ := by
    ext i j
    fin_cases i <;> fin_cases j
    · dsimp [abMat]; rw [hψ_gx, hφ₁_gx]; exact h0.symm
    · simp only [abMat, Matrix.of_apply, Matrix.cons_val',
        Matrix.empty_val', hψ_gy, Bluepug.expSum_mul, expSum_zpow_local, ← h0]
      change b₂ + (-k) * a = b₁
      linarith
    · dsimp [abMat]; rw [hψ_gx, hφ₁_gx]; exact h1.symm
    · simp only [abMat, Matrix.of_apply, Matrix.cons_val',
        Matrix.empty_val', hψ_gy, Bluepug.expSum_mul, expSum_zpow_local, ← h1]
      change d₂ + (-k) * c = d₁
      linarith
  have hcomp_one : abMat (φ₁.symm.trans ψ) = 1 := by
    rw [abMat_trans, hab_eq]
    have hmul : abMat φ₁ * abMat φ₁.symm = 1 := by
      rw [← abMat_trans]
      have heq : φ₁.symm.trans φ₁ = MulEquiv.refl F := by ext w; simp
      rw [heq, abMat_refl]
    exact hmul
  obtain ⟨g, hg⟩ := isInner_of_abMat_eq_one hcomp_one
  have hconj := hg u
  have hsymm_u : (φ₁.symm.trans ψ) u = v := by
    change ψ (φ₁.symm u) = v
    have : φ₁.symm u = gx := by rw [← hφ₁_gx, MulEquiv.symm_apply_apply]
    rw [this, hψ_gx]
  rw [hsymm_u] at hconj
  exact isConj_iff.mpr ⟨g, hconj.symm⟩

theorem isPrimitive_inv {w : F} (hw : IsPrimitive w) : IsPrimitive w⁻¹ := by
  obtain ⟨φ, rfl⟩ := hw
  refine ⟨autInv0.trans φ, ?_⟩
  change φ (autInv0 gx) = (φ gx)⁻¹
  rw [autInv0_gx, map_inv]

theorem isPrimitive_conj {w c : F} (hw : IsPrimitive w) : IsPrimitive (c * w * c⁻¹) := by
  obtain ⟨φ, rfl⟩ := hw
  refine ⟨φ.trans (MulAut.conj c), ?_⟩
  rfl

section RelQuadSuite

abbrev P : F := FreeGroup.of 0
abbrev b : F := FreeGroup.of 1
def R : F := P * P * b * P⁻¹ * b

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ
def mP : SL2 := ⟨!![0, 1; -1, 1], by decide⟩
def mb : SL2 := ⟨!![1, 0; 1, 1], by decide⟩
def ρ : F →* SL2 := FreeGroup.lift ![mP, mb]

def tr (M : SL2) : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ).trace

theorem ρ_R : ρ R = 1 := by
  apply Subtype.ext
  simp only [R, map_mul, map_inv, ρ, FreeGroup.lift_apply_of, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_one]
  decide

theorem tr_sq (M : SL2) : tr (M ^ 2) = tr M ^ 2 - 2 := by
  have h := M.2
  rw [Matrix.det_fin_two] at h
  rw [tr, SpecialLinearGroup.coe_pow, sq, Matrix.trace_fin_two, tr, Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  nlinarith

theorem tr_conj (g M : SL2) : tr (g * M * g⁻¹) = tr M := by
  simp only [tr, SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mul]

theorem tr_ρP_zpow (δ : ℤ) (hδ : δ = 1 ∨ δ = -1) : tr (ρ P ^ δ) = 1 := by
  rcases hδ with rfl | rfl
  · simp only [zpow_one, ρ, FreeGroup.lift_apply_of]; decide
  · simp only [zpow_neg, zpow_one, ρ, FreeGroup.lift_apply_of, tr,
      SpecialLinearGroup.coe_inv]; decide

theorem no_square (ε δ : ℤ) (hδ : δ = 1 ∨ δ = -1) (g u : F) :
    R ^ ε * (g * P ^ δ * g⁻¹) ≠ u ^ 2 := by
  intro h
  have h1 := congrArg (fun w => tr (ρ w)) h
  simp only [map_mul, map_zpow, map_inv, ρ_R, one_zpow, one_mul, map_pow] at h1
  rw [tr_conj, tr_ρP_zpow δ hδ, tr_sq] at h1
  have hlo : tr (ρ u) ≤ 2 := by nlinarith
  have hhi : -2 ≤ tr (ρ u) := by nlinarith
  interval_cases (tr (ρ u)) <;> omega

theorem two_conj_eq_two_squares {G₀ : Type*} [Group G₀] (A B S : G₀) :
    (A * S * A⁻¹) * (B * S * B⁻¹) = (A * S * A⁻¹ * B * A⁻¹) ^ 2 * (A * B⁻¹) ^ 2 ∧
    (A * S * A⁻¹ * B * A⁻¹) * (A * B⁻¹) = A * S * A⁻¹ := by
  constructor <;> simp [sq, mul_assoc]

def gen : Fin 6 → Fin 2 := ![0, 0, 1, 0, 1, 0]

def IsPairing (f : Fin 6 → Fin 6) : Prop := ∀ i, f (f i) = i ∧ f i ≠ i ∧ gen (f i) = gen i

def okB (f : Fin 6 → Fin 6) : Bool :=
  (List.finRange 6).all fun i => f (f i) == i && f i != i && gen (f i) == gen i

theorem okB_iff (f : Fin 6 → Fin 6) : okB f = true ↔ IsPairing f := by
  simp [okB, IsPairing, List.all_eq_true, List.mem_finRange, and_assoc]

def pI : Fin 6 → Fin 6 := ![1, 0, 4, 5, 2, 3]
def pII : Fin 6 → Fin 6 := ![3, 5, 4, 0, 2, 1]
def pIII : Fin 6 → Fin 6 := ![5, 3, 4, 1, 2, 0]

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem three_pairings_table : ∀ a0 : Fin 6, gen a0 = 0 → a0 ≠ 0 → ∀ a1 : Fin 6, gen a1 = 0 → a1 ≠ 1 →
    ∀ a2 : Fin 6, gen a2 = 1 → a2 ≠ 2 → ∀ a3 : Fin 6, gen a3 = 0 → a3 ≠ 3 →
    ∀ a4 : Fin 6, gen a4 = 1 → a4 ≠ 4 → ∀ a5 : Fin 6, gen a5 = 0 → a5 ≠ 5 →
    okB ![a0, a1, a2, a3, a4, a5] = true →
      (![a0, a1, a2, a3, a4, a5] = pI ∨ ![a0, a1, a2, a3, a4, a5] = pII ∨
        ![a0, a1, a2, a3, a4, a5] = pIII) := by
  decide +kernel

theorem three_pairings (f : Fin 6 → Fin 6) : IsPairing f ↔ f = pI ∨ f = pII ∨ f = pIII := by
  have hf : f = ![f 0, f 1, f 2, f 3, f 4, f 5] := by
    funext i; fin_cases i <;> rfl
  constructor
  · intro h
    have hb := (okB_iff f).2 h
    rw [hf] at hb ⊢
    exact three_pairings_table _ ((h 0).2.2.trans (by decide)) (h 0).2.1
      _ ((h 1).2.2.trans (by decide)) (h 1).2.1 _ ((h 2).2.2.trans (by decide)) (h 2).2.1
      _ ((h 3).2.2.trans (by decide)) (h 3).2.1 _ ((h 4).2.2.trans (by decide)) (h 4).2.1
      _ ((h 5).2.2.trans (by decide)) (h 5).2.1 hb
  · rintro (rfl | rfl | rfl) <;> exact (okB_iff _).1 (by decide)

abbrev W3 := FreeGroup (Fin 3)
abbrev a3 : W3 := FreeGroup.of 0
abbrev c3 : W3 := FreeGroup.of 1
abbrev d3 : W3 := FreeGroup.of 2

def bdI : W3 := a3 * a3 * d3 * c3⁻¹ * d3
def bdII : W3 := a3 * c3 * d3 * a3⁻¹ * d3
def bdIII : W3 := c3 * a3 * d3 * a3⁻¹ * d3

def lab : W3 →* F := FreeGroup.lift ![P, P, b]
theorem lab_bd : lab bdI = R ∧ lab bdII = R ∧ lab bdIII = R := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

def substC (w : W3) : W3 →* W3 := FreeGroup.lift ![a3, w, d3]
def cI : W3 := d3 * a3 * a3 * d3
def cII : W3 := a3⁻¹ * d3⁻¹ * a3 * d3⁻¹
def cIII : W3 := d3⁻¹ * a3 * d3⁻¹ * a3⁻¹
theorem capped_relators_die :
    substC cI bdI = 1 ∧ substC cII bdII = 1 ∧ substC cIII bdIII = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

theorem homology_c :
    (Bluepug.expSum 0 cI, Bluepug.expSum 2 cI) = (2, 2) ∧
    (Bluepug.expSum 0 cII, Bluepug.expSum 2 cII) = (0, -2) ∧
    (Bluepug.expSum 0 cIII, Bluepug.expSum 2 cIII) = (0, -2) := by
  simp [cI, cII, cIII, Bluepug.expSum_mul, Bluepug.expSum_inv, Bluepug.expSum_of]

abbrev G := PresentedGroup ({R} : Set F)
abbrev π : F →* G := PresentedGroup.mk _

theorem delta_cert : (P * P * b) * (P * b) * (P * P * b)⁻¹ = R * b⁻¹ := by decide

theorem x_conj_binv : IsConj (π (P * b)) (π b)⁻¹ := by
  refine isConj_iff.2 ⟨π (P * P * b), ?_⟩
  have hR : π R = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, delta_cert, map_mul, hR, one_mul, map_inv]

def ρG : G →* SL2 := PresentedGroup.toGroup (f := ![mP, mb]) (by
  intro r hr; rw [Set.mem_singleton_iff.1 hr]; exact ρ_R)

theorem ρG_π (w : F) : ρG (π w) = ρ w := rfl

theorem tr_of_isConj {g h : G} (hc : IsConj g h) : tr (ρG g) = tr (ρG h) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  rw [← hc, map_mul, map_mul, map_inv, tr_conj]

theorem tr_eq_two {S : F} (h : IsConj (π S) (π b) ∨ IsConj (π S) (π b)⁻¹) : tr (ρ S) = 2 := by
  rcases h with h | h
  · rw [← ρG_π, tr_of_isConj h, ρG_π]; simp only [ρ, FreeGroup.lift_apply_of]; decide
  · rw [← ρG_π, tr_of_isConj h, map_inv, ρG_π]
    simp only [ρ, FreeGroup.lift_apply_of, tr, SpecialLinearGroup.coe_inv]; decide

def T (n : ℕ) : F := (P * b) ^ n * b ^ (n + 1)

theorem ρ_Pb_pow (n : ℕ) : (ρ ((P * b) ^ n) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, (n : ℤ); 0, 1] := by
  induction n with
  | zero => simp; decide
  | succ n ih =>
    rw [pow_succ, map_mul, SpecialLinearGroup.coe_mul, ih]
    simp only [map_mul, ρ, FreeGroup.lift_apply_of, SpecialLinearGroup.coe_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mP, mb, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem ρ_b_pow (n : ℕ) : (ρ (b ^ n) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (n : ℤ), 1] := by
  induction n with
  | zero => simp; decide
  | succ n ih =>
    rw [pow_succ, map_mul, SpecialLinearGroup.coe_mul, ih]
    simp only [ρ, FreeGroup.lift_apply_of]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mb, Matrix.mul_apply, Fin.sum_univ_two]

theorem tr_T (n : ℕ) : tr (ρ (T n)) = (n : ℤ) ^ 2 + n + 2 := by
  rw [tr, T, map_mul, SpecialLinearGroup.coe_mul, ρ_Pb_pow, ρ_b_pow, Matrix.trace_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem T_not_conj_b (n : ℕ) (hn : 1 ≤ n) :
    ¬ (IsConj (π (T n)) (π b) ∨ IsConj (π (T n)) (π b)⁻¹) := by
  intro h
  have := tr_eq_two h
  rw [tr_T] at this
  have : (1 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem tr_inv (M : SL2) : tr M⁻¹ = tr M := by
  simp only [tr, SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp; ring

def SolvesQ (S : F) : Prop :=
  ∃ (ε δ : ℤ) (A B C : F), (ε = 1 ∨ ε = -1) ∧ (δ = 1 ∨ δ = -1) ∧
    R ^ ε = (C * P ^ δ * C⁻¹) * (A * S * A⁻¹) * (B * S * B⁻¹)

theorem no_Tn_solution (hQ : ∀ S, SolvesQ S → IsConj (π S) (π b) ∨ IsConj (π S) (π b)⁻¹)
    (n : ℕ) (hn : 1 ≤ n) (S : F) (hS : SolvesQ S)
    (hT : IsConj (π S) (π (T n)) ∨ IsConj (π S) (π (T n))⁻¹) : False := by
  have h2 := tr_eq_two (hQ S hS)
  have hTr : tr (ρ S) = tr (ρ (T n)) := by
    rcases hT with h | h
    · rw [← ρG_π, tr_of_isConj h, ρG_π]
    · rw [← ρG_π, tr_of_isConj h, map_inv, tr_inv, ρG_π]
  rw [hTr, tr_T] at h2
  have : (1 : ℤ) ≤ n := by exact_mod_cast hn
  nlinarith

theorem neg_pairing : okB ![2, 0, 1, 5, 4, 3] = false := by decide
theorem neg_delta : (P * P * b) * (P * b) * (P * P * b)⁻¹ ≠ b⁻¹ := by decide
theorem neg_capped : substC cI bdII ≠ 1 := by decide

end RelQuadSuite

end RelativeQuadratic
