import RelativeQuadratic
import Mathlib.Data.Fintype.Pigeonhole

/-! A combinatorial proof of the signed relative quadratic equation. -/

namespace TheoremQUnconditional

open RelativeQuadratic

/-! ## Section 1: Cyclic Reduction and Exact Cyclic Rotations (`IsRot`) on `List Atom` -/

@[simp] theorem invAtom_invol (p : Atom) : invAtom (invAtom p) = p := by
  rcases p with ⟨i, b⟩; simp [invAtom]

def noWrapCancel (L : List Atom) : Bool :=
  match L, L.getLast? with
  | x :: _, some y => decide (y ≠ invAtom x)
  | _, _ => true

def IsCycRed (L : List Atom) : Prop :=
  FreeGroup.IsReduced L ∧ noWrapCancel L = true

def IsRot {α : Type*} (L₁ L₂ : List α) : Prop :=
  ∃ p s : List α, L₁ = p ++ s ∧ L₂ = s ++ p

theorem IsRot.refl {α : Type*} (L : List α) : IsRot L L :=
  ⟨[], L, rfl, by simp⟩

theorem IsRot.symm {α : Type*} {L₁ L₂ : List α} (h : IsRot L₁ L₂) : IsRot L₂ L₁ := by
  obtain ⟨p, s, h1, h2⟩ := h
  exact ⟨s, p, h2, h1⟩

theorem IsRot.trans {α : Type*} {L₁ L₂ L₃ : List α}
    (h12 : IsRot L₁ L₂) (h23 : IsRot L₂ L₃) : IsRot L₁ L₃ := by
  obtain ⟨p, s, rfl, heq1⟩ := h12
  obtain ⟨q, t, heq2, rfl⟩ := h23
  have hsp : s ++ p = q ++ t := heq1.symm.trans heq2
  rcases List.append_eq_append_iff.mp hsp with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
  · exact ⟨m, t ++ s, by simp [List.append_assoc], by simp [List.append_assoc]⟩
  · exact ⟨p ++ q, m, by simp [List.append_assoc], by simp [List.append_assoc]⟩

theorem IsRot.length_eq {α : Type*} {L₁ L₂ : List α} (h : IsRot L₁ L₂) :
    L₁.length = L₂.length := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  simp [Nat.add_comm]

theorem IsRot.ne_nil {α : Type*} {L₁ L₂ : List α} (h : IsRot L₁ L₂) (hne : L₁ ≠ []) :
    L₂ ≠ [] := by
  intro h0
  have hl := h.length_eq
  rw [h0] at hl
  exact hne (List.eq_nil_of_length_eq_zero hl)

theorem mk_append (L₁ L₂ : List Atom) :
    FreeGroup.mk (L₁ ++ L₂) = FreeGroup.mk L₁ * FreeGroup.mk L₂ :=
  (FreeGroup.mul_mk).symm

theorem mk_invRev (L : List Atom) :
    FreeGroup.mk (FreeGroup.invRev L) = (FreeGroup.mk L)⁻¹ :=
  (FreeGroup.inv_mk).symm

theorem IsRot.isConj_mk {L₁ L₂ : List Atom} (h : IsRot L₁ L₂) :
    IsConj (FreeGroup.mk L₁) (FreeGroup.mk L₂) := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  rw [isConj_iff]
  refine ⟨(FreeGroup.mk p)⁻¹, ?_⟩
  simp only [mk_append]
  group

private theorem atom_ne_invAtom (x : Atom) : x ≠ invAtom x := by
  rcases x with ⟨i, b⟩
  intro h
  have h2 := congrArg Prod.snd h
  cases b <;> simp [invAtom] at h2

private theorem invAtom_ne_comm {x y : Atom} (h : y ≠ invAtom x) : x ≠ invAtom y := by
  intro heq
  apply h
  rw [heq, invAtom_invol]

private theorem isReduced_singleton_atom (x : Atom) : FreeGroup.IsReduced [x] := by
  rw [FreeGroup.isReduced_iff_reduce_eq]
  rfl

private theorem isReduced_prefix_pub {L₁ L₂ : List Atom} (h : FreeGroup.IsReduced (L₁ ++ L₂)) :
    FreeGroup.IsReduced L₁ :=
  h.infix ⟨[], L₂, by simp⟩

private theorem isReduced_suffix_pub {L₁ L₂ : List Atom} (h : FreeGroup.IsReduced (L₁ ++ L₂)) :
    FreeGroup.IsReduced L₂ :=
  h.infix ⟨L₁, [], by simp⟩

private theorem isReduced_invRev_pub {L : List Atom} (h : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (FreeGroup.invRev L) := by
  rw [FreeGroup.isReduced_iff_reduce_eq] at h ⊢
  rw [FreeGroup.reduce_invRev, h]

private theorem isReduced_glue_pub {init : List Atom} {x y : Atom} {rest : List Atom}
    (h1 : FreeGroup.IsReduced (init ++ [x]))
    (h2 : FreeGroup.IsReduced (y :: rest))
    (hne : x ≠ invAtom y) :
    FreeGroup.IsReduced ((init ++ [x]) ++ (y :: rest)) := by
  have hxy : FreeGroup.IsReduced ([x] ++ (y :: rest)) := by
    change FreeGroup.IsReduced (x :: y :: rest)
    rw [FreeGroup.isReduced_cons_cons]
    refine ⟨?_, h2⟩
    intro heq1
    by_contra hne2
    apply hne
    rcases x with ⟨ix, bx⟩
    rcases y with ⟨iy, by_⟩
    dsimp at heq1 hne2
    subst heq1
    unfold invAtom
    dsimp
    cases bx <;> cases by_ <;> simp_all
  have hgl := FreeGroup.IsReduced.append_overlap h1 hxy (by simp)
  simpa [List.append_assoc] using hgl

theorem isReduced_append_of_ends {A B : List Atom}
    (hA : FreeGroup.IsReduced A) (hB : FreeGroup.IsReduced B)
    (hseam : ∀ x y, A.getLast? = some x → B.head? = some y → x ≠ invAtom y) :
    FreeGroup.IsReduced (A ++ B) := by
  rcases List.eq_nil_or_concat A with rfl | ⟨init, x, hcat⟩
  · simpa using hB
  · rw [List.concat_eq_append] at hcat
    subst hcat
    rcases B with _ | ⟨y, rest⟩
    · simpa using hA
    · apply isReduced_glue_pub hA hB
      exact hseam x y (by rw [List.getLast?_concat]) rfl

theorem ends_of_isReduced_append {A B : List Atom}
    (h : FreeGroup.IsReduced (A ++ B)) :
    ∀ x y, A.getLast? = some x → B.head? = some y → x ≠ invAtom y := by
  intro x y hx hy
  rcases List.eq_nil_or_concat A with rfl | ⟨init, x', hcat⟩
  · simp at hx
  · rw [List.concat_eq_append] at hcat
    subst hcat
    rw [List.getLast?_concat] at hx
    cases hx
    rcases B with _ | ⟨y', rest⟩
    · simp at hy
    · cases hy
      have hsub : FreeGroup.IsReduced [x, y] :=
        h.infix ⟨init, rest, by simp [List.append_assoc]⟩
      rw [FreeGroup.isReduced_cons_cons] at hsub
      intro heq
      subst heq
      have h2 : (invAtom y).2 = y.2 := hsub.1 rfl
      rcases y with ⟨iy, by_⟩
      cases by_ <;> simp [invAtom] at h2

theorem noWrapCancel_cons_snoc (x : Atom) (mid : List Atom) (y : Atom) :
    noWrapCancel (x :: (mid ++ [y])) = decide (y ≠ invAtom x) := by
  unfold noWrapCancel
  have hlast : (x :: (mid ++ [y])).getLast? = some y := by
    have : x :: (mid ++ [y]) = (x :: mid) ++ [y] := rfl
    rw [this, List.getLast?_concat]
  rw [hlast]

theorem isCycRed_of_ends {L : List Atom}
    (hred : FreeGroup.IsReduced L)
    (hwrap : ∀ x y, L.head? = some x → L.getLast? = some y → y ≠ invAtom x) :
    IsCycRed L := by
  refine ⟨hred, ?_⟩
  rcases L with _ | ⟨x, xs⟩
  · rfl
  · unfold noWrapCancel
    cases hlast : (x :: xs).getLast? with
    | none => rfl
    | some y => simp [hwrap x y rfl hlast]

theorem ends_of_isCycRed {L : List Atom} (h : IsCycRed L) :
    ∀ x y, L.head? = some x → L.getLast? = some y → y ≠ invAtom x := by
  intro x y hx hy
  rcases L with _ | ⟨x', xs⟩
  · simp at hx
  · injection hx with hx'
    subst hx'
    have hnw := h.2
    unfold noWrapCancel at hnw
    rw [hy, decide_eq_true_eq] at hnw
    exact hnw

theorem isCycRed_singleton (x : Atom) : IsCycRed [x] :=
  isCycRed_of_ends (isReduced_singleton_atom x) (by
    intro a b ha hb
    injection ha with ha'
    subst ha'
    simp at hb
    subst hb
    exact atom_ne_invAtom x)

theorem isCycRed_rot1 {x : Atom} {xs : List Atom} (h : IsCycRed (x :: xs)) :
    IsCycRed (xs ++ [x]) := by
  rcases List.eq_nil_or_concat xs with rfl | ⟨mid, y, hcat⟩
  · simpa using isCycRed_singleton x
  · rw [List.concat_eq_append] at hcat
    subst hcat
    obtain ⟨hred, hnw⟩ := h
    rw [noWrapCancel_cons_snoc, decide_eq_true_eq] at hnw
    have hxs_red : FreeGroup.IsReduced (mid ++ [y]) := isReduced_suffix_pub (L₁ := [x]) hred
    have hred' : FreeGroup.IsReduced ((mid ++ [y]) ++ [x]) :=
      isReduced_glue_pub hxs_red (isReduced_singleton_atom x) hnw
    refine ⟨hred', ?_⟩
    rcases mid with _ | ⟨z, zs⟩
    · simp only [List.nil_append, List.singleton_append]
      unfold noWrapCancel
      simp [invAtom_ne_comm hnw]
    · simp only [List.cons_append]
      rw [noWrapCancel_cons_snoc, decide_eq_true_eq]
      have hxz : x ≠ invAtom z :=
        ends_of_isReduced_append (A := [x]) (B := z :: (zs ++ [y])) hred x z rfl rfl
      exact hxz

theorem IsRot.isCycRed {L₁ L₂ : List Atom} (hrot : IsRot L₁ L₂) (h1 : IsCycRed L₁) :
    IsCycRed L₂ := by
  obtain ⟨p, s, rfl, rfl⟩ := hrot
  induction p generalizing s with
  | nil => simpa using h1
  | cons x xs ih =>
      have hstep : IsCycRed ((xs ++ s) ++ [x]) := isCycRed_rot1 (by simpa [List.append_assoc] using h1)
      have heq : (xs ++ s) ++ [x] = xs ++ (s ++ [x]) := by simp [List.append_assoc]
      rw [heq] at hstep
      simpa [List.append_assoc] using ih (s := s ++ [x]) hstep

theorem exists_cycRed_core (w : F) (hw : w ≠ 1) :
    ∃ (u L₀ : List Atom),
      L₀ ≠ [] ∧ IsCycRed L₀ ∧
      FreeGroup.IsReduced (u ++ L₀ ++ FreeGroup.invRev u) ∧
      w.toWord = u ++ L₀ ++ FreeGroup.invRev u := by
  suffices ∀ n (L : List Atom), L.length ≤ n → FreeGroup.IsReduced L → L ≠ [] →
      ∃ (u L₀ : List Atom),
        L₀ ≠ [] ∧ IsCycRed L₀ ∧
        FreeGroup.IsReduced (u ++ L₀ ++ FreeGroup.invRev u) ∧
        L = u ++ L₀ ++ FreeGroup.invRev u by
    have hred : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
    have hne : w.toWord ≠ [] := fun h0 => hw (FreeGroup.toWord_eq_nil_iff.mp h0)
    exact this w.toWord.length w.toWord (Nat.le_refl _) hred hne
  intro n
  induction n with
  | zero =>
      intro L hlen _ hne
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ m ih =>
      intro L hlen hred hne
      by_cases hnw : noWrapCancel L = true
      · exact ⟨[], L, hne, ⟨hred, hnw⟩, by simpa using hred, by simp⟩
      · rcases L with _ | ⟨x, xs⟩
        · exact absurd rfl hne
        · rcases List.eq_nil_or_concat xs with rfl | ⟨mid, y, hcat⟩
          · exact absurd (isCycRed_singleton x).2 hnw
          · rw [List.concat_eq_append] at hcat
            subst hcat
            rw [noWrapCancel_cons_snoc] at hnw
            simp only [Bool.not_eq_true, decide_eq_false_iff_not, Classical.not_not] at hnw
            subst hnw
            have hmid_ne : mid ≠ [] := by
              intro hm0
              subst hm0
              have hxx := ends_of_isReduced_append (A := [x]) (B := [invAtom x]) hred x (invAtom x) rfl rfl
              rw [invAtom_invol] at hxx
              exact hxx rfl
            have hmid_red : FreeGroup.IsReduced mid :=
              isReduced_prefix_pub (isReduced_suffix_pub (L₁ := [x]) hred)
            have hmid_len : mid.length ≤ m := by
              simp only [List.length_cons, List.length_append] at hlen
              omega
            obtain ⟨u', L₀, hL0_ne, hL0_cyc, _, hmid_eq⟩ := ih mid hmid_len hmid_red hmid_ne
            have hinv_cons : FreeGroup.invRev (x :: u') = FreeGroup.invRev u' ++ [invAtom x] := by
              rw [FreeGroup.invRev_cons]; rcases x with ⟨i, b⟩; rfl
            have heq : (x :: u') ++ L₀ ++ FreeGroup.invRev (x :: u') =
                x :: (mid ++ [invAtom x]) := by
              rw [hinv_cons, hmid_eq]; simp [List.append_assoc]
            exact ⟨x :: u', L₀, hL0_ne, hL0_cyc, heq ▸ hred, heq.symm⟩

theorem isRot_of_isConj_cycRed {L₁ L₂ : List Atom}
    (h1 : IsCycRed L₁) (h2 : IsCycRed L₂) (hne1 : L₁ ≠ [])
    (hconj : IsConj (FreeGroup.mk L₁) (FreeGroup.mk L₂)) :
    IsRot L₁ L₂ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  suffices ∀ n (G L : List Atom), G.length ≤ n → FreeGroup.IsReduced G →
      IsCycRed L → L ≠ [] →
      FreeGroup.mk G * FreeGroup.mk L * (FreeGroup.mk G)⁻¹ = FreeGroup.mk L₂ →
      IsRot L L₂ by
    have hg_eq : g = FreeGroup.mk g.toWord := (FreeGroup.mk_toWord).symm
    rw [hg_eq] at hg
    exact this g.toWord.length g.toWord L₁ (Nat.le_refl _) FreeGroup.isReduced_toWord h1 hne1 hg
  intro n
  induction n with
  | zero =>
      intro G L hlen _ hL _ heq
      have hG0 : G = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hG0
      have hm1 : (FreeGroup.mk ([] : List Atom)) = 1 := rfl
      rw [hm1, one_mul, inv_one, mul_one] at heq
      have htw := congrArg FreeGroup.toWord heq
      rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hL.1.reduce_eq, h2.1.reduce_eq] at htw
      subst htw
      exact IsRot.refl _
  | succ m ih =>
      intro G L hlen hG_red hL hL_ne heq
      rcases List.eq_nil_or_concat G with rfl | ⟨G', z, hcat⟩
      · exact ih [] L (Nat.zero_le _) hG_red hL hL_ne heq
      · rw [List.concat_eq_append] at hcat
        subst hcat
        have hG'_red : FreeGroup.IsReduced G' := isReduced_prefix_pub hG_red
        have hG'_len : G'.length ≤ m := by simp at hlen; omega
        rcases L with _ | ⟨x, xs⟩
        · exact absurd rfl hL_ne
        · by_cases hzx : z = invAtom x
          · subst hzx
            have hrot1 : IsRot (x :: xs) (xs ++ [x]) := ⟨[x], xs, rfl, rfl⟩
            have hL'_cyc : IsCycRed (xs ++ [x]) := isCycRed_rot1 hL
            have hL'_ne : xs ++ [x] ≠ [] := by simp
            have heq' : FreeGroup.mk G' * FreeGroup.mk (xs ++ [x]) * (FreeGroup.mk G')⁻¹ =
                FreeGroup.mk L₂ := by
              have hz_mk : FreeGroup.mk [invAtom x] = (FreeGroup.mk [x])⁻¹ := by
                rcases x with ⟨ix, bx⟩; cases bx <;> rfl
              have hcons : FreeGroup.mk (x :: xs) = FreeGroup.mk [x] * FreeGroup.mk xs :=
                mk_append [x] xs
              rw [mk_append, hz_mk, hcons] at heq
              rw [mk_append, ← heq]
              group
            exact hrot1.trans (ih G' (xs ++ [x]) hG'_len hG'_red hL'_cyc hL'_ne heq')
          · rcases List.eq_nil_or_concat (x :: xs) with hnil | ⟨init, y, hcatL⟩
            · exact absurd hnil (by simp)
            · rw [List.concat_eq_append] at hcatL
              by_cases hyz : y = z
              · subst hyz
                have hrotR : IsRot (x :: xs) (y :: init) := by
                  rw [hcatL]; exact ⟨init, [y], rfl, rfl⟩
                have hL'_cyc : IsCycRed (y :: init) := hrotR.isCycRed hL
                have hL'_ne : y :: init ≠ [] := by simp
                have heq' : FreeGroup.mk G' * FreeGroup.mk (y :: init) * (FreeGroup.mk G')⁻¹ =
                    FreeGroup.mk L₂ := by
                  rw [mk_append, hcatL, mk_append] at heq
                  have hcons : FreeGroup.mk (y :: init) = FreeGroup.mk [y] * FreeGroup.mk init :=
                    mk_append [y] init
                  rw [hcons, ← heq]
                  group
                exact hrotR.trans (ih G' (y :: init) hG'_len hG'_red hL'_cyc hL'_ne heq')
              · exfalso
                have hGL_red : FreeGroup.IsReduced ((G' ++ [z]) ++ (x :: xs)) :=
                  isReduced_glue_pub hG_red hL.1 hzx
                have hinvG_red : FreeGroup.IsReduced (FreeGroup.invRev (G' ++ [z])) :=
                  isReduced_invRev_pub hG_red
                have hinvG_eq : FreeGroup.invRev (G' ++ [z]) = invAtom z :: FreeGroup.invRev G' := by
                  rw [FreeGroup.invRev_append]
                  have : FreeGroup.invRev [z] = [invAtom z] := by rcases z with ⟨iz, bz⟩; rfl
                  rw [this]; rfl
                have hGL_snoc : (G' ++ [z]) ++ (x :: xs) = ((G' ++ [z]) ++ init) ++ [y] := by
                  rw [hcatL]; simp [List.append_assoc]
                have hy_ne : y ≠ invAtom (invAtom z) := by
                  rw [invAtom_invol]; exact hyz
                have hfull_red : FreeGroup.IsReduced
                    (((G' ++ [z]) ++ (x :: xs)) ++ FreeGroup.invRev (G' ++ [z])) := by
                  rw [hGL_snoc, hinvG_eq]
                  exact isReduced_glue_pub (by rw [← hGL_snoc]; exact hGL_red)
                    (by rw [← hinvG_eq]; exact hinvG_red) hy_ne
                have hmk_full : FreeGroup.mk (((G' ++ [z]) ++ (x :: xs)) ++ FreeGroup.invRev (G' ++ [z])) =
                    FreeGroup.mk L₂ := by
                  rw [mk_append, mk_append, mk_invRev]; exact heq
                have htw := congrArg FreeGroup.toWord hmk_full
                rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hfull_red.reduce_eq, h2.1.reduce_eq] at htw
                rcases G' with _ | ⟨c, cs⟩
                · simp only [List.nil_append] at hinvG_eq htw
                  have hform : [z] ++ (x :: xs) ++ FreeGroup.invRev [z] =
                      z :: ((x :: xs) ++ [invAtom z]) := by
                    have : FreeGroup.invRev [z] = [invAtom z] := by rcases z with ⟨iz, bz⟩; rfl
                    rw [this]; simp
                  rw [hform] at htw
                  have hnw2 := h2.2
                  rw [← htw, noWrapCancel_cons_snoc, decide_eq_true_eq] at hnw2
                  exact hnw2 rfl
                · have hinv_cons : FreeGroup.invRev (c :: cs ++ [z]) =
                      (invAtom z :: FreeGroup.invRev cs) ++ [invAtom c] := by
                    rw [hinvG_eq, FreeGroup.invRev_cons]
                    have : FreeGroup.invRev [c] = [invAtom c] := by rcases c with ⟨ic, bc⟩; rfl
                    rw [this]; simp
                  have hform : ((c :: cs ++ [z]) ++ (x :: xs)) ++ FreeGroup.invRev (c :: cs ++ [z]) =
                      c :: (((cs ++ [z]) ++ (x :: xs) ++ (invAtom z :: FreeGroup.invRev cs)) ++ [invAtom c]) := by
                    rw [hinv_cons]; simp
                  rw [hform] at htw
                  have hnw2 := h2.2
                  rw [← htw, noWrapCancel_cons_snoc, decide_eq_true_eq] at hnw2
                  exact hnw2 rfl

/-! ## Section 2: 4-Junction Pants Normal Form & Length-4 Corollary (`two_squares_conj_P2b2`) -/

inductive PantsForm (S₀ : List Atom) : List Atom → Prop
  | square (S₁ : List Atom) :
      IsRot S₀ S₁ → PantsForm S₀ (S₁ ++ S₁)
  | formI (S₁ h S₂ : List Atom) :
      S₁ ≠ [] → h ≠ [] → IsRot S₀ S₁ → IsRot S₁ S₂ →
      IsCycRed (S₁ ++ h ++ S₂ ++ FreeGroup.invRev h) →
      PantsForm S₀ (S₁ ++ h ++ S₂ ++ FreeGroup.invRev h)
  | formII (X₀ Y₀ H : List Atom) :
      X₀ ≠ [] → Y₀ ≠ [] →
      IsConj (FreeGroup.mk S₀) (FreeGroup.mk (X₀ ++ FreeGroup.invRev H ++ Y₀ ++ H)) →
      IsCycRed (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) →
      PantsForm S₀ (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H)

private theorem head?_invRev (L : List Atom) :
    (FreeGroup.invRev L).head? = L.getLast?.map invAtom := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
      have h1 : FreeGroup.invRev (x :: xs) = FreeGroup.invRev xs ++ [invAtom x] := by
        rw [FreeGroup.invRev_cons]; rcases x with ⟨i, b⟩; rfl
      rw [h1]
      rcases xs with _ | ⟨y, ys⟩
      · simp
      · have hne : FreeGroup.invRev (y :: ys) ≠ [] := by
          intro h0
          have := congrArg List.length h0
          simp at this
        rw [List.head?_append_of_ne_nil _ hne, ih]
        rfl

private theorem getLast?_invRev (L : List Atom) :
    (FreeGroup.invRev L).getLast? = L.head?.map invAtom := by
  rcases L with _ | ⟨x, xs⟩
  · rfl
  · have h1 : FreeGroup.invRev (x :: xs) = FreeGroup.invRev xs ++ [invAtom x] := by
      rw [FreeGroup.invRev_cons]; rcases x with ⟨i, b⟩; rfl
    rw [h1, List.getLast?_concat]
    rfl

private theorem isReduced_double_cycRed {X₀ : List Atom} (h : IsCycRed X₀) :
    FreeGroup.IsReduced (X₀ ++ X₀) := by
  refine isReduced_append_of_ends h.1 h.1 ?_
  intro x y hx hy
  exact ends_of_isCycRed h y x hy hx

theorem pants_normal_form {S₀ : List Atom} (hS0_ne : S₀ ≠ []) (hS0_cyc : IsCycRed S₀)
    (A B : F) :
    ∃ W : List Atom, PantsForm S₀ W ∧
      IsConj ((A * FreeGroup.mk S₀ * A⁻¹) * (B * FreeGroup.mk S₀ * B⁻¹)) (FreeGroup.mk W) := by
  suffices ∀ n (S₁ S₂ h : List Atom), h.length ≤ n → FreeGroup.IsReduced h →
      IsRot S₀ S₁ → IsRot S₀ S₂ →
      ∃ W : List Atom, PantsForm S₀ W ∧
        IsConj (FreeGroup.mk S₁ * FreeGroup.mk h * FreeGroup.mk S₂ * (FreeGroup.mk h)⁻¹)
          (FreeGroup.mk W) by
    let h₀ := (A⁻¹ * B).toWord
    obtain ⟨W, hpf, hconj⟩ := this h₀.length S₀ S₀ h₀ (Nat.le_refl _)
      FreeGroup.isReduced_toWord (IsRot.refl _) (IsRot.refl _)
    refine ⟨W, hpf, ?_⟩
    have hm : FreeGroup.mk h₀ = A⁻¹ * B := FreeGroup.mk_toWord
    rw [hm] at hconj
    refine IsConj.trans ?_ hconj
    rw [isConj_iff]
    refine ⟨A⁻¹, ?_⟩
    group
  intro n
  induction n with
  | zero =>
      intro S₁ S₂ h hlen _ hrot1 hrot2
      have hh0 : h = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hh0
      have hm1 : FreeGroup.mk ([] : List Atom) = 1 := rfl
      rw [hm1, mul_one, inv_one, mul_one]
      have hrot12 : IsRot S₁ S₂ := hrot1.symm.trans hrot2
      obtain ⟨X, Y, rfl, rfl⟩ := hrot12
      by_cases hX : X = []
      · subst hX
        refine ⟨Y ++ Y, PantsForm.square Y (by simpa using hrot1), ?_⟩
        rw [isConj_iff]; refine ⟨1, ?_⟩
        simp only [List.nil_append, List.append_nil, mk_append]; group
      · by_cases hY : Y = []
        · subst hY
          refine ⟨X ++ X, PantsForm.square X (by simpa using hrot1), ?_⟩
          rw [isConj_iff]; refine ⟨1, ?_⟩
          simp only [List.nil_append, List.append_nil, mk_append]; group
        · have hS1_cyc : IsCycRed (X ++ Y) := hrot1.isCycRed hS0_cyc
          have hS2_cyc : IsCycRed (Y ++ X) := hrot2.isCycRed hS0_cyc
          have hX_red : FreeGroup.IsReduced X := isReduced_prefix_pub hS1_cyc.1
          have hY_red : FreeGroup.IsReduced Y := isReduced_suffix_pub hS1_cyc.1
          have hmkX_ne : FreeGroup.mk X ≠ 1 := by
            intro h1
            have := congrArg FreeGroup.toWord h1
            rw [FreeGroup.toWord_mk, hX_red.reduce_eq] at this
            exact hX this
          have hmkY_ne : FreeGroup.mk Y ≠ 1 := by
            intro h1
            have := congrArg FreeGroup.toWord h1
            rw [FreeGroup.toWord_mk, hY_red.reduce_eq] at this
            exact hY this
          obtain ⟨u, X₀, hX0_ne, hX0_cyc, _, hX_tw⟩ := exists_cycRed_core (FreeGroup.mk X) hmkX_ne
          obtain ⟨v, Y₀, hY0_ne, hY0_cyc, _, hY_tw⟩ := exists_cycRed_core (FreeGroup.mk Y) hmkY_ne
          rw [FreeGroup.toWord_mk, hX_red.reduce_eq] at hX_tw
          rw [FreeGroup.toWord_mk, hY_red.reduce_eq] at hY_tw
          let H : List Atom := FreeGroup.invRev v ++ u
          have hinvH : FreeGroup.invRev H = FreeGroup.invRev u ++ v := by
            dsimp [H]
            rw [FreeGroup.invRev_append, FreeGroup.invRev_invRev]
          have hH_red : FreeGroup.IsReduced H := by
            have hsub : FreeGroup.IsReduced (FreeGroup.invRev v ++ u) := by
              have hYX_eq : Y ++ X = (v ++ Y₀) ++ ((FreeGroup.invRev v ++ u) ++ (X₀ ++ FreeGroup.invRev u)) := by
                rw [hX_tw, hY_tw]; simp [List.append_assoc]
              exact (hYX_eq ▸ hS2_cyc.1).infix ⟨v ++ Y₀, X₀ ++ FreeGroup.invRev u, by simp [List.append_assoc]⟩
            exact hsub
          have hinvH_red : FreeGroup.IsReduced (FreeGroup.invRev H) := isReduced_invRev_pub hH_red
          have hXX_red : FreeGroup.IsReduced (X₀ ++ X₀) := isReduced_double_cycRed hX0_cyc
          have hYY_red : FreeGroup.IsReduced (Y₀ ++ Y₀) := isReduced_double_cycRed hY0_cyc
          have hsub_XY : FreeGroup.IsReduced (X₀ ++ (FreeGroup.invRev H ++ Y₀)) := by
            rw [hinvH]
            have hXY_eq : X ++ Y = u ++ ((X₀ ++ ((FreeGroup.invRev u ++ v) ++ Y₀)) ++ FreeGroup.invRev v) := by
              rw [hX_tw, hY_tw]; simp [List.append_assoc]
            exact (hXY_eq ▸ hS1_cyc.1).infix ⟨u, FreeGroup.invRev v, by simp [List.append_assoc]⟩
          have hsub_YX : FreeGroup.IsReduced ((Y₀ ++ H) ++ X₀) := by
            have hYX_eq : Y ++ X = v ++ (((Y₀ ++ (FreeGroup.invRev v ++ u)) ++ X₀) ++ FreeGroup.invRev u) := by
              rw [hX_tw, hY_tw]; simp [List.append_assoc]
            exact (hYX_eq ▸ hS2_cyc.1).infix ⟨v, FreeGroup.invRev u, by dsimp [H]; simp [List.append_assoc]⟩
          have h_left3 : FreeGroup.IsReduced ((X₀ ++ X₀) ++ (FreeGroup.invRev H ++ Y₀)) := by
            refine isReduced_append_of_ends hXX_red (isReduced_suffix_pub hsub_XY) ?_
            intro a b ha hb
            rw [List.getLast?_append_of_ne_nil _ hX0_ne] at ha
            exact ends_of_isReduced_append hsub_XY a b ha hb
          have h_left4 : FreeGroup.IsReduced (((X₀ ++ X₀) ++ (FreeGroup.invRev H ++ Y₀)) ++ Y₀) := by
            refine isReduced_append_of_ends h_left3 hY0_cyc.1 ?_
            intro a b ha hb
            rw [List.getLast?_append_of_ne_nil _ (by simp [hY0_ne]),
                List.getLast?_append_of_ne_nil _ hY0_ne] at ha
            exact ends_of_isReduced_append hYY_red a b ha hb
          have h_all6 : FreeGroup.IsReduced
              ((((X₀ ++ X₀) ++ (FreeGroup.invRev H ++ Y₀)) ++ Y₀) ++ H) := by
            refine isReduced_append_of_ends h_left4 hH_red ?_
            intro a b ha hb
            rw [List.getLast?_append_of_ne_nil _ hY0_ne] at ha
            exact ends_of_isReduced_append (isReduced_prefix_pub hsub_YX) a b ha hb
          have hW_cyc : IsCycRed (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) := by
            have hassoc : ((((X₀ ++ X₀) ++ (FreeGroup.invRev H ++ Y₀)) ++ Y₀) ++ H) =
                X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H := by simp [List.append_assoc]
            rw [hassoc] at h_all6
            refine isCycRed_of_ends h_all6 ?_
            intro a b ha hb
            have ha' : X₀.head? = some a := by
              rcases X₀ with _ | ⟨x0, xs⟩
              · exact absurd rfl hX0_ne
              · simpa using ha
            have hb' : (Y₀ ++ H).getLast? = some b := by
              have hne_YH : Y₀ ++ H ≠ [] := by simp [hY0_ne]
              have hsplit : X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H =
                  (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀) ++ (Y₀ ++ H) := by simp [List.append_assoc]
              rw [hsplit, List.getLast?_append_of_ne_nil _ hne_YH] at hb
              exact hb
            exact ends_of_isReduced_append hsub_YX b a hb' ha'
          have hS_conj : IsConj (FreeGroup.mk S₀)
              (FreeGroup.mk (X₀ ++ FreeGroup.invRev H ++ Y₀ ++ H)) := by
            refine IsConj.trans hrot1.isConj_mk ?_
            rw [isConj_iff]
            refine ⟨(FreeGroup.mk u)⁻¹, ?_⟩
            rw [hX_tw, hY_tw, hinvH]
            dsimp [H]
            simp only [mk_append, mk_invRev]
            group
          refine ⟨X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H,
            PantsForm.formII X₀ Y₀ H hX0_ne hY0_ne hS_conj hW_cyc, ?_⟩
          rw [isConj_iff]
          refine ⟨(FreeGroup.mk u)⁻¹ * FreeGroup.mk X, ?_⟩
          have hX_mk : FreeGroup.mk X = FreeGroup.mk u * FreeGroup.mk X₀ * (FreeGroup.mk u)⁻¹ := by
            conv_lhs => rw [hX_tw]
            simp only [mk_append, mk_invRev]
          have hY_mk : FreeGroup.mk Y = FreeGroup.mk v * FreeGroup.mk Y₀ * (FreeGroup.mk v)⁻¹ := by
            conv_lhs => rw [hY_tw]
            simp only [mk_append, mk_invRev]
          simp only [mk_append, hinvH]
          dsimp [H]
          simp only [mk_append, mk_invRev]
          rw [hX_mk, hY_mk]
          group
  | succ m ih =>
      intro S₁ S₂ h hlen hh_red hrot1 hrot2
      rcases h with _ | ⟨hf, hrest⟩
      · exact ih S₁ S₂ [] (Nat.zero_le _) hh_red hrot1 hrot2
      · have hS1_ne : S₁ ≠ [] := hrot1.ne_nil hS0_ne
        have hS2_ne : S₂ ≠ [] := hrot2.ne_nil hS0_ne
        have hS1_cyc : IsCycRed S₁ := hrot1.isCycRed hS0_cyc
        have hS2_cyc : IsCycRed S₂ := hrot2.isCycRed hS0_cyc
        obtain ⟨s1_init, s1_last, hs1_cat⟩ : ∃ si sl, S₁ = si ++ [sl] := by
          rcases List.eq_nil_or_concat S₁ with h0 | ⟨si, sl, hc⟩
          · exact absurd h0 hS1_ne
          · exact ⟨si, sl, by rwa [List.concat_eq_append] at hc⟩
        -- Junction 1: S₁ | (hf :: hrest)
        by_cases hj1 : s1_last = invAtom hf
        · have hrot1' : IsRot S₀ (s1_last :: s1_init) :=
            hrot1.trans (by rw [hs1_cat]; exact ⟨s1_init, [s1_last], rfl, rfl⟩)
          have hlen' : hrest.length ≤ m := by simp at hlen; omega
          have hred' : FreeGroup.IsReduced hrest := isReduced_suffix_pub (L₁ := [hf]) hh_red
          obtain ⟨W, hpf, hconj⟩ := ih (s1_last :: s1_init) S₂ hrest hlen' hred' hrot1' hrot2
          refine ⟨W, hpf, IsConj.trans ?_ hconj⟩
          rw [isConj_iff]
          refine ⟨FreeGroup.mk [s1_last], ?_⟩
          have hmk_hf : FreeGroup.mk [hf] = (FreeGroup.mk [s1_last])⁻¹ := by
            subst hj1; rcases hf with ⟨i, b⟩; cases b <;> rfl
          rw [hs1_cat, mk_append]
          have hc1 : FreeGroup.mk (hf :: hrest) = FreeGroup.mk [hf] * FreeGroup.mk hrest :=
            mk_append [hf] hrest
          have hc2 : FreeGroup.mk (s1_last :: s1_init) =
              FreeGroup.mk [s1_last] * FreeGroup.mk s1_init := mk_append [s1_last] s1_init
          rw [hc1, hc2, hmk_hf]
          group
        · -- Split (hf :: hrest) = h_init ++ [hl]
          obtain ⟨h_init, hl, hh_cat⟩ : ∃ hi hl, hf :: hrest = hi ++ [hl] := by
            rcases List.eq_nil_or_concat (hf :: hrest) with h0 | ⟨hi, hl, hc⟩
            · simp at h0
            · exact ⟨hi, hl, by rwa [List.concat_eq_append] at hc⟩
          have hinit_len : h_init.length ≤ m := by
            have := congrArg List.length hh_cat
            simp at this hlen; omega
          have hinit_red : FreeGroup.IsReduced h_init :=
            isReduced_prefix_pub (hh_cat ▸ hh_red)
          rcases hs2_cons : S₂ with _ | ⟨s2_first, s2_rest⟩
          · exact absurd hs2_cons hS2_ne
          · -- Junction 2: (h_init ++ [hl]) | (s2_first :: s2_rest)
            by_cases hj2 : hl = invAtom s2_first
            · have hrot2' : IsRot S₀ (s2_rest ++ [s2_first]) :=
                hrot2.trans (by rw [hs2_cons]; exact ⟨[s2_first], s2_rest, rfl, rfl⟩)
              obtain ⟨W, hpf, hconj⟩ := ih S₁ (s2_rest ++ [s2_first]) h_init hinit_len hinit_red hrot1 hrot2'
              refine ⟨W, hpf, IsConj.trans ?_ hconj⟩
              have heq_prod :
                  FreeGroup.mk S₁ * FreeGroup.mk (hf :: hrest) * FreeGroup.mk (s2_first :: s2_rest) *
                    (FreeGroup.mk (hf :: hrest))⁻¹ =
                  FreeGroup.mk S₁ * FreeGroup.mk h_init * FreeGroup.mk (s2_rest ++ [s2_first]) *
                    (FreeGroup.mk h_init)⁻¹ := by
                have hmk_hl : FreeGroup.mk [hl] = (FreeGroup.mk [s2_first])⁻¹ := by
                  subst hj2; rcases s2_first with ⟨i, b⟩; cases b <;> rfl
                rw [hh_cat, mk_append, hmk_hl]
                have hc2 : FreeGroup.mk (s2_first :: s2_rest) =
                    FreeGroup.mk [s2_first] * FreeGroup.mk s2_rest := mk_append [s2_first] s2_rest
                rw [hc2, mk_append]
                group
              rw [heq_prod]
            · -- Split S₂ = s2_init ++ [s2_last]
              obtain ⟨s2_init, s2_last, hs2_cat⟩ : ∃ si sl, s2_first :: s2_rest = si ++ [sl] := by
                rcases List.eq_nil_or_concat (s2_first :: s2_rest) with h0 | ⟨si, sl, hc⟩
                · simp at h0
                · exact ⟨si, sl, by rwa [List.concat_eq_append] at hc⟩
              -- Junction 3: S₂ | invRev h  (s2_last = hl)
              by_cases hj3 : s2_last = hl
              · subst hj3
                have hrot2' : IsRot S₀ (s2_last :: s2_init) :=
                  hrot2.trans (by rw [hs2_cons, hs2_cat]; exact ⟨s2_init, [s2_last], rfl, rfl⟩)
                obtain ⟨W, hpf, hconj⟩ := ih S₁ (s2_last :: s2_init) h_init hinit_len hinit_red hrot1 hrot2'
                refine ⟨W, hpf, IsConj.trans ?_ hconj⟩
                have heq_prod :
                    FreeGroup.mk S₁ * FreeGroup.mk (hf :: hrest) * FreeGroup.mk (s2_first :: s2_rest) *
                      (FreeGroup.mk (hf :: hrest))⁻¹ =
                    FreeGroup.mk S₁ * FreeGroup.mk h_init * FreeGroup.mk (s2_last :: s2_init) *
                      (FreeGroup.mk h_init)⁻¹ := by
                  rw [hh_cat, hs2_cat, mk_append, mk_append]
                  have hc2 : FreeGroup.mk (s2_last :: s2_init) =
                      FreeGroup.mk [s2_last] * FreeGroup.mk s2_init := mk_append [s2_last] s2_init
                  rw [hc2]
                  group
                rw [heq_prod]
              · -- Split S₁ = s1_first :: s1_rest
                rcases hs1_cons : S₁ with _ | ⟨s1_first, s1_rest⟩
                · exact absurd hs1_cons hS1_ne
                · -- Junction 4: invRev h | S₁  (hf = s1_first)
                  by_cases hj4 : hf = s1_first
                  · subst hj4
                    have hrot1' : IsRot S₀ (s1_rest ++ [hf]) :=
                      hrot1.trans (by rw [hs1_cons]; exact ⟨[hf], s1_rest, rfl, rfl⟩)
                    have hlen' : hrest.length ≤ m := by simp at hlen; omega
                    have hred' : FreeGroup.IsReduced hrest := isReduced_suffix_pub (L₁ := [hf]) hh_red
                    obtain ⟨W, hpf, hconj⟩ := ih (s1_rest ++ [hf]) (s2_first :: s2_rest) hrest hlen' hred' hrot1' (hs2_cons ▸ hrot2)
                    refine ⟨W, hpf, IsConj.trans ?_ hconj⟩
                    rw [isConj_iff]
                    refine ⟨(FreeGroup.mk [hf])⁻¹, ?_⟩
                    have hc1 : FreeGroup.mk (hf :: s1_rest) = FreeGroup.mk [hf] * FreeGroup.mk s1_rest :=
                      mk_append [hf] s1_rest
                    have hc2 : FreeGroup.mk (hf :: hrest) = FreeGroup.mk [hf] * FreeGroup.mk hrest :=
                      mk_append [hf] hrest
                    rw [hc1, hc2, mk_append]
                    group
                  · -- None of the 4 junctions cancel: Form I!
                    have hh_ne : hf :: hrest ≠ [] := by simp
                    have hinv_h_ne : FreeGroup.invRev (hf :: hrest) ≠ [] := by
                      intro h0; have := congrArg List.length h0; simp at this
                    have h12_red : FreeGroup.IsReduced ((s1_first :: s1_rest) ++ (hf :: hrest)) := by
                      refine isReduced_append_of_ends (hs1_cons ▸ hS1_cyc.1) hh_red ?_
                      intro a b ha hb
                      rw [← hs1_cons, hs1_cat, List.getLast?_concat] at ha
                      cases ha; cases hb
                      exact hj1
                    have h123_red : FreeGroup.IsReduced
                        (((s1_first :: s1_rest) ++ (hf :: hrest)) ++ (s2_first :: s2_rest)) := by
                      refine isReduced_append_of_ends h12_red (hs2_cons ▸ hS2_cyc.1) ?_
                      intro a b ha hb
                      rw [List.getLast?_append_of_ne_nil _ hh_ne, hh_cat, List.getLast?_concat] at ha
                      cases ha; cases hb
                      exact hj2
                    have h1234_red : FreeGroup.IsReduced
                        ((((s1_first :: s1_rest) ++ (hf :: hrest)) ++ (s2_first :: s2_rest)) ++
                          FreeGroup.invRev (hf :: hrest)) := by
                      refine isReduced_append_of_ends h123_red (isReduced_invRev_pub hh_red) ?_
                      intro a b ha hb
                      rw [List.getLast?_append_of_ne_nil _ (by simp), hs2_cat, List.getLast?_concat] at ha
                      rw [head?_invRev, hh_cat, List.getLast?_concat] at hb
                      cases ha
                      simp only [Option.map_some, Option.some.injEq] at hb
                      subst hb
                      rw [invAtom_invol]
                      exact hj3
                    have hW_cyc : IsCycRed
                        ((s1_first :: s1_rest) ++ (hf :: hrest) ++ (s2_first :: s2_rest) ++
                          FreeGroup.invRev (hf :: hrest)) := by
                      refine isCycRed_of_ends h1234_red ?_
                      intro a b ha hb
                      cases ha
                      rw [List.getLast?_append_of_ne_nil _ hinv_h_ne, getLast?_invRev] at hb
                      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hb
                      subst hb
                      intro heq
                      exact hj4 (by simpa [invAtom_invol] using congrArg invAtom heq)
                    refine ⟨(s1_first :: s1_rest) ++ (hf :: hrest) ++ (s2_first :: s2_rest) ++
                        FreeGroup.invRev (hf :: hrest),
                      PantsForm.formI _ _ _ (by simp) hh_ne (hs1_cons ▸ hrot1)
                        ((hs1_cons ▸ hrot1).symm.trans (hs2_cons ▸ hrot2)) hW_cyc, ?_⟩
                    simp only [mk_append, mk_invRev]
                    exact IsConj.refl _


/-! ## Section 3: Length-4 `PantsForm` Classification (`two_squares_conj_P2b2`) & RHS Core Form -/

def isRotAtom (u v : List Atom) : Bool :=
  (List.range (v.length + 1)).any (fun i => decide (v.drop i ++ v.take i = u))

theorem isRotAtom_of_isRot {u v : List Atom} (h : IsRot u v) : isRotAtom u v = true := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  unfold isRotAtom
  refine List.any_eq_true.mpr ⟨s.length, ?_, ?_⟩
  · simp
  · simp

def atomOfFin4 : Fin 4 → Atom
  | 0 => (0, true)
  | 1 => (0, false)
  | 2 => (1, true)
  | 3 => (1, false)

def fin4OfAtom : Atom → Fin 4
  | (0, true)  => 0
  | (0, false) => 1
  | (1, true)  => 2
  | (1, false) => 3

theorem atomOfFin4_fin4OfAtom (a : Atom) : atomOfFin4 (fin4OfAtom a) = a := by
  rcases a with ⟨i, b⟩
  fin_cases i <;> cases b <;> rfl

private theorem list_len1 {α : Type*} {L : List α} (h : L.length = 1) : ∃ x, L = [x] := by
  rcases L with _ | ⟨x, _ | _⟩
  · simp at h
  · exact ⟨x, rfl⟩
  · simp at h

private theorem list_len2 {α : Type*} {L : List α} (h : L.length = 2) : ∃ x y, L = [x, y] := by
  rcases L with _ | ⟨x, _ | ⟨y, _ | _⟩⟩
  · simp at h
  · simp at h
  · exact ⟨x, y, rfl⟩
  · simp at h

def wP2b2Pos : List Atom := [(0, true), (0, true), (1, true), (1, true)]
def wP2b2Neg : List Atom := [(1, false), (1, false), (0, false), (0, false)]

private theorem wP2b2_props :
    FreeGroup.mk wP2b2Pos = P ^ 2 * b ^ 2 ∧
    FreeGroup.mk wP2b2Neg = (P ^ 2 * b ^ 2)⁻¹ ∧
    IsCycRed wP2b2Pos ∧ IsCycRed wP2b2Neg := by
  refine ⟨by decide, by decide,
    ⟨FreeGroup.isReduced_iff_reduce_eq.mpr rfl, by decide⟩,
    ⟨FreeGroup.isReduced_iff_reduce_eq.mpr rfl, by decide⟩⟩

private theorem l4_P2b2_checks :
    (∀ i j : Fin 4, isRotAtom [atomOfFin4 i, atomOfFin4 j, atomOfFin4 i, atomOfFin4 j] wP2b2Pos = false) ∧
    (∀ i j : Fin 4, isRotAtom [atomOfFin4 i, atomOfFin4 j, atomOfFin4 i, atomOfFin4 j] wP2b2Neg = false) ∧
    (∀ i j : Fin 4, isRotAtom [atomOfFin4 i, atomOfFin4 j, atomOfFin4 i, invAtom (atomOfFin4 j)] wP2b2Pos = false) ∧
    (∀ i j : Fin 4, isRotAtom [atomOfFin4 i, atomOfFin4 j, atomOfFin4 i, invAtom (atomOfFin4 j)] wP2b2Neg = false) ∧
    (∀ i j : Fin 4, isRotAtom [atomOfFin4 i, atomOfFin4 i, atomOfFin4 j, atomOfFin4 j] wP2b2Pos = true →
      ((atomOfFin4 i = (0, true) ∧ atomOfFin4 j = (1, true)) ∨
       (atomOfFin4 i = (1, true) ∧ atomOfFin4 j = (0, true)))) ∧
    (∀ i j : Fin 4, isRotAtom [atomOfFin4 i, atomOfFin4 i, atomOfFin4 j, atomOfFin4 j] wP2b2Neg = true →
      ((atomOfFin4 i = (1, false) ∧ atomOfFin4 j = (0, false)) ∨
       (atomOfFin4 i = (0, false) ∧ atomOfFin4 j = (1, false)))) := by
  decide

private theorem isCycRed_double_of_isCycRed {S₁ : List Atom} (h : IsCycRed S₁) :
    IsCycRed (S₁ ++ S₁) := by
  have hred : FreeGroup.IsReduced (S₁ ++ S₁) := by
    refine isReduced_append_of_ends h.1 h.1 ?_
    intro x y hx hy
    exact ends_of_isCycRed h y x hy hx
  refine isCycRed_of_ends hred ?_
  intro x y hx hy
  rcases S₁ with _ | ⟨s0, ss⟩
  · simp at hx
  · have hx' : (s0 :: ss).head? = some x := by simpa using hx
    have hy' : (s0 :: ss).getLast? = some y := by
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hy
      exact hy
    exact ends_of_isCycRed h x y hx' hy'

private theorem expSum0_conj_eq {u v : F} (h : IsConj u v) :
    Bluepug.expSum 0 u = Bluepug.expSum 0 v := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  simp [Bluepug.expSum_mul, Bluepug.expSum_inv]

/-- General length-4 corollary of `pants_normal_form`: if `u² v²` is conjugate in `F` to
`(P² b²)^η` (`η ∈ {1, -1}`), then `u * v` is conjugate in `F` to `(P * b)^η`. -/
theorem two_squares_conj_P2b2 {u v : F} {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hconj : IsConj (u ^ 2 * v ^ 2) ((P ^ 2 * b ^ 2) ^ η)) :
    IsConj (u * v) ((P * b) ^ η) := by
  set S := u * v
  have hprod : S * (v⁻¹ * S * (v⁻¹)⁻¹) = u ^ 2 * v ^ 2 := by
    dsimp [S]; simp [sq, mul_assoc]
  have hS_ne : S ≠ 1 := by
    intro h0
    have h1 : u ^ 2 * v ^ 2 = 1 := by rw [← hprod, h0]; simp
    rw [h1] at hconj
    have hexp := expSum0_conj_eq hconj
    have h0exp : Bluepug.expSum 0 (1 : F) = 0 := by decide
    rw [h0exp] at hexp
    rcases hη with rfl | rfl <;>
      (simp [P, b, sq, Bluepug.expSum_mul, Bluepug.expSum_inv, Bluepug.expSum_of] at hexp)
  obtain ⟨wS, S₀, hS0_ne, hS0_cyc, _, hS_tw⟩ := exists_cycRed_core S hS_ne
  have hS_mk : S = FreeGroup.mk wS * FreeGroup.mk S₀ * (FreeGroup.mk wS)⁻¹ := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := S), hS_tw]
    simp only [mk_append, mk_invRev]
  obtain ⟨W, hpf, hW_conj⟩ := pants_normal_form hS0_ne hS0_cyc (FreeGroup.mk wS) (v⁻¹ * FreeGroup.mk wS)
  have hS_conj_S0 : IsConj S (FreeGroup.mk S₀) :=
    isConj_iff.mpr ⟨(FreeGroup.mk wS)⁻¹, by rw [hS_mk]; group⟩
  have hLHS_eq : (FreeGroup.mk wS * FreeGroup.mk S₀ * (FreeGroup.mk wS)⁻¹) *
      ((v⁻¹ * FreeGroup.mk wS) * FreeGroup.mk S₀ * (v⁻¹ * FreeGroup.mk wS)⁻¹) = u ^ 2 * v ^ 2 := by
    rw [← hprod, hS_mk]; group
  rw [hLHS_eq] at hW_conj
  have hW_target : IsConj (FreeGroup.mk W) ((P ^ 2 * b ^ 2) ^ η) :=
    hW_conj.symm.trans hconj
  let W4 : List Atom := if η = 1 then wP2b2Pos else wP2b2Neg
  have hW4_mk : FreeGroup.mk W4 = (P ^ 2 * b ^ 2) ^ η := by
    rcases hη with rfl | rfl
    · simpa [W4] using wP2b2_props.1
    · simpa [W4] using wP2b2_props.2.1
  have hW4_cyc : IsCycRed W4 := by
    rcases hη with rfl | rfl
    · simpa [W4] using wP2b2_props.2.2.1
    · simpa [W4] using wP2b2_props.2.2.2
  rw [← hW4_mk] at hW_target
  rcases hpf with ⟨S₁, hrot1⟩ | ⟨S₁, h, S₂, hS1_ne, hh_ne, hrot1, hrot12, hW_cyc⟩ |
      ⟨X₀, Y₀, H, hX0_ne, hY0_ne, hS0_XY, hW_cyc⟩
  · -- Impossible: square S₁ ++ S₁
    exfalso
    have hS1_cyc : IsCycRed S₁ := hrot1.isCycRed hS0_cyc
    have hS1_ne : S₁ ≠ [] := hrot1.ne_nil hS0_ne
    have hrotW := isRot_of_isConj_cycRed (isCycRed_double_of_isCycRed hS1_cyc) hW4_cyc
      (by simp [hS1_ne]) hW_target
    have hlen4 : (S₁ ++ S₁).length = 4 := by
      have hl := hrotW.length_eq
      rcases hη with rfl | rfl <;> simpa [W4, wP2b2Pos, wP2b2Neg] using hl
    have hlen2 : S₁.length = 2 := by simp at hlen4; omega
    obtain ⟨z1, z2, rfl⟩ := list_len2 hlen2
    have hrb := isRotAtom_of_isRot hrotW
    rw [← atomOfFin4_fin4OfAtom z1, ← atomOfFin4_fin4OfAtom z2] at hrb
    rcases hη with rfl | rfl
    · exact absurd hrb (by simpa [W4] using l4_P2b2_checks.1 (fin4OfAtom z1) (fin4OfAtom z2))
    · exact absurd hrb (by simpa [W4] using l4_P2b2_checks.2.1 (fin4OfAtom z1) (fin4OfAtom z2))
  · -- Impossible: Form I at length 4
    exfalso
    have hrotW := isRot_of_isConj_cycRed hW_cyc hW4_cyc (by simp [hS1_ne]) hW_target
    have hlen4 : (S₁ ++ h ++ S₂ ++ FreeGroup.invRev h).length = 4 := by
      have hl := hrotW.length_eq
      rcases hη with rfl | rfl <;> simpa [W4, wP2b2Pos, wP2b2Neg] using hl
    have hs1_pos : 1 ≤ S₁.length := List.length_pos_iff.mpr hS1_ne
    have hh_pos : 1 ≤ h.length := List.length_pos_iff.mpr hh_ne
    have hs2_eq : S₂.length = S₁.length := hrot12.symm.length_eq
    have hs1_len1 : S₁.length = 1 := by simp [hs2_eq] at hlen4; omega
    have hh_len1 : h.length = 1 := by simp [hs2_eq] at hlen4; omega
    obtain ⟨g0, rfl⟩ := list_len1 hs1_len1
    obtain ⟨k0, rfl⟩ := list_len1 hh_len1
    have hs2_eq_g0 : S₂ = [g0] := by
      obtain ⟨p, s, hp, rfl⟩ := hrot12
      rcases p with _ | ⟨x, _ | _⟩
      · simp at hp; subst hp; rfl
      · simp at hp; obtain ⟨rfl, rfl⟩ := hp; rfl
      · simp at hp
    subst hs2_eq_g0
    have hinv_k0 : FreeGroup.invRev [k0] = [invAtom k0] := by rcases k0 with ⟨i, b⟩; rfl
    rw [hinv_k0] at hrotW
    have hrb := isRotAtom_of_isRot hrotW
    rw [← atomOfFin4_fin4OfAtom g0, ← atomOfFin4_fin4OfAtom k0] at hrb
    rcases hη with rfl | rfl
    · exact absurd hrb (by simpa [W4] using l4_P2b2_checks.2.2.1 (fin4OfAtom g0) (fin4OfAtom k0))
    · exact absurd hrb (by simpa [W4] using l4_P2b2_checks.2.2.2.1 (fin4OfAtom g0) (fin4OfAtom k0))
  · -- Form II at length 4: X₀ = [x0], Y₀ = [y0], H = []
    have hrotW := isRot_of_isConj_cycRed hW_cyc hW4_cyc (by simp [hX0_ne]) hW_target
    have hlen4 : (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H).length = 4 := by
      have hl := hrotW.length_eq
      rcases hη with rfl | rfl <;> simpa [W4, wP2b2Pos, wP2b2Neg] using hl
    have hx_pos : 1 ≤ X₀.length := List.length_pos_iff.mpr hX0_ne
    have hy_pos : 1 ≤ Y₀.length := List.length_pos_iff.mpr hY0_ne
    have hH_len0 : H.length = 0 := by simp at hlen4; omega
    have hH_nil : H = [] := List.eq_nil_of_length_eq_zero hH_len0
    subst hH_nil
    have hx_len1 : X₀.length = 1 := by simp at hlen4; omega
    have hy_len1 : Y₀.length = 1 := by simp at hlen4; omega
    obtain ⟨x0, rfl⟩ := list_len1 hx_len1
    obtain ⟨y0, rfl⟩ := list_len1 hy_len1
    have hrb : isRotAtom [x0, x0, y0, y0] W4 = true := isRotAtom_of_isRot (by simpa using hrotW)
    have hS_xy : IsConj S (FreeGroup.mk [x0, y0]) :=
      hS_conj_S0.trans (by simpa using hS0_XY)
    rw [← atomOfFin4_fin4OfAtom x0, ← atomOfFin4_fin4OfAtom y0] at hrb
    rcases hη with rfl | rfl
    · have hcases := l4_P2b2_checks.2.2.2.2.1 (fin4OfAtom x0) (fin4OfAtom y0) (by simpa [W4] using hrb)
      rw [atomOfFin4_fin4OfAtom, atomOfFin4_fin4OfAtom] at hcases
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [zpow_one] using hS_xy
      · refine hS_xy.trans ?_
        rw [zpow_one]
        have hrot_pb : @IsRot Atom [(1, true), (0, true)] [(0, true), (1, true)] :=
          ⟨[(1, true)], [(0, true)], rfl, rfl⟩
        simpa using hrot_pb.isConj_mk
    · have hcases := l4_P2b2_checks.2.2.2.2.2 (fin4OfAtom x0) (fin4OfAtom y0) (by simpa [W4] using hrb)
      rw [atomOfFin4_fin4OfAtom, atomOfFin4_fin4OfAtom] at hcases
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hmk : FreeGroup.mk [(1, false), (0, false)] = (P * b) ^ (-1 : ℤ) := by decide
        rwa [← hmk]
      · refine hS_xy.trans ?_
        have hmk : FreeGroup.mk [(1, false), (0, false)] = (P * b) ^ (-1 : ℤ) := by decide
        rw [← hmk]
        have hrot_bp : @IsRot Atom [(0, false), (1, false)] [(1, false), (0, false)] :=
          ⟨[(0, false)], [(1, false)], rfl, rfl⟩
        exact hrot_bp.isConj_mk

/-! ### Three Capped `c_k` Corollaries in `G = B₃` -/

def cIF : F := b * P * P * b
def cIIF : F := P⁻¹ * b⁻¹ * P * b⁻¹
def cIIIF : F := b⁻¹ * P * b⁻¹ * P⁻¹

theorem π_cF : π cIF = π P ∧ π cIIF = π P ∧ π cIIIF = π P := by
  have hR : π R = 1 := (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
  refine ⟨?_, ?_, ?_⟩
  · have h1 : cIF * P⁻¹ = b * R * b⁻¹ := by decide
    have h2 := congrArg π h1
    simp only [map_mul, map_inv, hR, mul_one, mul_inv_cancel] at h2
    exact mul_inv_eq_one.mp h2
  · have h1 : cIIF * P⁻¹ = P⁻¹ * R⁻¹ * P := by decide
    have h2 := congrArg π h1
    simp only [map_mul, map_inv, hR, inv_one, mul_one, inv_mul_cancel] at h2
    exact mul_inv_eq_one.mp h2
  · have h1 : cIIIF * P⁻¹ = R⁻¹ := by decide
    have h2 := congrArg π h1
    simp only [map_mul, map_inv, hR, inv_one] at h2
    exact mul_inv_eq_one.mp h2

private theorem isConj_zpow {G₀ : Type*} [Group G₀] {x y : G₀} (h : IsConj x y) (k : ℤ) :
    IsConj (x ^ k) (y ^ k) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨g, ?_⟩
  simp

private theorem isConj_map {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →* G₂) {x y : G₁}
    (h : IsConj x y) : IsConj (φ x) (φ y) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨φ g, ?_⟩
  simp

theorem capped_cI_conj_b {u v : F} {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (h : IsConj (u ^ 2 * v ^ 2) (cIF ^ (-δ))) :
    IsConj (π (u * v)) (π b ^ δ) := by
  have hcI : IsConj cIF (P ^ 2 * b ^ 2) := by
    refine isConj_iff.mpr ⟨b⁻¹, ?_⟩
    decide
  have h1 : IsConj (u ^ 2 * v ^ 2) ((P ^ 2 * b ^ 2) ^ (-δ)) :=
    h.trans (isConj_zpow hcI (-δ))
  have hnd : -δ = 1 ∨ -δ = -1 := by rcases hδ with rfl | rfl <;> simp
  have huv : IsConj (u * v) ((P * b) ^ (-δ)) := two_squares_conj_P2b2 hnd h1
  have hpi : IsConj (π (u * v)) (π (P * b) ^ (-δ)) := by
    simpa [map_zpow] using isConj_map π huv
  refine hpi.trans ?_
  have hxb : IsConj (π (P * b) ^ (-δ)) (((π b)⁻¹) ^ (-δ)) := isConj_zpow x_conj_binv (-δ)
  simpa [inv_zpow', neg_neg] using hxb

def autII : F ≃* F :=
  autOf P⁻¹ (P * b⁻¹) P⁻¹ (b⁻¹ * P⁻¹)
    (by decide) (by decide) (by decide) (by decide)

def autIII : F ≃* F :=
  autOf (b⁻¹ * P) P⁻¹ b⁻¹ (b⁻¹ * P⁻¹)
    (by decide) (by decide) (by decide) (by decide)

theorem capped_cII_conj_b {u v : F} {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (h : IsConj (u ^ 2 * v ^ 2) (cIIF ^ (-δ))) :
    IsConj (π (u * v)) (π b ^ δ) := by
  have hc : autII (P ^ 2 * b ^ 2) = cIIF := by
    have hp : autII P = P⁻¹ := by simp [autII, P]
    have hb : autII b = P * b⁻¹ := by simp [autII, b]
    rw [map_mul, map_pow, map_pow, hp, hb]
    decide
  have hinv_conj : IsConj ((autII.symm u) ^ 2 * (autII.symm v) ^ 2) ((P ^ 2 * b ^ 2) ^ (-δ)) := by
    have hm := isConj_map autII.symm.toMonoidHom h
    rw [← hc] at hm
    simpa [map_mul, map_pow, map_zpow] using hm
  have hnd : -δ = 1 ∨ -δ = -1 := by rcases hδ with rfl | rfl <;> simp
  have huv_symm := two_squares_conj_P2b2 hnd hinv_conj
  have huv := isConj_map autII.toMonoidHom huv_symm
  have hpb : autII (P * b) = b⁻¹ := by
    have hp : autII P = P⁻¹ := by simp [autII, P]
    have hb : autII b = P * b⁻¹ := by simp [autII, b]
    rw [map_mul, hp, hb]; group
  have huv' : IsConj (u * v) (b ^ δ) := by
    simpa [map_mul, map_zpow, hpb, inv_zpow', neg_neg] using huv
  simpa [map_zpow] using isConj_map π huv'

theorem capped_cIII_conj_b {u v : F} {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (h : IsConj (u ^ 2 * v ^ 2) (cIIIF ^ (-δ))) :
    IsConj (π (u * v)) (π b ^ δ) := by
  have hc : autIII (P ^ 2 * b ^ 2) = cIIIF := by
    have hp : autIII P = b⁻¹ * P := by simp [autIII, P]
    have hb : autIII b = P⁻¹ := by simp [autIII, b]
    rw [map_mul, map_pow, map_pow, hp, hb]
    decide
  have hinv_conj : IsConj ((autIII.symm u) ^ 2 * (autIII.symm v) ^ 2) ((P ^ 2 * b ^ 2) ^ (-δ)) := by
    have hm := isConj_map autIII.symm.toMonoidHom h
    rw [← hc] at hm
    simpa [map_mul, map_pow, map_zpow] using hm
  have hnd : -δ = 1 ∨ -δ = -1 := by rcases hδ with rfl | rfl <;> simp
  have huv_symm := two_squares_conj_P2b2 hnd hinv_conj
  have huv := isConj_map autIII.toMonoidHom huv_symm
  have hpb : autIII (P * b) = b⁻¹ := by
    have hp : autIII P = b⁻¹ * P := by simp [autIII, P]
    have hb : autIII b = P⁻¹ := by simp [autIII, b]
    rw [map_mul, hp, hb]; group
  have huv' : IsConj (u * v) (b ^ δ) := by
    simpa [map_mul, map_zpow, hpb, inv_zpow', neg_neg] using huv
  simpa [map_zpow] using isConj_map π huv'

/-! ## Section 4a: Two-Involution Alternating Walk (`exists_partner_in_B`) -/

/-- Given a fixed-point-free involution `μ` on `Fin L` and an involution `τ` on `Fin L` whose
fixed-point set is `{i | inB i = true}`, the alternating `(μ, τ)` walk starting at `z₀`
(`inB z₀ = true`) terminates at a distinct boundary element `z_end ≠ z₀` (`inB z_end = true`),
and its visited set `S₀` is closed under both `μ` and `τ` and meets `B` in `{z₀, z_end}`. -/
theorem exists_partner_in_B {L : ℕ} (μ τ : Fin L → Fin L) (inB : Fin L → Bool) (z₀ : Fin L)
    (hμ_inv : ∀ i, μ (μ i) = i) (hμ_ne : ∀ i, μ i ≠ i)
    (hτ_inv : ∀ i, τ (τ i) = i)
    (hτ_fix : ∀ i, inB i = true ↔ τ i = i)
    (hz₀ : inB z₀ = true) :
    ∃ (z_end : Fin L) (inS0 : Fin L → Bool),
      inB z_end = true ∧
      z_end ≠ z₀ ∧
      (∀ i, inS0 (μ i) = inS0 i) ∧
      (∀ i, inS0 (τ i) = inS0 i) ∧
      (∀ i, inB i = true → (inS0 i = true ↔ (i = z₀ ∨ i = z_end))) ∧
      (∀ (g : Fin L → Fin 2), (∀ i, g (μ i) = g i) → (∀ i, g (τ i) = g i) →
        ∀ i, inS0 i = true → g i = g z₀) := by
  let f : Fin L → Fin L := fun i => τ (μ i)
  have hf_inj : Function.Injective f := by
    refine Function.LeftInverse.injective (g := fun i => μ (τ i)) ?_
    intro i; dsimp [f]; rw [hτ_inv, hμ_inv]
  let y : ℕ → Fin L := fun n => f^[n] z₀
  let z : ℕ → Fin L := fun n => μ (y n)
  have hy_succ : ∀ n, y (n + 1) = τ (z n) := by
    intro n; change f^[n + 1] z₀ = τ (μ (f^[n] z₀)); rw [Function.iterate_succ_apply']
  -- Step 1: By pigeonhole on `Fin (L + 1) → Fin L`, some `n < L` has `inB (z n) = true`
  have hex_hit : ∃ n, inB (z n) = true := by
    by_contra hno
    have hno' : ∀ n, inB (z n) ≠ true := fun n hn => hno ⟨n, hn⟩
    have hcard : Fintype.card (Fin L) < Fintype.card (Fin (L + 1)) := by simp
    obtain ⟨a, b, hab_ne, hab_eq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (L + 1) => y k.1) hcard
    have hex_pair : ∃ m : ℕ, ∃ k < m, y k = y m := by
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hab_ne) with hlt | hgt
      · exact ⟨b.1, a.1, hlt, hab_eq⟩
      · exact ⟨a.1, b.1, hgt, hab_eq.symm⟩
    let m₀ := Nat.find hex_pair
    have hm₀_spec : ∃ k < m₀, y k = y m₀ := Nat.find_spec hex_pair
    obtain ⟨k₀, hk₀_lt, hk₀_eq⟩ := hm₀_spec
    rcases hm₀_eq : m₀ with _ | m'
    · rw [hm₀_eq] at hk₀_lt; omega
    · rw [hm₀_eq] at hk₀_lt hk₀_eq
      rcases k₀ with _ | k'
      · have hz0_fix : τ z₀ = z₀ := (hτ_fix z₀).mp hz₀
        have heq1 : z₀ = τ (z m') := by simpa [y, hy_succ] using hk₀_eq
        have heq2 : z m' = z₀ := by
          have := congrArg τ heq1
          rw [hz0_fix, hτ_inv] at this
          exact this.symm
        exact hno' m' (heq2 ▸ hz₀)
      · have hy_f : f (y k') = f (y m') := by
          change f^[k' + 1] z₀ = f^[m' + 1] z₀ at hk₀_eq
          rwa [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hk₀_eq
        have hy_eq' : y k' = y m' := hf_inj hy_f
        have hlt_m0 : m' < m₀ := by omega
        exact Nat.find_min hex_pair hlt_m0 ⟨k', by omega, hy_eq'⟩
  -- Step 2: Take the least `T` with `inB (z T) = true`
  let T := Nat.find hex_hit
  have hT_inB : inB (z T) = true := Nat.find_spec hex_hit
  have hT_min : ∀ r < T, inB (z r) = false := by
    intro r hr
    cases hb : inB (z r)
    · rfl
    · exact absurd hb (Nat.find_min hex_hit hr)
  -- Step 3: Palindrome contradiction shows `z T ≠ z₀`
  have hzT_ne : z T ≠ z₀ := by
    intro heq0
    have hpal : ∀ k ≤ T, z (T - k) = y k := by
      intro k
      induction k with
      | zero => simpa [y] using heq0
      | succ k ih =>
          intro hk_le
          have hk_lt : k < T := by omega
          have hprev : z (T - k) = y k := ih (by omega)
          have hy_prev : y (T - k) = z k := by
            have := congrArg μ hprev
            simpa [z, hμ_inv] using this
          have hsub : T - k = (T - (k + 1)) + 1 := by omega
          rw [hsub, hy_succ] at hy_prev
          have hnext := congrArg τ hy_prev
          rw [hτ_inv] at hnext
          exact hnext.trans (hy_succ k).symm
    rcases Nat.even_or_odd' T with ⟨q, hTq | hTq⟩
    · have hmid := hpal q (by omega)
      have hsub : T - q = q := by omega
      rw [hsub] at hmid
      exact hμ_ne (y q) hmid
    · have hmid := hpal (q + 1) (by omega)
      have hsub : T - (q + 1) = q := by omega
      rw [hsub, hy_succ] at hmid
      have hfix_q : inB (z q) = true := (hτ_fix (z q)).mpr hmid.symm
      have hnfix_q : inB (z q) = false := hT_min q (by omega)
      rw [hfix_q] at hnfix_q; cases hnfix_q
  -- Step 4: Define `inS0` and check invariance under `μ`, `τ`, and intersection with `B`
  let inS0 : Fin L → Bool := fun i =>
    (List.range (T + 1)).any (fun r => decide (i = y r ∨ i = z r))
  have mem_inS0 : ∀ i, inS0 i = true ↔ ∃ r ≤ T, i = y r ∨ i = z r := by
    intro i
    simp only [inS0, List.any_eq_true, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨r, hr, h⟩; exact ⟨r, by omega, h⟩
    · rintro ⟨r, hr, h⟩; exact ⟨r, by omega, h⟩
  have hμ_S0 : ∀ i, inS0 (μ i) = inS0 i := by
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [mem_inS0, mem_inS0]
    constructor
    · rintro ⟨r, hr, h | h⟩
      · exact ⟨r, hr, Or.inr (by have := congrArg μ h; simpa [z, hμ_inv] using this)⟩
      · exact ⟨r, hr, Or.inl (by have := congrArg μ h; simpa [z, hμ_inv] using this)⟩
    · rintro ⟨r, hr, h | h⟩
      · subst h; exact ⟨r, hr, Or.inr rfl⟩
      · subst h; exact ⟨r, hr, Or.inl (hμ_inv (y r))⟩
  have hτ_S0 : ∀ i, inS0 (τ i) = inS0 i := by
    suffices himp : ∀ i, inS0 i = true → inS0 (τ i) = true by
      intro i
      apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => by have := himp (τ i) h; rwa [hτ_inv] at this, himp i⟩
    intro i hi
    obtain ⟨r, hr, rfl | rfl⟩ := (mem_inS0 i).mp hi
    · rcases r with _ | r'
      · have hz0_fix : τ z₀ = z₀ := (hτ_fix z₀).mp hz₀
        dsimp [y]; rw [hz0_fix]
        exact (mem_inS0 z₀).mpr ⟨0, by omega, Or.inl rfl⟩
      · rw [hy_succ, hτ_inv]
        exact (mem_inS0 (z r')).mpr ⟨r', by omega, Or.inr rfl⟩
    · by_cases hrT : r = T
      · subst hrT
        rw [(hτ_fix (z T)).mp hT_inB]
        exact (mem_inS0 (z T)).mpr ⟨T, le_rfl, Or.inr rfl⟩
      · rw [← hy_succ r]
        exact (mem_inS0 (y (r + 1))).mpr ⟨r + 1, by omega, Or.inl rfl⟩
  have hB_S0 : ∀ i, inB i = true → (inS0 i = true ↔ (i = z₀ ∨ i = z T)) := by
    intro i hiB
    rw [mem_inS0]
    constructor
    · rintro ⟨r, hr, rfl | rfl⟩
      · rcases r with _ | r'
        · exact Or.inl rfl
        · exfalso
          have hfix_y : τ (y (r' + 1)) = y (r' + 1) := (hτ_fix _).mp hiB
          rw [hy_succ, hτ_inv] at hfix_y
          have hfix_z : inB (z r') = true := (hτ_fix _).mpr hfix_y.symm
          have hnfix_z : inB (z r') = false := hT_min r' (by omega)
          rw [hfix_z] at hnfix_z; cases hnfix_z
      · by_cases hrT : r = T
        · subst hrT; exact Or.inr rfl
        · exfalso
          have hnfix_z : inB (z r) = false := hT_min r (by omega)
          rw [hiB] at hnfix_z; cases hnfix_z
    · rintro (rfl | rfl)
      · exact ⟨0, Nat.zero_le _, Or.inl rfl⟩
      · exact ⟨T, le_rfl, Or.inr rfl⟩
  have h_gen : ∀ (g : Fin L → Fin 2), (∀ i, g (μ i) = g i) → (∀ i, g (τ i) = g i) →
      ∀ i, inS0 i = true → g i = g z₀ := by
    intro g hgμ hgτ i hi
    have hy_g : ∀ r, g (y r) = g z₀ := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => rw [hy_succ, hgτ, hgμ, ih]
    obtain ⟨r, _, rfl | rfl⟩ := (mem_inS0 i).mp hi
    · exact hy_g r
    · rw [hgμ]; exact hy_g r
  exact ⟨z T, inS0, hT_inB, hzT_ne, hμ_S0, hτ_S0, hB_S0, h_gen⟩


/-! ## Section 4b: Total `atIdx` Indexing, RHS Core Form, `prodIdx`, and Unconditional `Theorem Q` -/

def atIdx (L : List Atom) (i : ℕ) : Atom :=
  L.getD i (0, true)

theorem atIdx_append (A B : List Atom) (i : ℕ) :
    atIdx (A ++ B) i = if i < A.length then atIdx A i else atIdx B (i - A.length) := by
  induction A generalizing i with
  | nil => simp [atIdx]
  | cons x xs ih =>
      rcases i with _ | j
      · simp [atIdx]
      · simp only [List.cons_append, List.length_cons]
        change atIdx (xs ++ B) j = if j + 1 < xs.length + 1 then atIdx xs j else atIdx B (j + 1 - (xs.length + 1))
        rw [ih j]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · congr 1; omega

theorem atIdx_invRev (D : List Atom) :
    ∀ (k : ℕ), k < D.length → atIdx (FreeGroup.invRev D) (D.length - 1 - k) = invAtom (atIdx D k) := by
  induction D with
  | nil => intro k hk; simp at hk
  | cons x ds ih =>
      intro k hk
      have hinv : FreeGroup.invRev (x :: ds) = FreeGroup.invRev ds ++ [invAtom x] := by
        rw [FreeGroup.invRev_cons]; rcases x with ⟨i, bv⟩; rfl
      rw [hinv, atIdx_append]
      rcases k with _ | k'
      · simp [atIdx]
      · have hk' : k' < ds.length := by simp at hk; omega
        have hlt : (x :: ds).length - 1 - (k' + 1) < (FreeGroup.invRev ds).length := by simp; omega
        rw [if_pos hlt]
        have hidx : (x :: ds).length - 1 - (k' + 1) = ds.length - 1 - k' := by simp; omega
        rw [hidx, ih k' hk']
        rfl

private theorem list_len1_local {α : Type*} {L : List α} (h : L.length = 1) : ∃ x, L = [x] := by
  rcases L with _ | ⟨x, _ | _⟩
  · simp at h
  · exact ⟨x, rfl⟩
  · simp at h

def rList (bEps : Bool) : List Atom :=
  if bEps then [(0, true), (0, true), (1, true), (0, false), (1, true)]
  else [(1, false), (0, true), (1, false), (0, false), (0, false)]

def pAtom (bDel : Bool) : Atom := (0, !bDel)

private theorem rList_props (bEps : Bool) :
    (rList bEps).length = 5 ∧
    IsCycRed (rList bEps) ∧
    FreeGroup.mk (rList bEps) = R ^ (if bEps then (1 : ℤ) else -1) := by
  cases bEps <;>
    exact ⟨rfl, ⟨FreeGroup.isReduced_iff_reduce_eq.mpr rfl, by decide⟩, by decide⟩

private theorem pAtom_mk (bDel : Bool) :
    FreeGroup.mk [pAtom bDel] = P ^ (-(if bDel then (1 : ℤ) else -1)) := by
  cases bDel <;> decide

theorem conj_rList_reduced (bEps : Bool) (g : F) :
    ∃ (D R_rot : List Atom),
      IsRot (rList bEps) R_rot ∧
      FreeGroup.IsReduced (D ++ R_rot ++ FreeGroup.invRev D) ∧
      g * FreeGroup.mk (rList bEps) * g⁻¹ =
        FreeGroup.mk (D ++ R_rot ++ FreeGroup.invRev D) := by
  suffices ∀ n (G : List Atom), G.length ≤ n → FreeGroup.IsReduced G →
      ∀ R₀ : List Atom, IsRot (rList bEps) R₀ →
      ∃ (D R_rot : List Atom),
        IsRot (rList bEps) R_rot ∧
        FreeGroup.IsReduced (D ++ R_rot ++ FreeGroup.invRev D) ∧
        FreeGroup.mk G * FreeGroup.mk R₀ * (FreeGroup.mk G)⁻¹ =
          FreeGroup.mk (D ++ R_rot ++ FreeGroup.invRev D) by
    obtain ⟨D, R_rot, hrot, hred, heq⟩ :=
      this g.toWord.length g.toWord (Nat.le_refl _) FreeGroup.isReduced_toWord
        (rList bEps) (IsRot.refl _)
    rw [FreeGroup.mk_toWord] at heq
    exact ⟨D, R_rot, hrot, hred, heq⟩
  intro n
  induction n with
  | zero =>
      intro G hlen _ R₀ hrot0
      have hG0 : G = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hG0
      have hR0_cyc : IsCycRed R₀ := hrot0.isCycRed (rList_props bEps).2.1
      refine ⟨[], R₀, hrot0, by simpa using hR0_cyc.1, ?_⟩
      have hm1 : FreeGroup.mk ([] : List Atom) = 1 := rfl
      simp [hm1]
  | succ m ih =>
      intro G hlen hG_red R₀ hrot0
      rcases List.eq_nil_or_concat G with rfl | ⟨G', z, hcat⟩
      · exact ih [] (Nat.zero_le _) hG_red R₀ hrot0
      · rw [List.concat_eq_append] at hcat
        subst hcat
        have hG'_len : G'.length ≤ m := by simp at hlen; omega
        have hG'_red : FreeGroup.IsReduced G' := hG_red.infix ⟨[], [z], by simp⟩
        have hR0_cyc : IsCycRed R₀ := hrot0.isCycRed (rList_props bEps).2.1
        have hR0_len : R₀.length = 5 := hrot0.symm.length_eq.trans (rList_props bEps).1
        rcases hR0_cons : R₀ with _ | ⟨x, xs⟩
        · rw [hR0_cons] at hR0_len; simp at hR0_len
        · by_cases hzx : z = invAtom x
          · subst hzx
            have hrot' : IsRot (rList bEps) (xs ++ [x]) :=
              hrot0.trans (by rw [hR0_cons]; exact ⟨[x], xs, rfl, rfl⟩)
            obtain ⟨D, R_rot, hr, hred, heq⟩ := ih G' hG'_len hG'_red (xs ++ [x]) hrot'
            refine ⟨D, R_rot, hr, hred, ?_⟩
            have hz_mk : FreeGroup.mk [invAtom x] = (FreeGroup.mk [x])⁻¹ := by
              rcases x with ⟨ix, bx⟩; cases bx <;> rfl
            have hc1 : FreeGroup.mk (x :: xs) = FreeGroup.mk [x] * FreeGroup.mk xs :=
              mk_append [x] xs
            rw [mk_append, hz_mk, hc1, ← heq, mk_append]
            group
          · obtain ⟨init, y, hcatR⟩ : ∃ i l, x :: xs = i ++ [l] := by
              rcases List.eq_nil_or_concat (x :: xs) with h0 | ⟨i, l, hc⟩
              · simp at h0
              · exact ⟨i, l, by rwa [List.concat_eq_append] at hc⟩
            by_cases hyz : y = z
            · subst hyz
              have hrot' : IsRot (rList bEps) (y :: init) :=
                hrot0.trans (by rw [hR0_cons, hcatR]; exact ⟨init, [y], rfl, rfl⟩)
              obtain ⟨D, R_rot, hr, hred, heq⟩ := ih G' hG'_len hG'_red (y :: init) hrot'
              refine ⟨D, R_rot, hr, hred, ?_⟩
              have hc1 : FreeGroup.mk (y :: init) = FreeGroup.mk [y] * FreeGroup.mk init :=
                mk_append [y] init
              rw [mk_append, hcatR, mk_append, ← heq, hc1]
              group
            · refine ⟨G' ++ [z], x :: xs, hR0_cons ▸ hrot0, ?_, ?_⟩
              · have h12 : FreeGroup.IsReduced ((G' ++ [z]) ++ (x :: xs)) := by
                  refine isReduced_append_of_ends hG_red (hR0_cons ▸ hR0_cyc.1) ?_
                  intro a c ha hc
                  rw [List.getLast?_concat] at ha
                  cases ha; cases hc
                  exact hzx
                have hinvG : FreeGroup.IsReduced (FreeGroup.invRev (G' ++ [z])) := by
                  rw [FreeGroup.isReduced_iff_reduce_eq] at hG_red ⊢
                  rw [FreeGroup.reduce_invRev, hG_red]
                refine isReduced_append_of_ends h12 hinvG ?_
                intro a c ha hc
                rw [List.getLast?_append_of_ne_nil _ (by simp), hcatR, List.getLast?_concat] at ha
                have hinv_head : (FreeGroup.invRev (G' ++ [z])).head? = some (invAtom z) := by
                  rw [FreeGroup.invRev_append]
                  have : FreeGroup.invRev [z] = [invAtom z] := by rcases z with ⟨iz, bz⟩; rfl
                  rw [this]; rfl
                rw [hinv_head] at hc
                cases ha; cases hc
                rw [invAtom_invol]
                exact hyz
              · simp only [mk_append, mk_invRev]

theorem peel_D_gen0 (bEps bDel : Bool) :
    ∀ (D R_rot : List Atom),
      IsRot (rList bEps) R_rot →
      FreeGroup.IsReduced (D ++ R_rot ++ FreeGroup.invRev D) →
      ∃ (D' : List Atom),
        FreeGroup.IsReduced (D' ++ R_rot ++ FreeGroup.invRev D') ∧
        (∀ a ds, D' = a :: ds → a.1 = 1) ∧
        IsConj (FreeGroup.mk ([pAtom bDel] ++ D ++ R_rot ++ FreeGroup.invRev D))
          (FreeGroup.mk ([pAtom bDel] ++ D' ++ R_rot ++ FreeGroup.invRev D')) := by
  intro D
  induction D with
  | nil =>
      intro R_rot _ hred
      exact ⟨[], hred, fun _ _ h => by simp at h, IsConj.refl _⟩
  | cons a0 ds ih =>
      intro R_rot hrot hred
      rcases a0 with ⟨⟨iv, hiv⟩, bd⟩
      interval_cases iv
      · -- `a0 = (0, bd)`: peel one generator-`0` step!
        change FreeGroup.IsReduced (((0 : Fin 2), bd) :: ds ++ R_rot ++ FreeGroup.invRev (((0 : Fin 2), bd) :: ds)) at hred
        change ∃ D', FreeGroup.IsReduced (D' ++ R_rot ++ FreeGroup.invRev D') ∧
          (∀ a ds, D' = a :: ds → a.1 = 1) ∧
          IsConj (FreeGroup.mk ([pAtom bDel] ++ (((0 : Fin 2), bd) :: ds) ++ R_rot ++ FreeGroup.invRev (((0 : Fin 2), bd) :: ds)))
            (FreeGroup.mk ([pAtom bDel] ++ D' ++ R_rot ++ FreeGroup.invRev D'))
        have hinv_cons : FreeGroup.invRev (((0 : Fin 2), bd) :: ds) =
            FreeGroup.invRev ds ++ [((0 : Fin 2), !bd)] := by
          rw [FreeGroup.invRev_cons]; rfl
        have hsub_red : FreeGroup.IsReduced (ds ++ R_rot ++ FreeGroup.invRev ds) := by
          rw [hinv_cons] at hred
          exact hred.infix ⟨[((0 : Fin 2), bd)], [((0 : Fin 2), !bd)], by simp [List.append_assoc]⟩
        obtain ⟨D', hred', hhead', hconj'⟩ := ih R_rot hrot hsub_red
        refine ⟨D', hred', hhead', IsConj.trans ?_ hconj'⟩
        have hcons_D : (((0 : Fin 2), bd) :: ds) = [((0 : Fin 2), bd)] ++ ds := rfl
        by_cases hbd : bd = bDel
        · subst hbd
          rw [isConj_iff]
          refine ⟨FreeGroup.mk [((0 : Fin 2), !bd)], ?_⟩
          have hp : pAtom bd = ((0 : Fin 2), !bd) := rfl
          have hinv_m : FreeGroup.mk [((0 : Fin 2), bd)] =
              (FreeGroup.mk [((0 : Fin 2), !bd)])⁻¹ := by cases bd <;> rfl
          rw [hinv_cons, hp, hcons_D]
          simp only [mk_append]
          rw [hinv_m]
          group
        · have hbd' : bd = !bDel := by
            cases bd <;> cases bDel <;> first | exact absurd rfl hbd | rfl
          subst hbd'
          rw [isConj_iff]
          refine ⟨(FreeGroup.mk [((0 : Fin 2), !bDel)])⁻¹, ?_⟩
          have hp : pAtom bDel = ((0 : Fin 2), !bDel) := rfl
          have hinv_m : FreeGroup.mk [((0 : Fin 2), !!bDel)] =
              (FreeGroup.mk [((0 : Fin 2), !bDel)])⁻¹ := by cases bDel <;> rfl
          rw [hinv_cons, hp, hcons_D]
          simp only [mk_append]
          rw [hinv_m]
          group
      · -- `a0 = (1, bd)`: stop peeling!
        exact ⟨((1 : Fin 2), bd) :: ds, hred, fun a _ h => by cases h; rfl, IsConj.refl _⟩

def rRot5 (bEps : Bool) (ri : Fin 5) : List Atom :=
  (rList bEps).drop ri.1 ++ (rList bEps).take ri.1

theorem isRot_rList_iff_rRot5 {bEps : Bool} {R_rot : List Atom} (h : IsRot (rList bEps) R_rot) :
    ∃ ri : Fin 5, R_rot = rRot5 bEps ri := by
  obtain ⟨p, s, hp, rfl⟩ := h
  have hlen5 : (p ++ s).length = 5 := by rw [← hp]; exact (rList_props bEps).1
  by_cases hs : s = []
  · subst hs
    refine ⟨⟨0, by omega⟩, ?_⟩
    rw [List.append_nil] at hp
    simp [rRot5, ← hp]
  · have hs_pos : 1 ≤ s.length := List.length_pos_iff.mpr hs
    have hp_lt : p.length < 5 := by simp at hlen5; omega
    refine ⟨⟨p.length, hp_lt⟩, ?_⟩
    unfold rRot5
    rw [hp]
    simp

def isCycRedBool (L : List Atom) : Bool :=
  decide (FreeGroup.reduce L = L) && noWrapCancel L

theorem isCycRed_of_isCycRedBool {L : List Atom} (h : isCycRedBool L = true) : IsCycRed L := by
  unfold isCycRedBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨FreeGroup.isReduced_iff_reduce_eq.mpr h.1, h.2⟩

def cycRed1 (L : List Atom) : List Atom :=
  let r := FreeGroup.reduce L
  if noWrapCancel r then r else (r.drop 1).take (r.length - 2)

private theorem base_d0_l4_table :
    ∀ (bEps bDel : Bool) (ri : Fin 5),
      isCycRedBool ([pAtom bDel] ++ rRot5 bEps ri) = false →
      let w4 := cycRed1 ([pAtom bDel] ++ rRot5 bEps ri)
      w4.length = 4 ∧
      isCycRedBool w4 = true ∧
      (∃ g : List Atom,
        FreeGroup.mk g * FreeGroup.mk ([pAtom bDel] ++ rRot5 bEps ri) * (FreeGroup.mk g)⁻¹ =
          FreeGroup.mk w4) ∧
      (∀ i j : Fin 4, isRotAtom [atomOfFin4 i, atomOfFin4 j, atomOfFin4 i, atomOfFin4 j] w4 = false) ∧
      (∀ i j : Fin 4,
        isRotAtom [atomOfFin4 i, atomOfFin4 j, atomOfFin4 i, invAtom (atomOfFin4 j)] w4 = true →
          atomOfFin4 i = (1, bDel)) ∧
      (∀ i j : Fin 4,
        isRotAtom [atomOfFin4 i, atomOfFin4 i, atomOfFin4 j, atomOfFin4 j] w4 = true →
          ((atomOfFin4 i = (0, !bDel) ∧ atomOfFin4 j = (1, !bDel)) ∨
           (atomOfFin4 i = (1, !bDel) ∧ atomOfFin4 j = (0, !bDel)))) := by
  intro bEps bDel ri hfalse
  revert hfalse
  cases bEps <;> cases bDel <;> fin_cases ri
  all_goals
    intro hfalse
    first
    | (exfalso; revert hfalse; decide)
    | (refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩;
       first
       | exact ⟨[], by decide⟩
       | exact ⟨[(0, true)], by decide⟩
       | exact ⟨[(0, false)], by decide⟩)

/-! ### `prodIdx` Indexed Product Machinery & Capped `R_rot` Table -/

def prodIdx (f : ℕ → F) : ℕ → ℕ → F
  | _, 0 => 1
  | s, k + 1 => f s * prodIdx f (s + 1) k

theorem prodIdx_add (f : ℕ → F) (s a b : ℕ) :
    prodIdx f s (a + b) = prodIdx f s a * prodIdx f (s + a) b := by
  induction a generalizing s with
  | zero => simp [prodIdx]
  | succ a ih =>
      simp only [Nat.succ_add, prodIdx, ih (s + 1), mul_assoc]
      rw [show (s + a).succ = s + (a + 1) by omega]

theorem prodIdx_shift {f g : ℕ → F} {s₁ s₂ len : ℕ} (h : ∀ k < len, f (s₁ + k) = g (s₂ + k)) :
    prodIdx f s₁ len = prodIdx g s₂ len := by
  induction len generalizing s₁ s₂ with
  | zero => rfl
  | succ len ih =>
      simp only [prodIdx]
      rw [show f s₁ = g s₂ from by simpa using h 0 (by omega)]
      congr 1
      apply ih
      intro k hk
      have := h (k + 1) (by omega)
      rwa [show s₁ + (k + 1) = s₁ + 1 + k by omega, show s₂ + (k + 1) = s₂ + 1 + k by omega] at this

theorem prodIdx_rev_inv {f g : ℕ → F} {s₁ s₂ len : ℕ}
    (h : ∀ k < len, f (s₂ + (len - 1 - k)) = (g (s₁ + k))⁻¹) :
    prodIdx f s₂ len = (prodIdx g s₁ len)⁻¹ := by
  induction len generalizing s₁ with
  | zero => simp [prodIdx]
  | succ len ih =>
      have hsplit : prodIdx f s₂ (len + 1) = prodIdx f s₂ len * prodIdx f (s₂ + len) 1 :=
        prodIdx_add f s₂ len 1
      rw [hsplit]
      simp only [prodIdx, mul_one, mul_inv_rev]
      have hlast : f (s₂ + len) = (g s₁)⁻¹ := by
        simpa using h 0 (by omega)
      rw [hlast]
      congr 1
      apply ih (s₁ := s₁ + 1)
      intro k hk
      have hk1 := h (k + 1) (by omega)
      rwa [show len + 1 - 1 - (k + 1) = len - 1 - k by omega,
           show s₁ + (k + 1) = s₁ + 1 + k by omega] at hk1

theorem π_prodIdx_eq_π_mk {f : ℕ → F} {s : ℕ} {L : List Atom}
    (h : ∀ (k : ℕ), k < L.length → π (f (s + k)) = π (FreeGroup.mk [atIdx L k])) :
    π (prodIdx f s L.length) = π (FreeGroup.mk L) := by
  induction L generalizing s with
  | nil =>
      have hm0 : FreeGroup.mk ([] : List Atom) = 1 := rfl
      simp [prodIdx, hm0]
  | cons x xs ih =>
      simp only [List.length_cons, prodIdx, map_mul]
      have h0 : π (f s) = π (FreeGroup.mk [x]) := by simpa [atIdx] using h 0 (by simp)
      have hxs : π (prodIdx f (s + 1) xs.length) = π (FreeGroup.mk xs) := by
        apply ih
        intro k hk
        rw [show s + 1 + k = s + (k + 1) by omega]
        simpa [atIdx] using h (k + 1) (by simp; omega)
      rw [h0, hxs, ← map_mul, ← mk_append]
      rfl

def rRotAtom (bEps : Bool) (ri : Fin 5) (m : ℕ) : Atom :=
  atIdx (rRot5 bEps ri) m

def evalR5Term (bEps : Bool) (ri k_ri : Fin 5) (c_word : F) (m : ℕ) : F :=
  let a := rRotAtom bEps ri m
  if m = k_ri.1 then (if a.2 then c_word else c_word⁻¹) else FreeGroup.mk [a]

def evalR5 (bEps : Bool) (ri k_ri : Fin 5) (c_word : F) : F :=
  prodIdx (evalR5Term bEps ri k_ri c_word) 0 5

theorem capped_R5_exists (bEps : Bool) (ri k_ri : Fin 5)
    (h0 : (rRotAtom bEps ri k_ri.1).1 = 0) :
    evalR5 bEps ri k_ri cIF = 1 ∨
    evalR5 bEps ri k_ri cIIF = 1 ∨
    evalR5 bEps ri k_ri cIIIF = 1 := by
  revert h0
  cases bEps <;> fin_cases ri <;> fin_cases k_ri <;> decide

/-! ### Core `L = 2d + 6` Matching-to-Capped-`F` Theorem -/

private theorem atIdx_append4 (A B C D : List Atom) (i : ℕ) :
    atIdx (A ++ B ++ C ++ D) i =
      if i < A.length then atIdx A i
      else if i < A.length + B.length then atIdx B (i - A.length)
      else if i < A.length + B.length + C.length then atIdx C (i - (A.length + B.length))
      else atIdx D (i - (A.length + B.length + C.length)) := by
  have habcd : A ++ B ++ C ++ D = A ++ (B ++ (C ++ D)) := by simp [List.append_assoc]
  rw [habcd, atIdx_append]
  split_ifs with h1 h2 h3
  · rfl
  · rw [atIdx_append, if_pos (by omega)]
  · rw [atIdx_append, if_neg (by omega), atIdx_append, if_pos (by omega)]
    congr 1; omega
  · rw [atIdx_append, if_neg (by omega), atIdx_append, if_neg (by omega)]
    congr 1; omega

private theorem atIdx_formI (A B h : List Atom) (idx : ℕ) :
    atIdx ((A ++ B) ++ h ++ (B ++ A) ++ FreeGroup.invRev h) idx =
      if idx < A.length then atIdx A idx
      else if idx < A.length + B.length then atIdx B (idx - A.length)
      else if idx < (A.length + B.length) + h.length then atIdx h (idx - (A.length + B.length))
      else if idx < (A.length + B.length) + h.length + B.length then atIdx B (idx - ((A.length + B.length) + h.length))
      else if idx < 2 * (A.length + B.length) + h.length then atIdx A (idx - ((A.length + B.length) + h.length + B.length))
      else atIdx (FreeGroup.invRev h) (idx - (2 * (A.length + B.length) + h.length)) := by
  rw [atIdx_append4]
  simp only [List.length_append]
  by_cases h1 : idx < A.length
  · rw [if_pos (by omega), if_pos h1, atIdx_append, if_pos h1]
  · by_cases h2 : idx < A.length + B.length
    · rw [if_pos h2, if_neg h1, if_pos h2, atIdx_append, if_neg h1]
    · by_cases h3 : idx < (A.length + B.length) + h.length
      · rw [if_neg h2, if_pos h3, if_neg h1, if_neg h2, if_pos h3]
      · by_cases h4 : idx < (A.length + B.length) + h.length + B.length
        · rw [if_neg h2, if_neg h3, if_pos (by omega), if_neg h1, if_neg h2, if_neg h3, if_pos h4,
              atIdx_append, if_pos (by omega)]
        · by_cases h5 : idx < 2 * (A.length + B.length) + h.length
          · rw [if_neg h2, if_neg h3, if_pos (by omega), if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5,
                atIdx_append, if_neg (by omega)]
            congr 1; omega
          · rw [if_neg h2, if_neg h3, if_neg (by omega), if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            congr 1; omega

private theorem atIdx_formII (X₀ Y₀ H : List Atom) (idx : ℕ) :
    atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) idx =
      if idx < X₀.length then atIdx X₀ idx
      else if idx < 2 * X₀.length then atIdx X₀ (idx - X₀.length)
      else if idx < 2 * X₀.length + H.length then atIdx (FreeGroup.invRev H) (idx - 2 * X₀.length)
      else if idx < 2 * X₀.length + H.length + Y₀.length then atIdx Y₀ (idx - (2 * X₀.length + H.length))
      else if idx < 2 * X₀.length + H.length + 2 * Y₀.length then atIdx Y₀ (idx - (2 * X₀.length + H.length + Y₀.length))
      else atIdx H (idx - (2 * X₀.length + H.length + 2 * Y₀.length)) := by
  have hgroup : X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H =
      (X₀ ++ X₀) ++ FreeGroup.invRev H ++ (Y₀ ++ Y₀) ++ H := by simp [List.append_assoc]
  have hinv_len : (FreeGroup.invRev H).length = H.length := by simp
  rw [hgroup, atIdx_append4]
  simp only [List.length_append, hinv_len]
  by_cases h1 : idx < X₀.length
  · rw [if_pos (by omega), if_pos h1, atIdx_append, if_pos h1]
  · by_cases h2 : idx < 2 * X₀.length
    · rw [if_pos (by omega), if_neg h1, if_pos h2, atIdx_append, if_neg h1]
    · by_cases h3 : idx < 2 * X₀.length + H.length
      · rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_neg h2, if_pos h3]
        congr 1; omega
      · by_cases h4 : idx < 2 * X₀.length + H.length + Y₀.length
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg h1, if_neg h2, if_neg h3, if_pos h4,
              atIdx_append, if_pos (by omega)]
          congr 1; omega
        · by_cases h5 : idx < 2 * X₀.length + H.length + 2 * Y₀.length
          · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5,
                atIdx_append, if_neg (by omega)]
            congr 1; omega
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            congr 1; omega

def mu0FormINat (ar br m k : ℕ) : ℕ :=
  let s := ar + br
  if k < ar then k + s + m + br
  else if k < ar + br then k + br + m
  else if k < s + m then 2 * s + 2 * m - 1 - (k - s)
  else if k < s + m + br then k - (br + m)
  else if k < 2 * s + m then k - (s + m + br)
  else s + (2 * s + 2 * m - 1 - k)

private theorem mu0FormINat_lt {ar br m k : ℕ} (hs : 1 ≤ ar + br) (hm : 1 ≤ m)
    (hk : k < 2 * (ar + br) + 2 * m) :
    mu0FormINat ar br m k < 2 * (ar + br) + 2 * m := by
  unfold mu0FormINat; dsimp only []; split_ifs <;> omega

private theorem mu0FormINat_inv {ar br m k : ℕ} (hs : 1 ≤ ar + br) (hm : 1 ≤ m)
    (hk : k < 2 * (ar + br) + 2 * m) :
    mu0FormINat ar br m (mu0FormINat ar br m k) = k := by
  by_cases h1 : k < ar
  · have hv : mu0FormINat ar br m k = k + (ar + br) + m + br := by unfold mu0FormINat; dsimp only []; rw [if_pos h1]
    rw [hv]; unfold mu0FormINat; dsimp only []
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
  · by_cases h2 : k < ar + br
    · have hv : mu0FormINat ar br m k = k + br + m := by unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_pos h2]
      rw [hv]; unfold mu0FormINat; dsimp only []
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
    · by_cases h3 : k < (ar + br) + m
      · have hv : mu0FormINat ar br m k = 2 * (ar + br) + 2 * m - 1 - (k - (ar + br)) := by
          unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hv]; unfold mu0FormINat; dsimp only []
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · by_cases h4 : k < (ar + br) + m + br
        · have hv : mu0FormINat ar br m k = k - (br + m) := by
            unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          rw [hv]; unfold mu0FormINat; dsimp only []
          rw [if_neg (by omega), if_pos (by omega)]; omega
        · by_cases h5 : k < 2 * (ar + br) + m
          · have hv : mu0FormINat ar br m k = k - ((ar + br) + m + br) := by
              unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            rw [hv]; unfold mu0FormINat; dsimp only []
            rw [if_pos (by omega)]; omega
          · have hv : mu0FormINat ar br m k = (ar + br) + (2 * (ar + br) + 2 * m - 1 - k) := by
              unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            rw [hv]; unfold mu0FormINat; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

private theorem mu0FormINat_ne {ar br m k : ℕ} (hs : 1 ≤ ar + br) (hm : 1 ≤ m)
    (hk : k < 2 * (ar + br) + 2 * m) :
    mu0FormINat ar br m k ≠ k := by
  unfold mu0FormINat; dsimp only []; split_ifs <;> omega

def mu0FormIINat (a c m k : ℕ) : ℕ :=
  let L := 2 * a + 2 * c + 2 * m
  if k < a then k + a
  else if k < 2 * a then k - a
  else if k < 2 * a + m then L - 1 - (k - 2 * a)
  else if k < 2 * a + m + c then k + c
  else if k < 2 * a + m + 2 * c then k - c
  else 2 * a + (L - 1 - k)

private theorem mu0FormIINat_lt {a c m k : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hk : k < 2 * a + 2 * c + 2 * m) :
    mu0FormIINat a c m k < 2 * a + 2 * c + 2 * m := by
  unfold mu0FormIINat; dsimp only []; split_ifs <;> omega

private theorem mu0FormIINat_inv {a c m k : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hk : k < 2 * a + 2 * c + 2 * m) :
    mu0FormIINat a c m (mu0FormIINat a c m k) = k := by
  by_cases h1 : k < a
  · have hv : mu0FormIINat a c m k = k + a := by unfold mu0FormIINat; dsimp only []; rw [if_pos h1]
    rw [hv]; unfold mu0FormIINat; dsimp only []
    rw [if_neg (by omega), if_pos (by omega)]; omega
  · by_cases h2 : k < 2 * a
    · have hv : mu0FormIINat a c m k = k - a := by unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_pos h2]
      rw [hv]; unfold mu0FormIINat; dsimp only []
      rw [if_pos (by omega)]; omega
    · by_cases h3 : k < 2 * a + m
      · have hv : mu0FormIINat a c m k = (2 * a + 2 * c + 2 * m) - 1 - (k - 2 * a) := by
          unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hv]; unfold mu0FormIINat; dsimp only []
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega
      · by_cases h4 : k < 2 * a + m + c
        · have hv : mu0FormIINat a c m k = k + c := by
            unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          rw [hv]; unfold mu0FormIINat; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
        · by_cases h5 : k < 2 * a + m + 2 * c
          · have hv : mu0FormIINat a c m k = k - c := by
              unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            rw [hv]; unfold mu0FormIINat; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega
          · have hv : mu0FormIINat a c m k = 2 * a + ((2 * a + 2 * c + 2 * m) - 1 - k) := by
              unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            rw [hv]; unfold mu0FormIINat; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; omega

private theorem mu0FormIINat_ne {a c m k : ℕ} (ha : 1 ≤ a) (_hc : 1 ≤ c)
    (hk : k < 2 * a + 2 * c + 2 * m) :
    mu0FormIINat a c m k ≠ k := by
  unfold mu0FormIINat; dsimp only []; split_ifs <;> omega

def sigma0FormINat (ar br m k : ℕ) : Bool :=
  let s := ar + br
  decide ((s ≤ k ∧ k < s + m) ∨ (2 * s + m ≤ k))

private theorem mu0FormINat_atom (A B h : List Atom) {k : ℕ}
    (hs : 1 ≤ A.length + B.length) (hm : 1 ≤ h.length)
    (hk : k < 2 * (A.length + B.length) + 2 * h.length) :
    atIdx ((A ++ B) ++ h ++ (B ++ A) ++ FreeGroup.invRev h) (mu0FormINat A.length B.length h.length k) =
      cond (sigma0FormINat A.length B.length h.length k)
        (invAtom (atIdx ((A ++ B) ++ h ++ (B ++ A) ++ FreeGroup.invRev h) k))
        (atIdx ((A ++ B) ++ h ++ (B ++ A) ++ FreeGroup.invRev h) k) := by
  set ar := A.length
  set br := B.length
  set s := ar + br
  set m := h.length
  by_cases h1 : k < ar
  · have hv : mu0FormINat ar br m k = k + s + m + br := by unfold mu0FormINat; dsimp only []; rw [if_pos h1]
    have hσ : sigma0FormINat ar br m k = false := by unfold sigma0FormINat; dsimp only []; exact decide_eq_false (by omega)
    rw [hv, hσ, cond_false, atIdx_formI, atIdx_formI]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos h1]
    congr 1; omega
  · by_cases h2 : k < ar + br
    · have hv : mu0FormINat ar br m k = k + br + m := by unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_pos h2]
      have hσ : sigma0FormINat ar br m k = false := by unfold sigma0FormINat; dsimp only []; exact decide_eq_false (by omega)
      rw [hv, hσ, cond_false, atIdx_formI, atIdx_formI]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg h1, if_pos h2]
      congr 1; omega
    · by_cases h3 : k < s + m
      · have hv : mu0FormINat ar br m k = 2 * s + 2 * m - 1 - (k - s) := by
          unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_pos h3]
        have hσ : sigma0FormINat ar br m k = true := by
          unfold sigma0FormINat; dsimp only []; exact decide_eq_true (Or.inl ⟨by omega, h3⟩)
        rw [hv, hσ, cond_true, atIdx_formI, atIdx_formI]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg h1, if_neg h2, if_pos h3]
        have hidx : 2 * s + 2 * m - 1 - (k - s) - (2 * s + m) = m - 1 - (k - s) := by omega
        rw [hidx, atIdx_invRev h (k - s) (by omega)]
      · by_cases h4 : k < s + m + br
        · have hv : mu0FormINat ar br m k = k - (br + m) := by
            unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hσ : sigma0FormINat ar br m k = false := by unfold sigma0FormINat; dsimp only []; exact decide_eq_false (by omega)
          rw [hv, hσ, cond_false, atIdx_formI, atIdx_formI]
          rw [if_neg (by omega), if_pos (by omega), if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          congr 1; omega
        · by_cases h5 : k < 2 * s + m
          · have hv : mu0FormINat ar br m k = k - (s + m + br) := by
              unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            have hσ : sigma0FormINat ar br m k = false := by unfold sigma0FormINat; dsimp only []; exact decide_eq_false (by omega)
            rw [hv, hσ, cond_false, atIdx_formI, atIdx_formI]
            rw [if_pos (by omega), if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
          · have hv : mu0FormINat ar br m k = s + (2 * s + 2 * m - 1 - k) := by
              unfold mu0FormINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            have hσ : sigma0FormINat ar br m k = true := by
              unfold sigma0FormINat; dsimp only []; exact decide_eq_true (Or.inr (by omega))
            rw [hv, hσ, cond_true, atIdx_formI, atIdx_formI]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
                if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            set j := 2 * s + 2 * m - 1 - k
            have hj : j < m := by dsimp [j]; omega
            have hidx1 : s + j - s = j := by omega
            have hidx2 : k - (2 * s + m) = m - 1 - j := by dsimp [j]; omega
            rw [hidx1, hidx2, atIdx_invRev h j hj, invAtom_invol]

def sigma0FormIINat (a c m k : ℕ) : Bool :=
  decide ((2 * a ≤ k ∧ k < 2 * a + m) ∨ (2 * a + m + 2 * c ≤ k))

private theorem mu0FormIINat_atom (X₀ Y₀ H : List Atom) {k : ℕ}
    (ha : 1 ≤ X₀.length) (hc : 1 ≤ Y₀.length)
    (hk : k < 2 * X₀.length + 2 * Y₀.length + 2 * H.length) :
    atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) (mu0FormIINat X₀.length Y₀.length H.length k) =
      cond (sigma0FormIINat X₀.length Y₀.length H.length k)
        (invAtom (atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) k))
        (atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) k) := by
  set a := X₀.length
  set c := Y₀.length
  set m := H.length
  by_cases h1 : k < a
  · have hv : mu0FormIINat a c m k = k + a := by unfold mu0FormIINat; dsimp only []; rw [if_pos h1]
    have hσ : sigma0FormIINat a c m k = false := by unfold sigma0FormIINat; exact decide_eq_false (by omega)
    rw [hv, hσ, cond_false, atIdx_formII, atIdx_formII]
    rw [if_neg (by omega), if_pos (by omega), if_pos h1]; congr 1; omega
  · by_cases h2 : k < 2 * a
    · have hv : mu0FormIINat a c m k = k - a := by unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_pos h2]
      have hσ : sigma0FormIINat a c m k = false := by unfold sigma0FormIINat; exact decide_eq_false (by omega)
      rw [hv, hσ, cond_false, atIdx_formII, atIdx_formII]
      rw [if_pos (by omega), if_neg h1, if_pos h2]
    · by_cases h3 : k < 2 * a + m
      · have hv : mu0FormIINat a c m k = (2 * a + 2 * c + 2 * m) - 1 - (k - 2 * a) := by
          unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_pos h3]
        have hσ : sigma0FormIINat a c m k = true := by
          unfold sigma0FormIINat; exact decide_eq_true (Or.inl ⟨by omega, h3⟩)
        rw [hv, hσ, cond_true, atIdx_formII, atIdx_formII]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg h1, if_neg h2, if_pos h3]
        set r := (2 * a + 2 * c + 2 * m) - 1 - (k - 2 * a) - (2 * a + m + 2 * c)
        have hr : r < m := by dsimp [r]; omega
        have hidx : k - 2 * a = m - 1 - r := by dsimp [r]; omega
        rw [hidx, atIdx_invRev H r hr, invAtom_invol]
      · by_cases h4 : k < 2 * a + m + c
        · have hv : mu0FormIINat a c m k = k + c := by
            unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          have hσ : sigma0FormIINat a c m k = false := by unfold sigma0FormIINat; exact decide_eq_false (by omega)
          rw [hv, hσ, cond_false, atIdx_formII, atIdx_formII]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
              if_neg h1, if_neg h2, if_neg h3, if_pos h4]
          congr 1; omega
        · by_cases h5 : k < 2 * a + m + 2 * c
          · have hv : mu0FormIINat a c m k = k - c := by
              unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            have hσ : sigma0FormIINat a c m k = false := by unfold sigma0FormIINat; exact decide_eq_false (by omega)
            rw [hv, hσ, cond_false, atIdx_formII, atIdx_formII]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
                if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5]
            congr 1; omega
          · have hv : mu0FormIINat a c m k = 2 * a + ((2 * a + 2 * c + 2 * m) - 1 - k) := by
              unfold mu0FormIINat; dsimp only []; rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            have hσ : sigma0FormIINat a c m k = true := by
              unfold sigma0FormIINat; exact decide_eq_true (Or.inr (by omega))
            rw [hv, hσ, cond_true, atIdx_formII, atIdx_formII]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
                if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5]
            set r := k - (2 * a + m + 2 * c)
            have hr : r < m := by dsimp [r]; omega
            have hidx : 2 * a + ((2 * a + 2 * c + 2 * m) - 1 - k) - 2 * a = m - 1 - r := by dsimp [r]; omega
            rw [hidx, atIdx_invRev H r hr]

private theorem isConj_zpow_local {G₀ : Type*} [Group G₀] {x y : G₀} (h : IsConj x y) (k : ℤ) :
    IsConj (x ^ k) (y ^ k) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨g, ?_⟩
  simp

private theorem isConj_map_local {G₁ G₂ : Type*} [Group G₁] [Group G₂] (φ : G₁ →* G₂) {x y : G₁}
    (h : IsConj x y) : IsConj (φ x) (φ y) := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨φ g, ?_⟩
  simp

/-- Given any LHS involution `(μ₀, σ₀)` on `Fin L` (`L = 2 * D.length + 6`) and `IsRot W W_LHS`
where `W = [pAtom bDel] ++ D ++ rRot5 bEps ri ++ invRev D`, constructs the capped position map
`φ_LHS : ℕ → F` (`c_word ∈ {cIF, cIIF, cIIIF}`) that kills `rRot5 bEps ri`, maps `W` up to
conjugacy to `c_word ^ (-δ)`, preserves `μ₀` signs on `W_LHS`, and agrees with `π ∘ mk` in `G`. -/
private theorem exists_capped_phi (bEps bDel : Bool) (ri : Fin 5) (D W_LHS : List Atom)
    (L : ℕ) (hL : L = 2 * D.length + 6)
    (hrot_WW : IsRot ([pAtom bDel] ++ D ++ rRot5 bEps ri ++ FreeGroup.invRev D) W_LHS)
    (μ₀ : Fin L → Fin L)
    (σ₀ : Fin L → Bool)
    (hμ₀_inv : ∀ k, μ₀ (μ₀ k) = k)
    (hμ₀_ne : ∀ k, μ₀ k ≠ k)
    (_hWLHS_len : W_LHS.length = L)
    (hμ₀_atom : ∀ (k : Fin L),
      atIdx W_LHS (μ₀ k).1 = cond (σ₀ k) (invAtom (atIdx W_LHS k.1)) (atIdx W_LHS k.1)) :
    ∃ (c_word : F) (φ_LHS : ℕ → F),
      (c_word = cIF ∨ c_word = cIIF ∨ c_word = cIIIF) ∧
      IsConj (prodIdx φ_LHS 0 L) (c_word ^ (-(if bDel then (1 : ℤ) else -1))) ∧
      (∀ (k : Fin L), φ_LHS (μ₀ k).1 = cond (σ₀ k) (φ_LHS k.1)⁻¹ (φ_LHS k.1)) ∧
      (∀ (k : ℕ), k < L → π (φ_LHS k) = π (FreeGroup.mk [atIdx W_LHS k])) := by
  let W := [pAtom bDel] ++ D ++ rRot5 bEps ri ++ FreeGroup.invRev D
  have hR5_len : (rRot5 bEps ri).length = 5 := by simp [rRot5, (rList_props bEps).1]
  have hW_len : W.length = L := by
    dsimp [W]; simp [hR5_len]; omega
  obtain ⟨p_rot, s_rot, hp_W, hs_WLHS⟩ := hrot_WW
  have hps_len : p_rot.length + s_rot.length = L := by
    have := congrArg List.length hp_W
    change W.length = (p_rot ++ s_rot).length at this
    rw [hW_len, List.length_append] at this
    exact this.symm
  let shiftIdx : Fin L → Fin L := fun k =>
    if hk : k.1 < s_rot.length then ⟨k.1 + p_rot.length, by omega⟩
    else ⟨k.1 - s_rot.length, by omega⟩
  let unshiftIdx : Fin L → Fin L := fun i =>
    if hi : i.1 < p_rot.length then ⟨i.1 + s_rot.length, by omega⟩
    else ⟨i.1 - p_rot.length, by omega⟩
  have val_shift : ∀ k : Fin L, (shiftIdx k).1 =
      if k.1 < s_rot.length then k.1 + p_rot.length else k.1 - s_rot.length := by
    intro k; dsimp [shiftIdx]; split_ifs <;> rfl
  have val_unshift : ∀ i : Fin L, (unshiftIdx i).1 =
      if i.1 < p_rot.length then i.1 + s_rot.length else i.1 - p_rot.length := by
    intro i; dsimp [unshiftIdx]; split_ifs <;> rfl
  have h_su : ∀ i, shiftIdx (unshiftIdx i) = i := by
    intro i; apply Fin.ext; rw [val_shift, val_unshift]; split_ifs <;> omega
  have h_us : ∀ k, unshiftIdx (shiftIdx k) = k := by
    intro k; apply Fin.ext; rw [val_unshift, val_shift]; split_ifs <;> omega
  have hW_shift : ∀ k : Fin L, atIdx W (shiftIdx k).1 = atIdx W_LHS k.1 := by
    intro k
    have hWW : W = p_rot ++ s_rot := hp_W
    rw [hWW, hs_WLHS, atIdx_append, atIdx_append, val_shift]
    split_ifs with c1 c2
    · omega
    · congr 1; omega
    · rfl
    · exfalso; omega
  let μ : Fin L → Fin L := fun i => shiftIdx (μ₀ (unshiftIdx i))
  let σ_μ : Fin L → Bool := fun i => σ₀ (unshiftIdx i)
  have hμ_inv : ∀ i, μ (μ i) = i := by
    intro i; dsimp [μ]; rw [h_us, hμ₀_inv, h_su]
  have hμ_ne : ∀ i, μ i ≠ i := by
    intro i heq
    have := congrArg unshiftIdx heq
    dsimp [μ] at this
    rw [h_us] at this
    exact hμ₀_ne (unshiftIdx i) this
  have hμ_atom : ∀ i : Fin L,
      atIdx W (μ i).1 = cond (σ_μ i) (invAtom (atIdx W i.1)) (atIdx W i.1) := by
    intro i
    dsimp [μ, σ_μ]
    rw [hW_shift, hμ₀_atom (unshiftIdx i)]
    have h1 := hW_shift (unshiftIdx i)
    rw [h_su] at h1
    rw [h1]
  let inB : Fin L → Bool := fun i => decide (i.1 = 0 ∨ (D.length + 1 ≤ i.1 ∧ i.1 ≤ D.length + 5))
  let τ : Fin L → Fin L := fun i =>
    if hi : inB i = true then i else ⟨L - i.1, by
      simp only [inB, decide_eq_true_eq] at hi
      omega⟩
  have val_τ : ∀ i : Fin L, (τ i).1 = if inB i = true then i.1 else L - i.1 := by
    intro i; dsimp [τ]; split_ifs <;> rfl
  have hτ_inv : ∀ i, τ (τ i) = i := by
    intro i
    by_cases hi : inB i = true
    · have hfix : τ i = i := by apply Fin.ext; rw [val_τ, if_pos hi]
      rw [hfix, hfix]
    · have hτv : (τ i).1 = L - i.1 := by rw [val_τ, if_neg hi]
      have hnB2 : ¬ inB (τ i) = true := by
        simp only [inB, decide_eq_true_eq, hτv] at hi ⊢
        omega
      apply Fin.ext
      rw [val_τ, if_neg hnB2, hτv]
      simp only [inB, decide_eq_true_eq] at hi
      omega
  have hτ_fix : ∀ i, inB i = true ↔ τ i = i := by
    intro i
    constructor
    · intro hi; apply Fin.ext; rw [val_τ, if_pos hi]
    · intro heq
      by_contra hni
      have hval := val_τ i
      rw [if_neg hni, heq] at hval
      simp only [inB, decide_eq_true_eq] at hni
      omega
  have hW_D_left : ∀ (j : ℕ), 1 ≤ j → j ≤ D.length → atIdx W j = atIdx D (j - 1) := by
    intro j hj1 hj2
    change atIdx ([pAtom bDel] ++ D ++ rRot5 bEps ri ++ FreeGroup.invRev D) j = atIdx D (j - 1)
    rw [atIdx_append4]
    split_ifs <;> simp_all <;> omega
  have hW_D_right : ∀ (j : ℕ), 1 ≤ j → j ≤ D.length →
      atIdx W (L - j) = invAtom (atIdx D (j - 1)) := by
    intro j hj1 hj2
    change atIdx ([pAtom bDel] ++ D ++ rRot5 bEps ri ++ FreeGroup.invRev D) (L - j) = invAtom (atIdx D (j - 1))
    rw [atIdx_append4]
    split_ifs with c1 c2 c3
    · simp at c1; omega
    · simp at c2; omega
    · simp [hR5_len] at c3; omega
    · have hidx : L - j - ([pAtom bDel].length + D.length + (rRot5 bEps ri).length) =
          D.length - 1 - (j - 1) := by simp [hR5_len]; omega
      rw [hidx]
      exact atIdx_invRev D (j - 1) (by omega)
  have hτ_atom_out : ∀ i : Fin L, inB i = false →
      atIdx W (τ i).1 = invAtom (atIdx W i.1) := by
    intro i hi
    have hni : ¬ inB i = true := by rw [hi]; decide
    rw [val_τ, if_neg hni]
    simp only [inB, decide_eq_false_iff_not] at hi
    by_cases hleft : i.1 ≤ D.length
    · have hj1 : 1 ≤ i.1 := by omega
      rw [hW_D_right i.1 hj1 hleft, hW_D_left i.1 hj1 hleft]
    · set j := L - i.1
      have hj1 : 1 ≤ j := by dsimp [j]; omega
      have hj2 : j ≤ D.length := by dsimp [j]; omega
      have hij : i.1 = L - j := by dsimp [j]; omega
      rw [hij, hW_D_left j hj1 hj2, hW_D_right j hj1 hj2, invAtom_invol]
  let z₀ : Fin L := ⟨0, by omega⟩
  have hz₀_B : inB z₀ = true := by simp [inB, z₀]
  obtain ⟨z_end, inS0, hz_end_B, hz_end_ne, hμ_S0, hτ_S0, hB_S0, h_gen⟩ :=
    exists_partner_in_B μ τ inB z₀ hμ_inv hμ_ne hτ_inv hτ_fix hz₀_B
  have hgen_0 : ∀ i : Fin L, inS0 i = true → (atIdx W i.1).1 = 0 := by
    have hgμ : ∀ i : Fin L, (atIdx W (μ i).1).1 = (atIdx W i.1).1 := by
      intro i; rw [hμ_atom i]; cases σ_μ i <;> rfl
    have hgτ : ∀ i : Fin L, (atIdx W (τ i).1).1 = (atIdx W i.1).1 := by
      intro i
      cases hb : inB i
      · rw [hτ_atom_out i hb]; rfl
      · rw [(hτ_fix i).mp hb]
    have hz0_g : (atIdx W z₀.1).1 = 0 := rfl
    intro i hi
    exact (h_gen (fun j => (atIdx W j.1).1) hgμ hgτ i hi).trans hz0_g
  have hz_end_range : D.length + 1 ≤ z_end.1 ∧ z_end.1 ≤ D.length + 5 := by
    have hB := hz_end_B
    simp only [inB, decide_eq_true_eq] at hB
    rcases hB with h0 | hr
    · exact absurd (Fin.ext h0) hz_end_ne
    · exact hr
  let k_ri : Fin 5 := ⟨z_end.1 - (D.length + 1), by omega⟩
  have hz_end_val : z_end.1 = D.length + 1 + k_ri.1 := by
    change z_end.1 = D.length + 1 + (z_end.1 - (D.length + 1)); omega
  have hW_R5 : ∀ m : ℕ, m < 5 → atIdx W (D.length + 1 + m) = rRotAtom bEps ri m := by
    intro m hm
    change atIdx ([pAtom bDel] ++ D ++ rRot5 bEps ri ++ FreeGroup.invRev D) (D.length + 1 + m) =
      atIdx (rRot5 bEps ri) m
    rw [atIdx_append4]
    split_ifs with c1 c2 c3
    · simp at c1
    · simp at c2; omega
    · congr 1; simp; omega
    · simp [hR5_len] at c3; omega
  have hk_ri_gen0 : (rRotAtom bEps ri k_ri.1).1 = 0 := by
    have hz_inS0 : inS0 z_end = true := (hB_S0 z_end hz_end_B).mpr (Or.inr rfl)
    have hg := hgen_0 z_end hz_inS0
    rw [hz_end_val, hW_R5 k_ri.1 k_ri.2] at hg
    exact hg
  obtain ⟨c_word, hc_mem, hc_eval1⟩ :
      ∃ c_word, (c_word = cIF ∨ c_word = cIIF ∨ c_word = cIIIF) ∧
        evalR5 bEps ri k_ri c_word = 1 := by
    rcases capped_R5_exists bEps ri k_ri hk_ri_gen0 with h1 | h2 | h3
    · exact ⟨cIF, Or.inl rfl, h1⟩
    · exact ⟨cIIF, Or.inr (Or.inl rfl), h2⟩
    · exact ⟨cIIIF, Or.inr (Or.inr rfl), h3⟩
  let φ_W : ℕ → F := fun idx =>
    if hlt : idx < L then
      let a := atIdx W idx
      if inS0 ⟨idx, hlt⟩ then (if a.2 then c_word else c_word⁻¹) else FreeGroup.mk [a]
    else 1
  let φ_LHS : ℕ → F := fun k =>
    if hk : k < L then φ_W (shiftIdx ⟨k, hk⟩).1 else 1
  refine ⟨c_word, φ_LHS, hc_mem, ?_, ?_, ?_⟩
  · -- 1. `IsConj (prodIdx φ_LHS 0 L) (c_word ^ (-δ))`
    have hconj_shift : IsConj (prodIdx φ_LHS 0 L) (prodIdx φ_W 0 L) := by
      have hL_split1 : L = s_rot.length + p_rot.length := by omega
      have hL_split2 : L = p_rot.length + s_rot.length := hps_len.symm
      have hLHS_1 : prodIdx φ_LHS 0 L =
          prodIdx φ_LHS 0 s_rot.length * prodIdx φ_LHS s_rot.length p_rot.length := by
        conv_lhs => rw [hL_split1]
        simpa using prodIdx_add φ_LHS 0 s_rot.length p_rot.length
      have hW_1 : prodIdx φ_W 0 L =
          prodIdx φ_W 0 p_rot.length * prodIdx φ_W p_rot.length s_rot.length := by
        conv_lhs => rw [hL_split2]
        simpa using prodIdx_add φ_W 0 p_rot.length s_rot.length
      have heq_s : prodIdx φ_LHS 0 s_rot.length = prodIdx φ_W p_rot.length s_rot.length := by
        apply prodIdx_shift
        intro k hk
        have hkL : k < L := by omega
        simp only [Nat.zero_add, φ_LHS, hkL, ↓reduceDIte]
        have hv : (shiftIdx ⟨k, hkL⟩).1 = k + p_rot.length := by
          rw [val_shift]; simp only [hk, ↓reduceIte]
        rw [hv]; congr 1; omega
      have heq_p : prodIdx φ_LHS s_rot.length p_rot.length = prodIdx φ_W 0 p_rot.length := by
        apply prodIdx_shift
        intro k hk
        have hkL : s_rot.length + k < L := by omega
        have hnk : ¬ s_rot.length + k < s_rot.length := by omega
        simp only [Nat.zero_add, φ_LHS, hkL, ↓reduceDIte]
        have hv : (shiftIdx ⟨s_rot.length + k, hkL⟩).1 = k := by
          rw [val_shift]; simp only [hnk, ↓reduceIte]; omega
        rw [hv]
      rw [hLHS_1, hW_1, heq_s, heq_p, isConj_iff]
      refine ⟨prodIdx φ_W 0 p_rot.length, ?_⟩
      group
    have hW_eval : prodIdx φ_W 0 L = c_word ^ (-(if bDel then (1 : ℤ) else -1)) := by
      have hsplit1 : L = 1 + (D.length + (5 + D.length)) := by omega
      conv_lhs => rw [hsplit1]
      rw [prodIdx_add, prodIdx_add, prodIdx_add]
      have h0_eq : prodIdx φ_W 0 1 = c_word ^ (-(if bDel then (1 : ℤ) else -1)) := by
        simp only [prodIdx, mul_one]
        have h0L : 0 < L := by omega
        have hz0_S0 : inS0 z₀ = true := (hB_S0 z₀ hz₀_B).mpr (Or.inl rfl)
        have hW0 : atIdx W 0 = pAtom bDel := rfl
        simp only [φ_W, h0L, ↓reduceDIte]
        change (if inS0 z₀ = true then (if (atIdx W 0).2 = true then c_word else c_word⁻¹) else FreeGroup.mk [atIdx W 0]) = _
        rw [hz0_S0, hW0]
        cases bDel <;> simp [pAtom]
      have hR5_eq : prodIdx φ_W (0 + 1 + D.length) 5 = 1 := by
        rw [← hc_eval1]
        unfold evalR5
        apply prodIdx_shift
        intro m hm
        have hmL : 0 + 1 + D.length + m < L := by omega
        let idx_m : Fin L := ⟨0 + 1 + D.length + m, hmL⟩
        have hm_inB : inB idx_m = true := by
          simp only [inB, decide_eq_true_eq, idx_m]; omega
        have hm_S0 : inS0 idx_m = decide (m = k_ri.1) := by
          apply Bool.eq_iff_iff.mpr
          rw [hB_S0 idx_m hm_inB, decide_eq_true_eq]
          constructor
          · rintro (h0 | hend)
            · have := congrArg Fin.val h0
              change 0 + 1 + D.length + m = 0 at this; omega
            · have := congrArg Fin.val hend
              change 0 + 1 + D.length + m = z_end.1 at this; omega
          · intro rfl
            exact Or.inr (Fin.ext (by change 0 + 1 + D.length + k_ri.1 = z_end.1; omega))
        have hWm : atIdx W (0 + 1 + D.length + m) = rRotAtom bEps ri m := by
          rw [show 0 + 1 + D.length + m = D.length + 1 + m by omega]
          exact hW_R5 m hm
        simp only [Nat.zero_add, φ_W, hmL, ↓reduceDIte, evalR5Term]
        change (if inS0 idx_m = true then _ else _) = _
        rw [hm_S0, hWm]
        by_cases hmk : m = k_ri.1 <;> simp [hmk]
      have hD_inv : prodIdx φ_W (0 + 1 + D.length + 5) D.length = (prodIdx φ_W (0 + 1) D.length)⁻¹ := by
        apply prodIdx_rev_inv
        intro k hk
        have hk_left : 0 + 1 + k < L := by omega
        have hk_right : 0 + 1 + D.length + 5 + (D.length - 1 - k) < L := by omega
        let iL : Fin L := ⟨0 + 1 + k, hk_left⟩
        let iR : Fin L := ⟨0 + 1 + D.length + 5 + (D.length - 1 - k), hk_right⟩
        have hiL_nB : inB iL = false := by
          simp only [inB, decide_eq_false_iff_not, iL]; omega
        have hni : ¬ inB iL = true := by rw [hiL_nB]; decide
        have hτ_iL : τ iL = iR := by
          apply Fin.ext
          rw [val_τ, if_neg hni]
          change L - (0 + 1 + k) = 0 + 1 + D.length + 5 + (D.length - 1 - k)
          omega
        have hS0_eq : inS0 iR = inS0 iL := by rw [← hτ_iL, hτ_S0]
        have hW_eq : atIdx W iR.1 = invAtom (atIdx W iL.1) := by
          have := hτ_atom_out iL hiL_nB
          rwa [hτ_iL] at this
        simp only [φ_W, hk_left, hk_right, ↓reduceDIte]
        change (if inS0 iR = true then (if (atIdx W iR.1).2 = true then c_word else c_word⁻¹) else FreeGroup.mk [atIdx W iR.1]) =
          (if inS0 iL = true then (if (atIdx W iL.1).2 = true then c_word else c_word⁻¹) else FreeGroup.mk [atIdx W iL.1])⁻¹
        rw [hS0_eq, hW_eq]
        cases inS0 iL
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rcases atIdx W iL.1 with ⟨ig, bg⟩
          cases bg <;> rfl
        · simp only [↓reduceIte]
          rcases atIdx W iL.1 with ⟨ig, bg⟩
          cases bg <;> simp [invAtom]
      rw [h0_eq, hR5_eq, hD_inv]
      group
    rwa [hW_eval] at hconj_shift
  · -- 2. `φ_LHS (μ₀ k).1 = cond (σ₀ k) (φ_LHS k.1)⁻¹ (φ_LHS k.1)`
    intro k
    have hkL : k.1 < L := k.2
    have hμkL : (μ₀ k).1 < L := (μ₀ k).2
    have hLHS_k : φ_LHS k.1 = φ_W (shiftIdx k).1 := by simp [φ_LHS, hkL]
    have hLHS_μk : φ_LHS (μ₀ k).1 = φ_W (shiftIdx (μ₀ k)).1 := by simp [φ_LHS, hμkL]
    rw [hLHS_k, hLHS_μk]
    set i := shiftIdx k
    have hshift_μ : shiftIdx (μ₀ k) = μ i := by dsimp [μ, i]; rw [h_us]
    rw [hshift_μ]
    have hiL : i.1 < L := i.2
    have hμiL : (μ i).1 < L := (μ i).2
    have hσ_eq : σ₀ k = σ_μ i := by dsimp [σ_μ, i]; rw [h_us]
    rw [hσ_eq]
    simp only [φ_W, hiL, hμiL, ↓reduceDIte]
    change (if inS0 (μ i) = true then _ else _) =
      cond (σ_μ i) (if inS0 i = true then _ else _)⁻¹ (if inS0 i = true then _ else _)
    rw [hμ_S0 i, hμ_atom i]
    cases inS0 i <;> cases σ_μ i
    · rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, cond_true]
      rcases atIdx W i.1 with ⟨ig, bg⟩
      cases bg <;> rfl
    · rfl
    · simp only [↓reduceIte, cond_true]
      rcases atIdx W i.1 with ⟨ig, bg⟩
      cases bg <;> simp [invAtom]
  · -- 3. `π (φ_LHS k) = π (FreeGroup.mk [atIdx W_LHS k])`
    intro k hkL
    have hLHS_k : φ_LHS k = φ_W (shiftIdx ⟨k, hkL⟩).1 := by simp [φ_LHS, hkL]
    rw [hLHS_k]
    set i := shiftIdx ⟨k, hkL⟩
    have hiL : i.1 < L := i.2
    have hWi : atIdx W i.1 = atIdx W_LHS k := hW_shift ⟨k, hkL⟩
    simp only [φ_W, hiL, ↓reduceDIte]
    change π (if inS0 i = true then _ else _) = _
    have hπ_c : π c_word = π P := by
      rcases hc_mem with rfl | rfl | rfl
      · exact π_cF.1
      · exact π_cF.2.1
      · exact π_cF.2.2
    cases hS : inS0 i
    · simp only [Bool.false_eq_true, ↓reduceIte, hWi]
    · simp only [↓reduceIte]
      have hg0 : (atIdx W i.1).1 = 0 := hgen_0 i hS
      rw [hWi] at hg0 ⊢
      rcases hwk : atIdx W_LHS k with ⟨ig, bg⟩
      rw [hwk] at hg0
      dsimp at hg0
      subst hg0
      cases bg
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hπ_c]; rfl
      · simp only [↓reduceIte, hπ_c]; rfl

private theorem apply_capped_conj_b {u v c_word : F} {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (hc : c_word = cIF ∨ c_word = cIIF ∨ c_word = cIIIF)
    (hconj : IsConj (u ^ 2 * v ^ 2) (c_word ^ (-δ))) :
    IsConj (π (u * v)) (π b ^ δ) := by
  rcases hc with rfl | rfl | rfl
  · exact capped_cI_conj_b hδ hconj
  · exact capped_cII_conj_b hδ hconj
  · exact capped_cIII_conj_b hδ hconj

/-! ## Section 5: Unconditional Proof of `Theorem Q` and `no_Tn_solution_unconditional` -/

/-- **Theorem Q (Signed, Unconditional):** Every solution `(A, B, C, S)` in `F(P, b)` of
`R ^ ε = (C * P ^ δ * C⁻¹) * (A * S * A⁻¹) * (B * S * B⁻¹)` (`ε, δ ∈ {1, -1}`) satisfies
`IsConj (π S) (π b ^ δ)` in `B₃ = F / ⟨⟨R⟩⟩` — proved purely combinatorially with zero smooth
surface or HNN hypotheses. -/
theorem theoremQ_signed {ε δ : ℤ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 1 ∨ δ = -1)
    {A B C S : F}
    (heq : R ^ ε = (C * P ^ δ * C⁻¹) * (A * S * A⁻¹) * (B * S * B⁻¹)) :
    IsConj (π S) (π b ^ δ) := by
  set M := (C * P ^ (-δ) * C⁻¹) * R ^ ε
  have hLHS_eq_M : (A * S * A⁻¹) * (B * S * B⁻¹) = M := by
    dsimp [M]
    calc (A * S * A⁻¹) * (B * S * B⁻¹)
        = (C * P ^ δ * C⁻¹)⁻¹ * ((C * P ^ δ * C⁻¹) * (A * S * A⁻¹) * (B * S * B⁻¹)) := by group
      _ = (C * P ^ δ * C⁻¹)⁻¹ * R ^ ε := by rw [← heq]
      _ = (C * (P ^ δ)⁻¹ * C⁻¹) * R ^ ε := by group
      _ = (C * P ^ (-δ) * C⁻¹) * R ^ ε := by rw [← zpow_neg]
  have hS_ne : S ≠ 1 := by
    intro h0
    subst h0
    have hexp := congrArg (Bluepug.expSum 1) heq
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;>
      simp [R, P, b, Bluepug.expSum_mul, Bluepug.expSum_inv, Bluepug.expSum_of] at hexp
  have hM_no_sq : ∀ u : F, M ≠ u ^ 2 := by
    intro u hu
    have hnd : -δ = 1 ∨ -δ = -1 := by rcases hδ with rfl | rfl <;> simp
    have hrotM : R ^ ε * (C * P ^ (-δ) * C⁻¹) = (R ^ ε * u * (R ^ ε)⁻¹) ^ 2 := by
      calc R ^ ε * (C * P ^ (-δ) * C⁻¹)
          = R ^ ε * M * (R ^ ε)⁻¹ := by dsimp [M]; group
        _ = R ^ ε * u ^ 2 * (R ^ ε)⁻¹ := by rw [hu]
        _ = (R ^ ε * u * (R ^ ε)⁻¹) ^ 2 := by simp [sq, mul_assoc]
    exact no_square ε (-δ) hnd C (R ^ ε * u * (R ^ ε)⁻¹) hrotM
  have hnot_sq : ∀ S₁ : List Atom, ¬ IsConj M (FreeGroup.mk (S₁ ++ S₁)) := by
    intro S₁ hconj_sq
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj_sq.symm
    have hg2 : M = (g * FreeGroup.mk S₁ * g⁻¹) ^ 2 := by
      rw [← hg]; simp only [mk_append, sq]; group
    exact hM_no_sq _ hg2
  obtain ⟨uS, S₀, hS0_ne, hS0_cyc, _, hS_tw⟩ := exists_cycRed_core S hS_ne
  have hS_mk : S = FreeGroup.mk uS * FreeGroup.mk S₀ * (FreeGroup.mk uS)⁻¹ := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := S), hS_tw]
    simp only [mk_append, mk_invRev]
  have hS_conj_S0 : IsConj S (FreeGroup.mk S₀) :=
    isConj_iff.mpr ⟨(FreeGroup.mk uS)⁻¹, by rw [hS_mk]; group⟩
  obtain ⟨W_LHS, hpf, hWLHS_conj⟩ :=
    pants_normal_form hS0_ne hS0_cyc (A * FreeGroup.mk uS) (B * FreeGroup.mk uS)
  have hLHS_sub :
      ((A * FreeGroup.mk uS) * FreeGroup.mk S₀ * (A * FreeGroup.mk uS)⁻¹) *
        ((B * FreeGroup.mk uS) * FreeGroup.mk S₀ * (B * FreeGroup.mk uS)⁻¹) = M := by
    rw [← hLHS_eq_M, hS_mk]; group
  rw [hLHS_sub] at hWLHS_conj
  let bEps : Bool := decide (ε = 1)
  let bDel : Bool := decide (δ = 1)
  have hbEps_val : (if bEps then (1 : ℤ) else -1) = ε := by
    rcases hε with rfl | rfl <;> simp [bEps]
  have hbDel_val : (if bDel then (1 : ℤ) else -1) = δ := by
    rcases hδ with rfl | rfl <;> simp [bDel]
  obtain ⟨D₀, R_rot, hrot_R, hD0_red, hC_R⟩ := conj_rList_reduced bEps C⁻¹
  obtain ⟨D, hD_red, hD_head, hpeel_conj⟩ := peel_D_gen0 bEps bDel D₀ R_rot hrot_R hD0_red
  obtain ⟨ri, rfl⟩ := isRot_rList_iff_rRot5 hrot_R
  have hM_conj_peel :
      IsConj M (FreeGroup.mk ([pAtom bDel] ++ D ++ rRot5 bEps ri ++ FreeGroup.invRev D)) := by
    refine IsConj.trans ?_ hpeel_conj
    have h1 : FreeGroup.mk [pAtom bDel] = P ^ (-δ) := by
      rw [pAtom_mk, hbDel_val]
    have h2 : FreeGroup.mk (rList bEps) = R ^ ε := by
      rw [(rList_props bEps).2.2, hbEps_val]
    rw [h2] at hC_R
    have hsplit_mk :
        FreeGroup.mk ([pAtom bDel] ++ D₀ ++ rRot5 bEps ri ++ FreeGroup.invRev D₀) =
          FreeGroup.mk [pAtom bDel] * FreeGroup.mk (D₀ ++ rRot5 bEps ri ++ FreeGroup.invRev D₀) := by
      simp only [List.append_assoc, ← mk_append]
    rw [hsplit_mk, h1, ← hC_R, isConj_iff]
    refine ⟨C⁻¹, ?_⟩
    dsimp [M]; group
  by_cases hbase : D = [] ∧ isCycRedBool ([pAtom bDel] ++ rRot5 bEps ri) = false
  · -- Base case (`D = []` with cancellation -> length-4 cyclically reduced word `w4`)
    obtain ⟨rfl, hfalse⟩ := hbase
    have htab := base_d0_l4_table bEps bDel ri hfalse
    set w4 := cycRed1 ([pAtom bDel] ++ rRot5 bEps ri)
    obtain ⟨hw4_len, hw4_bool, ⟨gw, hgw_eq⟩, _, hw4_I, hw4_II⟩ := htab
    have hw4_cyc : IsCycRed w4 := isCycRed_of_isCycRedBool hw4_bool
    have hM_w4 : IsConj M (FreeGroup.mk w4) := by
      refine hM_conj_peel.trans ?_
      have hnil_inv : FreeGroup.invRev ([] : List Atom) = [] := rfl
      rw [hnil_inv, List.append_nil, List.append_assoc]
      exact isConj_iff.mpr ⟨FreeGroup.mk gw, by simpa [List.append_assoc] using hgw_eq⟩
    have hWLHS_w4 : IsConj (FreeGroup.mk W_LHS) (FreeGroup.mk w4) :=
      hWLHS_conj.symm.trans hM_w4
    rcases hpf with ⟨S₁, _⟩ | ⟨S₁, h, S₂, hS1_ne, hh_ne, hrot1, hrot12, hW_cyc⟩ |
        ⟨X₀, Y₀, H, hX0_ne, hY0_ne, hS0_XY, hW_cyc⟩
    · exact absurd hWLHS_conj (hnot_sq S₁)
    · have hrotW := isRot_of_isConj_cycRed hW_cyc hw4_cyc (by simp [hS1_ne]) hWLHS_w4
      have hlen4 : (S₁ ++ h ++ S₂ ++ FreeGroup.invRev h).length = 4 :=
        hrotW.length_eq.trans hw4_len
      have hs1_pos : 1 ≤ S₁.length := List.length_pos_iff.mpr hS1_ne
      have hh_pos : 1 ≤ h.length := List.length_pos_iff.mpr hh_ne
      have hs2_eq : S₂.length = S₁.length := hrot12.symm.length_eq
      have hinv_h_len : (FreeGroup.invRev h).length = h.length := by simp
      have hlen_sum : S₁.length + h.length + S₁.length + h.length = 4 := by
        simpa only [List.length_append, hs2_eq, hinv_h_len] using hlen4
      obtain ⟨g0, rfl⟩ := list_len1_local (L := S₁) (by omega)
      obtain ⟨k0, rfl⟩ := list_len1_local (L := h) (by simp at hlen_sum; omega)
      have hs2_g0 : S₂ = [g0] := by
        obtain ⟨p, s, hp, rfl⟩ := hrot12
        rcases p with _ | ⟨x, _ | _⟩
        · simp at hp; subst hp; rfl
        · simp at hp; obtain ⟨rfl, rfl⟩ := hp; rfl
        · simp at hp
      subst hs2_g0
      have hinv_k0 : FreeGroup.invRev [k0] = [invAtom k0] := by rcases k0 with ⟨i, bv⟩; rfl
      rw [hinv_k0] at hrotW
      have hrb := isRotAtom_of_isRot hrotW
      rw [← atomOfFin4_fin4OfAtom g0, ← atomOfFin4_fin4OfAtom k0] at hrb
      have hg0_eq := hw4_I (fin4OfAtom g0) (fin4OfAtom k0) hrb
      rw [atomOfFin4_fin4OfAtom] at hg0_eq
      subst hg0_eq
      have hS_b : IsConj S (b ^ δ) := by
        refine hS_conj_S0.trans (hrot1.isConj_mk.trans ?_)
        have hmk_b : FreeGroup.mk [((1 : Fin 2), bDel)] = b ^ δ := by
          rw [← hbDel_val]; cases bDel <;> decide
        rw [hmk_b]
      simpa [map_zpow] using isConj_map_local π hS_b
    · have hrotW := isRot_of_isConj_cycRed hW_cyc hw4_cyc (by simp [hX0_ne]) hWLHS_w4
      have hlen4 : (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H).length = 4 :=
        hrotW.length_eq.trans hw4_len
      have hx_pos : 1 ≤ X₀.length := List.length_pos_iff.mpr hX0_ne
      have hy_pos : 1 ≤ Y₀.length := List.length_pos_iff.mpr hY0_ne
      have hinv_H_len : (FreeGroup.invRev H).length = H.length := by simp
      have hlen_sum : X₀.length + X₀.length + H.length + Y₀.length + Y₀.length + H.length = 4 := by
        simpa only [List.length_append, hinv_H_len] using hlen4
      have hH_nil : H = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hH_nil
      simp only [List.length_nil] at hlen_sum
      obtain ⟨x0, rfl⟩ := list_len1_local (L := X₀) (by omega)
      obtain ⟨y0, rfl⟩ := list_len1_local (L := Y₀) (by simp at hlen_sum; omega)
      have hrb : isRotAtom [x0, x0, y0, y0] w4 = true := isRotAtom_of_isRot (by simpa using hrotW)
      rw [← atomOfFin4_fin4OfAtom x0, ← atomOfFin4_fin4OfAtom y0] at hrb
      have hcases := hw4_II (fin4OfAtom x0) (fin4OfAtom y0) hrb
      rw [atomOfFin4_fin4OfAtom, atomOfFin4_fin4OfAtom] at hcases
      have hS_xy : IsConj S (FreeGroup.mk [x0, y0]) := hS_conj_S0.trans (by simpa using hS0_XY)
      have hS_Pb : IsConj S ((P * b) ^ (-δ)) := by
        rcases hδ with rfl | rfl
        · have hbT : bDel = true := rfl
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hbT] at hS_xy
            refine hS_xy.trans ?_
            have hmk : FreeGroup.mk [(1, false), (0, false)] = (P * b) ^ (-1 : ℤ) := by decide
            rw [← hmk]
            have hrot_bp : @IsRot Atom [(0, false), (1, false)] [(1, false), (0, false)] :=
              ⟨[(0, false)], [(1, false)], rfl, rfl⟩
            exact hrot_bp.isConj_mk
          · rw [hbT] at hS_xy
            have hmk : FreeGroup.mk [(1, false), (0, false)] = (P * b) ^ (-1 : ℤ) := by decide
            simpa [← hmk] using hS_xy
        · have hbF : bDel = false := rfl
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hbF] at hS_xy
            simpa using hS_xy
          · rw [hbF] at hS_xy
            refine hS_xy.trans ?_
            have hrot_pb : @IsRot Atom [(1, true), (0, true)] [(0, true), (1, true)] :=
              ⟨[(1, true)], [(0, true)], rfl, rfl⟩
            simpa using hrot_pb.isConj_mk
      have hpi : IsConj (π S) (π (P * b) ^ (-δ)) := by
        simpa [map_zpow] using isConj_map_local π hS_Pb
      refine hpi.trans ?_
      simpa [inv_zpow', neg_neg] using isConj_zpow_local x_conj_binv (-δ)
  · -- General case (`L = 2 * D.length + 6`): `W = [pAtom bDel] ++ D ++ rRot5 bEps ri ++ invRev D` IS `IsCycRed`!
    let W := [pAtom bDel] ++ D ++ rRot5 bEps ri ++ FreeGroup.invRev D
    have hR5_len : (rRot5 bEps ri).length = 5 := by simp [rRot5, (rList_props bEps).1]
    have hW_cyc : IsCycRed W := by
      rcases hD_cons : D with _ | ⟨d0, ds⟩
      · have htrue : isCycRedBool ([pAtom bDel] ++ rRot5 bEps ri) = true := by
          cases hb : isCycRedBool ([pAtom bDel] ++ rRot5 bEps ri)
          · exact absurd ⟨hD_cons, hb⟩ hbase
          · rfl
        have hnil_inv : FreeGroup.invRev ([] : List Atom) = [] := rfl
        simpa [W, hD_cons, hnil_inv] using isCycRed_of_isCycRedBool htrue
      · have hd0_1 : d0.1 = 1 := hD_head d0 ds hD_cons
        have hbody_red : FreeGroup.IsReduced ((d0 :: ds) ++ rRot5 bEps ri ++ FreeGroup.invRev (d0 :: ds)) :=
          hD_cons ▸ hD_red
        have hW_red : FreeGroup.IsReduced ([pAtom bDel] ++ ((d0 :: ds) ++ rRot5 bEps ri ++ FreeGroup.invRev (d0 :: ds))) := by
          refine isReduced_append_of_ends (FreeGroup.isReduced_iff_reduce_eq.mpr rfl) hbody_red ?_
          intro a c ha hc
          cases ha; cases hc
          intro heq
          have := congrArg Prod.fst heq
          simp [pAtom, invAtom, hd0_1] at this
        have hassoc : [pAtom bDel] ++ ((d0 :: ds) ++ rRot5 bEps ri ++ FreeGroup.invRev (d0 :: ds)) = W := by
          dsimp [W]; rw [hD_cons]; simp [List.append_assoc]
        rw [hassoc] at hW_red
        refine isCycRed_of_ends hW_red ?_
        intro a c ha hc
        have ha' : a = pAtom bDel := by dsimp [W] at ha; cases ha; rfl
        have hc' : c = invAtom d0 := by
          have hinv_ne : FreeGroup.invRev (d0 :: ds) ≠ [] := by
            intro h0; have := congrArg List.length h0; simp at this
          have hW_split : W = ([pAtom bDel] ++ (d0 :: ds) ++ rRot5 bEps ri) ++ FreeGroup.invRev (d0 :: ds) := by
            dsimp [W]; rw [hD_cons]; simp [List.append_assoc]
          rw [hW_split, List.getLast?_append_of_ne_nil _ hinv_ne] at hc
          have hinv_cons : FreeGroup.invRev (d0 :: ds) = FreeGroup.invRev ds ++ [invAtom d0] := by
            rw [FreeGroup.invRev_cons]; rcases d0 with ⟨i, bv⟩; rfl
          rw [hinv_cons, List.getLast?_concat] at hc
          cases hc; rfl
        subst ha'; subst hc'
        intro heq
        have := congrArg Prod.fst heq
        simp [pAtom, invAtom, hd0_1] at this
    have hW_ne : W ≠ [] := by dsimp [W]; simp
    have hW_WLHS : IsConj (FreeGroup.mk W) (FreeGroup.mk W_LHS) :=
      hM_conj_peel.symm.trans hWLHS_conj
    have hrot_WW : IsRot W W_LHS := isRot_of_isConj_cycRed hW_cyc (by
      rcases hpf with ⟨S₁, _⟩ | ⟨_, _, _, _, _, _, _, hc⟩ | ⟨_, _, _, _, _, _, hc⟩
      · exact absurd hWLHS_conj (hnot_sq S₁)
      · exact hc
      · exact hc) hW_ne hW_WLHS
    let L := 2 * D.length + 6
    have hW_len : W.length = L := by dsimp [W, L]; simp [hR5_len]; omega
    have hWLHS_len : W_LHS.length = L := hrot_WW.symm.length_eq.trans hW_len
    rcases hpf with ⟨S₁, _⟩ | ⟨S₁, h, S₂, hS1_ne, hh_ne, hrot1, hrot12, _⟩ |
        ⟨X₀, Y₀, H, hX0_ne, hY0_ne, hS0_XY, _⟩
    · exact absurd hWLHS_conj (hnot_sq S₁)
    · -- Form I: `S₁ = A_rot ++ B_rot`, `S₂ = B_rot ++ A_rot`, `W_LHS = S₁ ++ h ++ S₂ ++ invRev h`
      obtain ⟨A_rot, B_rot, rfl, rfl⟩ := hrot12
      let ar := A_rot.length
      let br := B_rot.length
      let s := ar + br
      let m := h.length
      have hs_pos : 1 ≤ s := by
        have := List.length_pos_iff.mpr hS1_ne
        change 1 ≤ (A_rot ++ B_rot).length at this
        rw [List.length_append] at this; exact this
      have hm_pos : 1 ≤ m := List.length_pos_iff.mpr hh_ne
      have hL_eq : 2 * s + 2 * m = L := by
        have hl := hWLHS_len
        have hinv_h_len : (FreeGroup.invRev h).length = h.length := by simp
        simp only [List.length_append, hinv_h_len] at hl
        dsimp [s, ar, br, m]; omega
      let μ₀ : Fin L → Fin L := fun k =>
        ⟨mu0FormINat ar br m k.1, by
          have hk2 : k.1 < L := k.2
          have := mu0FormINat_lt (ar := ar) (br := br) (m := m) (k := k.1) hs_pos hm_pos (by dsimp [s] at hL_eq; omega)
          dsimp [s] at hL_eq; omega⟩
      have val_μ₀ : ∀ k : Fin L, (μ₀ k).1 =
          if k.1 < ar then k.1 + s + m + br
          else if k.1 < ar + br then k.1 + br + m
          else if k.1 < s + m then 2 * s + 2 * m - 1 - (k.1 - s)
          else if k.1 < s + m + br then k.1 - (br + m)
          else if k.1 < 2 * s + m then k.1 - (s + m + br)
          else s + (2 * s + 2 * m - 1 - k.1) := by
        intro k; rfl
      let σ₀ : Fin L → Bool := fun k => sigma0FormINat ar br m k.1
      have hμ₀_inv : ∀ k, μ₀ (μ₀ k) = k := by
        intro k; apply Fin.ext
        have hk2 : k.1 < L := k.2
        exact mu0FormINat_inv (k := k.1) hs_pos hm_pos (by dsimp [s] at hL_eq; omega)
      have hμ₀_ne : ∀ k, μ₀ k ≠ k := by
        intro k heq
        have hk2 : k.1 < L := k.2
        exact mu0FormINat_ne (k := k.1) hs_pos hm_pos (by dsimp [s] at hL_eq; omega) (congrArg Fin.val heq)
      have hμ₀_atom : ∀ k : Fin L,
          atIdx ((A_rot ++ B_rot) ++ h ++ (B_rot ++ A_rot) ++ FreeGroup.invRev h) (μ₀ k).1 =
            cond (σ₀ k)
              (invAtom (atIdx ((A_rot ++ B_rot) ++ h ++ (B_rot ++ A_rot) ++ FreeGroup.invRev h) k.1))
              (atIdx ((A_rot ++ B_rot) ++ h ++ (B_rot ++ A_rot) ++ FreeGroup.invRev h) k.1) := by
        intro k
        have hk2 : k.1 < L := k.2
        exact mu0FormINat_atom A_rot B_rot h hs_pos hm_pos (by dsimp [s, ar, br, m] at hL_eq; omega)
      obtain ⟨c_word, φ_LHS, hc_mem, hprod_conj, hφ_μ, hφ_π⟩ :=
        exists_capped_phi bEps bDel ri D _ L rfl hrot_WW μ₀ σ₀ hμ₀_inv hμ₀_ne hWLHS_len hμ₀_atom
      have hLHS_decomp :
          prodIdx φ_LHS 0 L =
            ((prodIdx φ_LHS 0 ar * prodIdx φ_LHS ar br) * prodIdx φ_LHS s m * (prodIdx φ_LHS 0 ar)⁻¹) ^ 2 *
              (prodIdx φ_LHS 0 ar * (prodIdx φ_LHS s m)⁻¹) ^ 2 := by
        have hsplit : L = ar + (br + (m + (br + (ar + m)))) := by omega
        conv_lhs => rw [hsplit]
        rw [prodIdx_add, prodIdx_add, prodIdx_add, prodIdx_add, prodIdx_add]
        have hB_eq : prodIdx φ_LHS (0 + ar + br + m) br = prodIdx φ_LHS (0 + ar) br := by
          apply prodIdx_shift; intro k hk
          have hk' : k < br := hk
          have hk_fin : s + m + k < L := by dsimp [s] at *; omega
          have hμ_k : (μ₀ ⟨s + m + k, hk_fin⟩).1 = ar + k := by
            rw [val_μ₀]; dsimp only []
            rw [if_neg (by dsimp [s]; omega), if_neg (by dsimp [s]; omega),
                if_neg (by dsimp [s]; omega), if_pos (by dsimp [s]; omega)]
            dsimp [s]; omega
          have hσ_k : σ₀ ⟨s + m + k, hk_fin⟩ = false :=
            decide_eq_false (by change ¬ ((s ≤ s + m + k ∧ s + m + k < s + m) ∨ 2 * s + m ≤ s + m + k); dsimp [s] at *; omega)
          have hstep := hφ_μ ⟨s + m + k, hk_fin⟩
          rw [hμ_k, hσ_k, cond_false] at hstep
          rw [show 0 + ar + br + m + k = s + m + k by dsimp [s]; omega, Nat.zero_add]
          exact hstep.symm
        have hA_eq : prodIdx φ_LHS (0 + ar + br + m + br) ar = prodIdx φ_LHS 0 ar := by
          apply prodIdx_shift; intro k hk
          have hk' : k < ar := hk
          have hk_fin : s + m + br + k < L := by dsimp [s] at *; omega
          have hμ_k : (μ₀ ⟨s + m + br + k, hk_fin⟩).1 = k := by
            rw [val_μ₀]; dsimp only []
            rw [if_neg (by dsimp [s]; omega), if_neg (by dsimp [s]; omega),
                if_neg (by dsimp [s]; omega), if_neg (by dsimp [s]; omega),
                if_pos (by dsimp [s]; omega)]
            omega
          have hσ_k : σ₀ ⟨s + m + br + k, hk_fin⟩ = false :=
            decide_eq_false (by change ¬ ((s ≤ s + m + br + k ∧ s + m + br + k < s + m) ∨ 2 * s + m ≤ s + m + br + k); dsimp [s] at *; omega)
          have hstep := hφ_μ ⟨s + m + br + k, hk_fin⟩
          rw [hμ_k, hσ_k, cond_false] at hstep
          rw [show 0 + ar + br + m + br + k = s + m + br + k by dsimp [s]; omega, Nat.zero_add]
          exact hstep.symm
        have hh_inv : prodIdx φ_LHS (0 + ar + br + m + br + ar) m = (prodIdx φ_LHS (0 + ar + br) m)⁻¹ := by
          apply prodIdx_rev_inv; intro k hk
          have hk' : k < m := hk
          have hk_fin : s + k < L := by omega
          have hμ_k : (μ₀ ⟨s + k, hk_fin⟩).1 = 2 * s + m + (m - 1 - k) := by
            rw [val_μ₀]; dsimp only []
            rw [if_neg (by dsimp [s]; omega), if_neg (by dsimp [s]; omega), if_pos (by omega)]
            omega
          have hσ_k : σ₀ ⟨s + k, hk_fin⟩ = true :=
            decide_eq_true (Or.inl ⟨by change s ≤ s + k; omega, by change s + k < s + m; omega⟩)
          have hstep := hφ_μ ⟨s + k, hk_fin⟩
          rw [hμ_k, hσ_k, cond_true] at hstep
          have hidx1 : 0 + ar + br + m + br + ar + (m - 1 - k) = 2 * s + m + (m - 1 - k) := by dsimp [s]; omega
          have hidx2 : 0 + ar + br + k = s + k := by dsimp [s]; omega
          rwa [hidx1, hidx2]
        rw [hB_eq, hA_eq, hh_inv]
        simp only [Nat.zero_add, show ar + br = s from rfl]
        simp [sq, mul_assoc]
      set U := (prodIdx φ_LHS 0 ar * prodIdx φ_LHS ar br) * prodIdx φ_LHS s m * (prodIdx φ_LHS 0 ar)⁻¹
      set V := prodIdx φ_LHS 0 ar * (prodIdx φ_LHS s m)⁻¹
      rw [hLHS_decomp, hbDel_val] at hprod_conj
      have hUV_G : IsConj (π (U * V)) (π b ^ δ) := apply_capped_conj_b hδ hc_mem hprod_conj
      have hUV_eq : U * V = prodIdx φ_LHS 0 (A_rot ++ B_rot).length := by
        have h1 : U * V = prodIdx φ_LHS 0 ar * prodIdx φ_LHS ar br := by dsimp [U, V]; group
        have hadd := prodIdx_add φ_LHS 0 ar br
        simp only [Nat.zero_add] at hadd
        rw [h1, ← hadd, List.length_append]
      have hπ_UV : π (U * V) = π (FreeGroup.mk (A_rot ++ B_rot)) := by
        rw [hUV_eq]
        apply π_prodIdx_eq_π_mk
        intro k hk
        rw [Nat.zero_add, hφ_π k (by rw [List.length_append] at hk; dsimp [ar, br, s] at *; omega)]
        apply congrArg (fun x => π (FreeGroup.mk [x]))
        rw [atIdx_append4, if_pos hk]
      rw [hπ_UV] at hUV_G
      exact isConj_map_local π (hS_conj_S0.trans hrot1.isConj_mk) |>.trans hUV_G
    · -- Form II: `W_LHS = X₀ ++ X₀ ++ invRev H ++ Y₀ ++ Y₀ ++ H`
      let a := X₀.length
      let c := Y₀.length
      let m := H.length
      have ha_pos : 1 ≤ a := List.length_pos_iff.mpr hX0_ne
      have hc_pos : 1 ≤ c := List.length_pos_iff.mpr hY0_ne
      have hL_eq : 2 * a + 2 * c + 2 * m = L := by
        have hl := hWLHS_len
        have hinv_H_len : (FreeGroup.invRev H).length = H.length := by simp
        simp only [List.length_append, hinv_H_len] at hl
        dsimp [a, c, m]; omega
      let μ₀ : Fin L → Fin L := fun k =>
        ⟨mu0FormIINat a c m k.1, by
          have hk2 : k.1 < L := k.2
          have := mu0FormIINat_lt (a := a) (c := c) (m := m) (k := k.1) ha_pos hc_pos (by omega)
          omega⟩
      have val_μ₀ : ∀ k : Fin L, (μ₀ k).1 =
          if k.1 < a then k.1 + a
          else if k.1 < 2 * a then k.1 - a
          else if k.1 < 2 * a + m then L - 1 - (k.1 - 2 * a)
          else if k.1 < 2 * a + m + c then k.1 + c
          else if k.1 < 2 * a + m + 2 * c then k.1 - c
          else 2 * a + (L - 1 - k.1) := by
        intro k
        change mu0FormIINat a c m k.1 = _
        unfold mu0FormIINat; dsimp only []
        rw [hL_eq]
      let σ₀ : Fin L → Bool := fun k => sigma0FormIINat a c m k.1
      have hμ₀_inv : ∀ k, μ₀ (μ₀ k) = k := by
        intro k; apply Fin.ext
        have hk2 : k.1 < L := k.2
        exact mu0FormIINat_inv (k := k.1) ha_pos hc_pos (by omega)
      have hμ₀_ne : ∀ k, μ₀ k ≠ k := by
        intro k heq
        have hk2 : k.1 < L := k.2
        exact mu0FormIINat_ne (k := k.1) ha_pos hc_pos (by omega) (congrArg Fin.val heq)
      have hget_II : ∀ idx : ℕ,
          atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) idx =
            if idx < a then atIdx X₀ idx
            else if idx < 2 * a then atIdx X₀ (idx - a)
            else if idx < 2 * a + m then atIdx (FreeGroup.invRev H) (idx - 2 * a)
            else if idx < 2 * a + m + c then atIdx Y₀ (idx - (2 * a + m))
            else if idx < 2 * a + m + 2 * c then atIdx Y₀ (idx - (2 * a + m + c))
            else atIdx H (idx - (2 * a + m + 2 * c)) :=
        fun idx => atIdx_formII X₀ Y₀ H idx
      have hμ₀_atom : ∀ k : Fin L,
          atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) (μ₀ k).1 =
            cond (σ₀ k)
              (invAtom (atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) k.1))
              (atIdx (X₀ ++ X₀ ++ FreeGroup.invRev H ++ Y₀ ++ Y₀ ++ H) k.1) := by
        intro k
        have hk2 : k.1 < L := k.2
        exact mu0FormIINat_atom X₀ Y₀ H ha_pos hc_pos (by dsimp [a, c, m] at hL_eq; omega)
      obtain ⟨c_word, φ_LHS, hc_mem, hprod_conj, hφ_μ, hφ_π⟩ :=
        exists_capped_phi bEps bDel ri D _ L rfl hrot_WW μ₀ σ₀ hμ₀_inv hμ₀_ne hWLHS_len hμ₀_atom
      have hLHS_decomp :
          prodIdx φ_LHS 0 L =
            (prodIdx φ_LHS 0 a) ^ 2 *
              (prodIdx φ_LHS (2 * a) m * prodIdx φ_LHS (2 * a + m) c *
                (prodIdx φ_LHS (2 * a) m)⁻¹) ^ 2 := by
        have hsplit : L = a + (a + (m + (c + (c + m)))) := by omega
        conv_lhs => rw [hsplit]
        rw [prodIdx_add, prodIdx_add, prodIdx_add, prodIdx_add, prodIdx_add]
        have hX_eq : prodIdx φ_LHS (0 + a) a = prodIdx φ_LHS 0 a := by
          apply prodIdx_shift; intro k hk
          have hk' : k < a := hk
          have hk_fin : k < L := by omega
          have hμ_k : (μ₀ ⟨k, hk_fin⟩).1 = a + k := by
            rw [val_μ₀]; dsimp only []
            rw [if_pos hk']; omega
          have hσ_k : σ₀ ⟨k, hk_fin⟩ = false :=
            decide_eq_false (by change ¬ ((2 * a ≤ k ∧ k < 2 * a + m) ∨ 2 * a + m + 2 * c ≤ k); omega)
          have hstep := hφ_μ ⟨k, hk_fin⟩
          rw [hμ_k, hσ_k, cond_false] at hstep
          simpa using hstep
        have hY_eq : prodIdx φ_LHS (0 + a + a + m + c) c = prodIdx φ_LHS (0 + a + a + m) c := by
          apply prodIdx_shift; intro k hk
          have hk' : k < c := hk
          have hk_fin : 2 * a + m + k < L := by omega
          have hμ_k : (μ₀ ⟨2 * a + m + k, hk_fin⟩).1 = 2 * a + m + c + k := by
            rw [val_μ₀]; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            omega
          have hσ_k : σ₀ ⟨2 * a + m + k, hk_fin⟩ = false :=
            decide_eq_false (by change ¬ ((2 * a ≤ 2 * a + m + k ∧ 2 * a + m + k < 2 * a + m) ∨ 2 * a + m + 2 * c ≤ 2 * a + m + k); omega)
          have hstep := hφ_μ ⟨2 * a + m + k, hk_fin⟩
          rw [hμ_k, hσ_k, cond_false] at hstep
          have h1 : 0 + a + a + m + c + k = 2 * a + m + c + k := by omega
          have h2 : 0 + a + a + m + k = 2 * a + m + k := by omega
          rwa [h1, h2]
        have hH_inv : prodIdx φ_LHS (0 + a + a + m + c + c) m = (prodIdx φ_LHS (0 + a + a) m)⁻¹ := by
          apply prodIdx_rev_inv; intro k hk
          have hk' : k < m := hk
          have hk_fin : 2 * a + k < L := by omega
          have hμ_k : (μ₀ ⟨2 * a + k, hk_fin⟩).1 = 2 * a + m + 2 * c + (m - 1 - k) := by
            rw [val_μ₀]; dsimp only []
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            omega
          have hσ_k : σ₀ ⟨2 * a + k, hk_fin⟩ = true :=
            decide_eq_true (Or.inl ⟨by change 2 * a ≤ 2 * a + k; omega, by change 2 * a + k < 2 * a + m; omega⟩)
          have hstep := hφ_μ ⟨2 * a + k, hk_fin⟩
          rw [hμ_k, hσ_k, cond_true] at hstep
          have h1 : 0 + a + a + m + c + c + (m - 1 - k) = 2 * a + m + 2 * c + (m - 1 - k) := by omega
          have h2 : 0 + a + a + k = 2 * a + k := by omega
          rwa [h1, h2]
        rw [hX_eq, hY_eq, hH_inv]
        have ha2 : 0 + a + a = 2 * a := by omega
        rw [ha2]
        simp [sq, mul_assoc]
      set U := prodIdx φ_LHS 0 a
      set V := prodIdx φ_LHS (2 * a) m * prodIdx φ_LHS (2 * a + m) c * (prodIdx φ_LHS (2 * a) m)⁻¹
      rw [hLHS_decomp, hbDel_val] at hprod_conj
      have hUV_G : IsConj (π (U * V)) (π b ^ δ) := apply_capped_conj_b hδ hc_mem hprod_conj
      have hH_back : (prodIdx φ_LHS (2 * a) m)⁻¹ = prodIdx φ_LHS (2 * a + m + 2 * c) m := by
        symm
        apply prodIdx_rev_inv; intro k hk
        have hk' : k < m := hk
        have hk_fin : 2 * a + k < L := by omega
        have hμ_k : (μ₀ ⟨2 * a + k, hk_fin⟩).1 = 2 * a + m + 2 * c + (m - 1 - k) := by
          rw [val_μ₀]; dsimp only []
          rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          omega
        have hσ_k : σ₀ ⟨2 * a + k, hk_fin⟩ = true :=
          decide_eq_true (Or.inl ⟨by change 2 * a ≤ 2 * a + k; omega, by change 2 * a + k < 2 * a + m; omega⟩)
        have hstep := hφ_μ ⟨2 * a + k, hk_fin⟩
        rw [hμ_k, hσ_k, cond_true] at hstep
        exact hstep
      have hπ_X0 : π (prodIdx φ_LHS 0 a) = π (FreeGroup.mk X₀) := by
        apply π_prodIdx_eq_π_mk; intro k hk
        have hk' : k < a := hk
        rw [Nat.zero_add, hφ_π k (by omega)]
        apply congrArg (fun x => π (FreeGroup.mk [x]))
        rw [hget_II k, if_pos hk']
      have hπ_invH : π (prodIdx φ_LHS (2 * a) m) = π (FreeGroup.mk (FreeGroup.invRev H)) := by
        have hm_eq : m = (FreeGroup.invRev H).length := by simp [m]
        rw [hm_eq]
        apply π_prodIdx_eq_π_mk; intro k hk
        have hk_m : k < m := by simpa [m] using hk
        rw [hφ_π (2 * a + k) (by omega)]
        apply congrArg (fun x => π (FreeGroup.mk [x]))
        rw [hget_II (2 * a + k), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        congr 1; omega
      have hπ_Y0 : π (prodIdx φ_LHS (2 * a + m) c) = π (FreeGroup.mk Y₀) := by
        apply π_prodIdx_eq_π_mk; intro k hk
        have hk' : k < c := hk
        rw [hφ_π (2 * a + m + k) (by omega)]
        apply congrArg (fun x => π (FreeGroup.mk [x]))
        rw [hget_II (2 * a + m + k), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
        congr 1; omega
      have hπ_H : π ((prodIdx φ_LHS (2 * a) m)⁻¹) = π (FreeGroup.mk H) := by
        rw [hH_back]
        apply π_prodIdx_eq_π_mk; intro k hk
        have hk' : k < m := hk
        rw [hφ_π (2 * a + m + 2 * c + k) (by omega)]
        apply congrArg (fun x => π (FreeGroup.mk [x]))
        rw [hget_II (2 * a + m + 2 * c + k), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        congr 1; omega
      have hπ_UV : π (U * V) = π (FreeGroup.mk (X₀ ++ FreeGroup.invRev H ++ Y₀ ++ H)) := by
        dsimp [U, V]
        simp only [map_mul, hπ_X0, hπ_invH, hπ_Y0, hπ_H, mk_append, mul_assoc]
      rw [hπ_UV] at hUV_G
      exact isConj_map_local π (hS_conj_S0.trans hS0_XY) |>.trans hUV_G

/-- **Theorem Q (Unconditional):** Discharges the sole mathematical hypothesis `hQ` of
`RelativeQuadratic.no_Tn_solution`. -/
theorem theoremQ_unconditional : ∀ S : F, SolvesQ S → IsConj (π S) (π b) ∨ IsConj (π S) (π b)⁻¹ := by
  intro S ⟨ε, δ, A, B, C, hε, hδ, heq⟩
  have h := theoremQ_signed hε hδ heq
  rcases hδ with rfl | rfl
  · left; simpa using h
  · right; simpa using h

/-- **Unconditional Relative Quadratic Non-Existence for `T_n` (`∀ n ≥ 1`):**
No element `S ∈ F(P, b)` conjugate in `B₃` to `T_n^±1` (`n ≥ 1`) can satisfy
`R ^ ε = (C * P ^ δ * C⁻¹) * (A * S * A⁻¹) * (B * S * B⁻¹)`. -/
theorem no_Tn_solution_unconditional (n : ℕ) (hn : 1 ≤ n) (S : F) (hS : SolvesQ S)
    (hT : IsConj (π S) (π (T n)) ∨ IsConj (π S) (π (T n))⁻¹) : False :=
  no_Tn_solution theoremQ_unconditional n hn S hS hT


end TheoremQUnconditional
