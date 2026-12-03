import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Conj

/-! The finite-middle theorem for two multiplications with a fixed donor. -/
namespace TwoEvent

open FreeGroup

abbrev Letter := Fin 2 × Bool
abbrev Word := List Letter
abbrev F := FreeGroup (Fin 2)

def linv (a : Letter) : Letter := (a.1, !a.2)

@[simp] theorem linv_linv (a : Letter) : linv (linv a) = a := by simp [linv]

theorem linv_inj {a b : Letter} : linv a = linv b ↔ a = b := by
  constructor
  · intro h; simpa using congrArg linv h
  · rintro rfl; rfl

theorem eq_linv_comm {a b : Letter} : b = linv a ↔ a = linv b := by
  constructor
  · rintro rfl; simp
  · rintro rfl; simp

theorem invRev_singleton (a : Letter) : invRev [a] = [linv a] := rfl

@[simp] theorem invRev_nil' : invRev ([] : Word) = [] := rfl

theorem rel_iff (a b : Letter) : (a.1 = b.1 → a.2 = b.2) ↔ b ≠ linv a := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b
  simp only [linv, ne_eq, Prod.mk.injEq]
  cases a2 <;> cases b2 <;> simp [eq_comm]

theorem isReduced_append {l₁ l₂ : Word} :
    FreeGroup.IsReduced (l₁ ++ l₂) ↔
      FreeGroup.IsReduced l₁ ∧ FreeGroup.IsReduced l₂ ∧ ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, y ≠ linv x := by
  unfold FreeGroup.IsReduced; rw [List.isChain_append]; simp only [rel_iff]

theorem isCyclicallyReduced_iff' (w : Word) :
    IsCyclicallyReduced w ↔ FreeGroup.IsReduced w ∧ ∀ x ∈ w.getLast?, ∀ y ∈ w.head?, y ≠ linv x := by
  rw [isCyclicallyReduced_iff]; simp only [rel_iff]

theorem cr_iff_rr (w : Word) : IsCyclicallyReduced w ↔ FreeGroup.IsReduced (w ++ w) := by
  rw [isCyclicallyReduced_iff', isReduced_append]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h1, h2⟩
  · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩

theorem isReduced_invRev {l : Word} (h : FreeGroup.IsReduced l) : FreeGroup.IsReduced (invRev l) := by
  rw [isReduced_iff_reduce_eq] at h ⊢
  rw [reduce_invRev, h]

theorem cr_invRev {l : Word} (h : IsCyclicallyReduced l) : IsCyclicallyReduced (invRev l) := by
  rw [cr_iff_rr] at h ⊢
  rw [← invRev_append]; exact isReduced_invRev h

def IsRot (r w : Word) : Prop := ∃ p s, w = p ++ s ∧ r = s ++ p

theorem IsRot.refl (w : Word) : IsRot w w := ⟨[], w, by simp, by simp⟩

theorem IsRot.symm {r w : Word} : IsRot r w → IsRot w r := fun ⟨p, s, h1, h2⟩ => ⟨s, p, h2, h1⟩

theorem IsRot.trans {r w v : Word} : IsRot r w → IsRot w v → IsRot r v := by
  rintro ⟨p, s, hw0, hr⟩ ⟨p', s', hv, hw⟩
  subst hr hv
  rw [hw0] at hw
  rcases List.append_eq_append_iff.1 hw with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · subst h1 h2; exact ⟨p' ++ p, as, by simp, by simp⟩
  · subst h1 h2; exact ⟨bs, s ++ s', by simp, by simp⟩

theorem IsRot.length_eq {r w : Word} : IsRot r w → r.length = w.length := by
  rintro ⟨p, s, rfl, rfl⟩; simp [Nat.add_comm]

theorem IsRot.irev {r w : Word} : IsRot r w → IsRot (FreeGroup.invRev r) (FreeGroup.invRev w) := by
  rintro ⟨p, s, rfl, rfl⟩; exact ⟨invRev s, invRev p, by simp [invRev_append], by simp [invRev_append]⟩

theorem IsRot.cr {r w : Word} (hr : IsRot r w) (hw : IsCyclicallyReduced w) :
    IsCyclicallyReduced r := by
  obtain ⟨p, s, rfl, rfl⟩ := hr
  rcases List.eq_nil_or_concat (p ++ s) with h | _
  · simp only [List.append_eq_nil_iff] at h; obtain ⟨rfl, rfl⟩ := h; simp
  · rw [cr_iff_rr] at hw ⊢
    by_cases hne : p ++ s = []
    · simp only [List.append_eq_nil_iff] at hne; obtain ⟨rfl, rfl⟩ := hne; simp
    have h3 : FreeGroup.IsReduced ((p ++ s) ++ (p ++ s) ++ (p ++ s)) := FreeGroup.IsReduced.append_overlap hw hw hne
    exact h3.infix ⟨p, s, by simp⟩

def rot (w : Word) (i : ℕ) : Word := w.drop i ++ w.take i

theorem isRot_rot (w : Word) (i : ℕ) : IsRot (rot w i) w :=
  ⟨w.take i, w.drop i, (List.take_append_drop i w).symm, rfl⟩

theorem exists_rot {r w : Word} (h : IsRot r w) : ∃ i, r = rot w i := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  exact ⟨p.length, by simp [rot]⟩

theorem rot_of_le {w : Word} {i : ℕ} (h : w.length ≤ i) : rot w i = w := by
  simp [rot, List.drop_of_length_le h, List.take_of_length_le h]

theorem mk_append (a b : Word) : mk (a ++ b) = mk a * mk b := mul_mk.symm
theorem mk_invRev (a : Word) : mk (invRev a) = (mk a)⁻¹ := inv_mk.symm
theorem mk_cons (a : Letter) (l : Word) : mk (a :: l) = mk [a] * mk l := by
  rw [← mk_append]; rfl
theorem mk_linv (a : Letter) : mk [linv a] = (mk [a])⁻¹ := by
  rw [← invRev_singleton, mk_invRev]
@[simp] theorem mk_nil' : (mk [] : F) = 1 := rfl

theorem isConj_inv {G : Type*} [Group G] {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by rw [← hc]; group⟩

theorem isConj_swap {G : Type*} [Group G] (a b : G) : IsConj (a * b) (b * a) :=
  isConj_iff.2 ⟨a⁻¹, by group⟩

theorem IsRot.isConj {r w : Word} (h : IsRot r w) : IsConj (mk w : F) (mk r) := by
  obtain ⟨p, s, rfl, rfl⟩ := h
  rw [mk_append, mk_append]; exact isConj_swap _ _

theorem eq_of_mk_eq {u v : Word} (hu : FreeGroup.IsReduced u) (hv : FreeGroup.IsReduced v) (h : (mk u : F) = mk v) :
    u = v := by
  have := congrArg toWord h
  rwa [toWord_mk, toWord_mk, hu.reduce_eq, hv.reduce_eq] at this

def cyc : ℕ → Word → Word
  | 0, w => w
  | _+1, [] => []
  | _+1, [a] => [a]
  | n+1, a :: b :: t =>
    if ((b :: t).getLast (List.cons_ne_nil _ _)).1 = a.1 ∧
        (!((b :: t).getLast (List.cons_ne_nil _ _)).2) = a.2
    then cyc n (b :: t).dropLast else a :: b :: t

theorem cyc_nil (n : ℕ) : cyc n [] = [] := by cases n <;> rfl

theorem cyc_cons_append (n : ℕ) (a b : Letter) (l : Word) :
    cyc (n+1) (a :: (l ++ [b])) =
      if b.1 = a.1 ∧ (!b.2) = a.2 then cyc n l else a :: (l ++ [b]) := by
  cases l with
  | nil => simp [cyc]
  | cons c l =>
    simp only [List.cons_append, cyc]
    have h1 : (c :: (l ++ [b])).getLast (List.cons_ne_nil _ _) = b := by
      show ((c :: l) ++ [b]).getLast _ = b
      simp
    have h2 : (c :: (l ++ [b])).dropLast = c :: l := by
      rw [← List.cons_append, List.dropLast_concat]
    rw [h1, h2]

theorem cyc_eq : ∀ (L : Word) (n : ℕ), L.length ≤ n → cyc n L = reduceCyclically L := by
  intro L
  induction L using List.bidirectionalRec with
  | nil => intro n _; simp [cyc_nil]
  | singleton a =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp [cyc]
  | cons_append a l b ih =>
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [cyc_cons_append, reduceCyclically.cons_append]
    split
    · exact ih m (by simp at hn; omega)
    · simp

def core (U : F) : Word := cyc U.toWord.length U.toWord

theorem core_eq (U : F) : core U = reduceCyclically U.toWord := cyc_eq _ _ le_rfl

theorem core_cr (U : F) : IsCyclicallyReduced (core U) := by
  rw [core_eq]; exact reduceCyclically.isCyclicallyReduced isReduced_toWord

theorem core_conj (U : F) : IsConj (mk (core U)) U := by
  have h := reduceCyclically.conj_conjugator_reduceCyclically U.toWord
  refine isConj_iff.2 ⟨mk (reduceCyclically.conjugator U.toWord), ?_⟩
  conv_rhs => rw [← mk_toWord (x := U), ← h]
  rw [core_eq, mk_append, mk_append, mk_invRev]

theorem core_length_le (U : F) : (core U).length ≤ U.toWord.length := by
  have h := congrArg List.length (reduceCyclically.conj_conjugator_reduceCyclically U.toWord)
  simp only [List.length_append] at h
  rw [core_eq]; omega

theorem toWord_length_le (l : Word) : (mk l : F).toWord.length ≤ l.length := by
  rw [toWord_mk]; exact reduce.red.length_le

theorem core_mk_length_le (l : Word) : (core (mk l)).length ≤ l.length :=
  (core_length_le _).trans (toWord_length_le l)

theorem core_eq_nil {U : F} (h : core U = []) : U = 1 := by
  have := core_conj U
  rw [h, mk_nil', isConj_one_right] at this
  exact this

theorem isReduced_cons {a : Letter} {l : Word} :
    FreeGroup.IsReduced (a :: l) ↔ FreeGroup.IsReduced l ∧ ∀ y ∈ l.head?, y ≠ linv a := by
  have := @isReduced_append [a] l
  simpa [FreeGroup.IsReduced.singleton] using this

theorem isReduced_concat {b : Letter} {l : Word} :
    FreeGroup.IsReduced (l ++ [b]) ↔ FreeGroup.IsReduced l ∧ ∀ x ∈ l.getLast?, b ≠ linv x := by
  rw [isReduced_append]; simp [FreeGroup.IsReduced.singleton]

theorem invRev_cons' (a : Letter) (l : Word) : invRev (a :: l) = invRev l ++ [linv a] := by
  rw [invRev_cons]; rfl

theorem getLast?_snoc (l : Word) (b : Letter) : (l ++ [b]).getLast? = some b := by simp

theorem getLast?_cons_snoc (y : Letter) (l : Word) (b : Letter) :
    (y :: (l ++ [b])).getLast? = some b := by
  exact getLast?_snoc (y :: l) b

theorem sandwich_eq (y : Letter) (h r : Word) :
    y :: h ++ r ++ invRev (y :: h) = y :: (h ++ r ++ invRev h ++ [linv y]) := by
  rw [invRev_cons']; simp

def ltr (a : Letter) : F := mk [a]

theorem mk_cons_eq (a : Letter) (l : Word) : (mk (a :: l) : F) = ltr a * mk l := by
  rw [ltr, ← mk_append]; rfl

theorem ltr_linv (a : Letter) : ltr (linv a) = (ltr a)⁻¹ := mk_linv a

macro "wgroup" : tactic => `(tactic| ((try simp only [mk_cons_eq, mk_append, mk_invRev, mk_nil',
    ltr_linv, linv_linv, invRev_cons', invRev_nil', List.cons_append, List.nil_append,
    List.append_nil, List.append_assoc, mul_one, one_mul, inv_one]) <;> group))

theorem nf (g : Word) {c : Word} (hc : IsCyclicallyReduced c) :
    ∃ h r, IsRot r c ∧ FreeGroup.IsReduced (h ++ r ++ invRev h) ∧
      (mk g * mk c * (mk g)⁻¹ : F) = mk (h ++ r ++ invRev h) := by
  induction g with
  | nil => exact ⟨[], c, IsRot.refl c, by simpa using hc.isReduced, by simp⟩
  | cons x g ih =>
    obtain ⟨h, r, hr, hred, heq⟩ := ih
    have hrc : IsCyclicallyReduced r := hr.cr hc
    have key : (mk (x :: g) * mk c * (mk (x :: g))⁻¹ : F) =
        ltr x * mk (h ++ r ++ invRev h) * (ltr x)⁻¹ := by
      rw [← heq, mk_cons_eq x g]; group
    rw [key]
    cases h with
    | cons y h' =>
      by_cases hy : y = linv x
      · refine ⟨h', r, hr, ?_, ?_⟩
        · rw [sandwich_eq] at hred
          exact hred.infix ⟨[y], [linv y], by simp⟩
        · subst hy; wgroup
      · refine ⟨x :: y :: h', r, hr, ?_, by wgroup⟩
        rw [sandwich_eq, isReduced_cons, isReduced_concat]
        refine ⟨⟨hred, ?_⟩, ?_⟩
        · intro z hz
          rw [sandwich_eq] at hz
          have hz' : z = linv y := by
            rw [show y :: (h' ++ r ++ invRev h' ++ [linv y]) =
              (y :: (h' ++ r ++ invRev h')) ++ [linv y] from rfl, getLast?_snoc] at hz
            exact (Option.mem_some_iff.1 hz).symm
          rw [hz', linv_linv]; exact fun h => hy h.symm
        · intro w hw; simp at hw; subst hw; exact hy
    | nil =>
      simp only [List.nil_append, invRev_nil', List.append_nil] at hred ⊢
      rcases r with _ | ⟨z, r'⟩
      · exact ⟨[], [], hr, FreeGroup.IsReduced.nil, by wgroup⟩
      · by_cases hz : z = linv x
        · have hrot : IsRot (r' ++ [z]) (z :: r') := ⟨[z], r', rfl, rfl⟩
          refine ⟨[], r' ++ [z], hrot.trans hr, ?_, ?_⟩
          · simpa using (hrot.cr hrc).isReduced
          · subst hz; wgroup
        · rcases List.eq_nil_or_concat (z :: r') with h0 | ⟨r₀, b, hb⟩
          · simp at h0
          · rw [List.concat_eq_append] at hb
            by_cases hbx : b = x
            · subst hbx
              have hrot : IsRot (b :: r₀) (z :: r') := by
                rw [hb]; exact ⟨r₀, [b], rfl, rfl⟩
              refine ⟨[], b :: r₀, hrot.trans hr, ?_, ?_⟩
              · simpa using (hrot.cr hrc).isReduced
              · rw [hb]; wgroup
            · refine ⟨[x], z :: r', hr, ?_, by wgroup⟩
              rw [show [x] ++ z :: r' ++ invRev [x] = x :: (z :: r' ++ [linv x]) by
                simp [invRev_singleton]]
              rw [isReduced_cons, isReduced_concat]
              refine ⟨⟨hred, ?_⟩, by simpa using hz⟩
              intro w hw
              rw [hb] at hw; simp at hw; subst hw
              rw [Ne, linv_inj]; exact fun h => hbx h.symm

theorem rot_of_conj {c c' : Word} (hc : IsCyclicallyReduced c) (hc' : IsCyclicallyReduced c')
    (h : IsConj (mk c : F) (mk c')) : IsRot c' c := by
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  obtain ⟨hh, r, hr, hred, heq⟩ := nf g.toWord hc
  rw [mk_toWord, hg] at heq
  have hc'eq := eq_of_mk_eq hc'.isReduced hred heq
  cases hh with
  | nil => simpa [hc'eq] using hr
  | cons y h' =>
    exfalso
    rw [sandwich_eq] at hc'eq
    rw [isCyclicallyReduced_iff', hc'eq] at hc'
    have := hc'.2 (linv y) (getLast?_cons_snoc _ _ _) y (by simp)
    exact this (by simp)

def RowEq (U V : F) : Prop := IsConj U V ∨ IsConj U V⁻¹

namespace RowEq

theorem refl (U : F) : RowEq U U := Or.inl (IsConj.refl U)

theorem of_conj {U V : F} (h : IsConj U V) : RowEq U V := Or.inl h

theorem inv_right {U V : F} (h : RowEq U V) : RowEq U V⁻¹ := by
  rcases h with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl h

theorem inv_left {U V : F} (h : RowEq U V) : RowEq U⁻¹ V := by
  rcases h with h | h
  · exact Or.inr (isConj_inv h)
  · exact Or.inl (by simpa using isConj_inv h)

theorem symm {U V : F} (h : RowEq U V) : RowEq V U := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by simpa using isConj_inv h.symm)

theorem trans {U V W : F} (h₁ : RowEq U V) (h₂ : RowEq V W) : RowEq U W := by
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact Or.inl (h₁.trans h₂)
  · exact Or.inr (h₁.trans h₂)
  · exact Or.inr (h₁.trans (isConj_inv h₂))
  · exact Or.inl (h₁.trans (by simpa using isConj_inv h₂))

theorem conj_right {U V W : F} (h : RowEq U V) (h' : IsConj V W) : RowEq U W :=
  h.trans (of_conj h')

theorem eq_one {U : F} (h : RowEq U 1) : U = 1 := by
  rcases h with h | h
  · exact isConj_one_left.1 h
  · rw [inv_one] at h; exact isConj_one_left.1 h

end RowEq

theorem conj_core_iff (U V : F) :
    RowEq U V ↔ IsRot (core U) (core V) ∨ IsRot (core U) (invRev (core V)) := by
  have hU := core_conj U
  have hV := core_conj V
  constructor
  · rintro (h | h)
    · exact Or.inl (rot_of_conj (core_cr V) (core_cr U) (hV.trans (hU.trans h).symm))
    · refine Or.inr (rot_of_conj (cr_invRev (core_cr V)) (core_cr U) ?_)
      rw [mk_invRev]; exact (isConj_inv hV).trans (hU.trans h).symm
  · rintro (h | h)
    · exact RowEq.of_conj (hU.symm.trans (h.isConj.symm.trans hV))
    · have h1 := h.isConj
      rw [mk_invRev] at h1
      exact Or.inr (hU.symm.trans (h1.symm.trans (isConj_inv hV)))

theorem rowEq_rep {U : F} {c : Word} (hc : IsCyclicallyReduced c) (h : RowEq U (mk c)) :
    IsRot c (core U) ∨ IsRot (invRev c) (core U) := by
  have hU := core_conj U
  rcases h with h | h
  · exact Or.inl (rot_of_conj (core_cr U) hc (hU.trans h))
  · rw [← mk_invRev] at h
    exact Or.inr (rot_of_conj (core_cr U) (cr_invRev hc) (hU.trans h))

def dsgn (d : Word) : Bool → Word
  | true => d
  | false => invRev d

theorem dsgn_invRev (d : Word) (ε : Bool) : invRev (dsgn d ε) = dsgn d (!ε) := by
  cases ε <;> simp [dsgn, invRev_invRev]

theorem dsgn_cr {d : Word} (h : IsCyclicallyReduced d) (ε : Bool) :
    IsCyclicallyReduced (dsgn d ε) := by
  cases ε
  · exact cr_invRev h
  · exact h

theorem rowEq_dsgn (D : F) (ε : Bool) : RowEq D (mk (dsgn (core D) ε)) := by
  cases ε
  · simp only [dsgn, mk_invRev]; exact (RowEq.of_conj (core_conj D).symm).inv_right
  · exact RowEq.of_conj (core_conj D).symm

theorem rowEq_mk_rot {X : F} {r w : Word} (h : RowEq X (mk w)) (hr : IsRot r w) :
    RowEq X (mk r) := h.conj_right hr.isConj

abbrev Ev (D U V : F) : Prop :=
  ∃ U' D', RowEq U U' ∧ RowEq D D' ∧ (RowEq V (U' * D') ∨ RowEq V (D' * U'))

def E1 (D U V : F) : Prop := RowEq U V ∨ Ev D U V

def E2 (D A T : F) : Prop := ∃ M, E1 D A M ∧ E1 D M T

def InF (D U M : F) : Prop :=
  ∃ (i j : ℕ) (ε : Bool), RowEq M (mk (rot (core U) i ++ rot (dsgn (core D) ε) j))

def Delete (D V U : F) : Prop :=
  ∃ (i j : ℕ) (ε : Bool) (u : Word),
    rot (core V) i = rot (dsgn (core D) ε) j ++ u ∧ RowEq U (mk u)

theorem inF_iff {D U M : F} : InF D U M ↔
    ∃ (a e : Word) (ε : Bool), IsRot a (core U) ∧ IsRot e (dsgn (core D) ε) ∧ RowEq M (mk (a ++ e)) := by
  constructor
  · rintro ⟨i, j, ε, h⟩; exact ⟨_, _, ε, isRot_rot _ _, isRot_rot _ _, h⟩
  · rintro ⟨a, e, ε, ha, he, h⟩
    obtain ⟨i, rfl⟩ := exists_rot ha
    obtain ⟨j, rfl⟩ := exists_rot he
    exact ⟨i, j, ε, h⟩

theorem inF_of_rep {D U V : F} {c e : Word} {ε : Bool} (hc : IsCyclicallyReduced c)
    (hcU : RowEq U (mk c)) (he : IsRot e (dsgn (core D) ε)) (hV : RowEq V (mk (c ++ e))) :
    InF D U V := by
  rw [inF_iff]
  rcases rowEq_rep hc hcU with h | h
  · exact ⟨c, e, ε, h, he, hV⟩
  · refine ⟨invRev c, invRev e, !ε, h, by rw [← dsgn_invRev]; exact he.irev, ?_⟩
    refine hV.trans (Or.inr ?_)
    rw [mk_append, mk_append, mk_invRev, mk_invRev, ← mul_inv_rev, inv_inv]
    exact isConj_swap _ _

namespace E1

theorem of_rowEq {D U V : F} (h : RowEq U V) : E1 D U V := Or.inl h

theorem right_form {U' D' V : F} (h : RowEq V (U' * D') ∨ RowEq V (D' * U')) :
    RowEq V (U' * D') := h.elim id (fun h => h.conj_right (isConj_swap _ _))

theorem _root_.TwoEvent.Ev.symm {D U V : F} (h : Ev D U V) : Ev D V U := by
  obtain ⟨U', D', hU, hD, hV⟩ := h
  rcases right_form hV with h | h
  · obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine ⟨c * V * c⁻¹, D'⁻¹, RowEq.of_conj (isConj_iff.2 ⟨c, rfl⟩), hD.inv_right, Or.inl ?_⟩
    have : c * V * c⁻¹ * D'⁻¹ = U' := by rw [hc]; group
    rw [this]; exact hU
  · obtain ⟨c, hc⟩ := isConj_iff.1 h
    refine ⟨c * V * c⁻¹, D', RowEq.of_conj (isConj_iff.2 ⟨c, rfl⟩), hD, Or.inr ?_⟩
    have : D' * (c * V * c⁻¹) = U'⁻¹ := by rw [hc]; group
    rw [this]; exact hU.inv_right

theorem symm {D U V : F} (h : E1 D U V) : E1 D V U := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem congr_left {D U U₂ V : F} (h : E1 D U V) (hU : RowEq U U₂) : E1 D U₂ V := by
  rcases h with h | ⟨U', D', h1, h2, h3⟩
  · exact Or.inl (hU.symm.trans h)
  · exact Or.inr ⟨U', D', hU.symm.trans h1, h2, h3⟩

theorem congr_right {D U V V₂ : F} (h : E1 D U V) (hV : RowEq V V₂) : E1 D U V₂ := by
  rcases h with h | ⟨U', D', h1, h2, h3⟩
  · exact Or.inl (h.trans hV)
  · exact Or.inr ⟨U', D', h1, h2, h3.elim (fun h => Or.inl (hV.symm.trans h))
      (fun h => Or.inr (hV.symm.trans h))⟩

theorem _root_.TwoEvent.Ev.of_inF {D U V : F} (h : InF D U V) : Ev D U V := by
  obtain ⟨i, j, ε, h⟩ := h
  refine ⟨mk (rot (core U) i), mk (rot (dsgn (core D) ε) j), ?_, ?_, Or.inl ?_⟩
  · exact RowEq.of_conj ((core_conj U).symm.trans (isRot_rot _ _).isConj)
  · exact rowEq_mk_rot (rowEq_dsgn D ε) (isRot_rot _ _)
  · rwa [← mk_append]

theorem of_inF {D U V : F} (h : InF D U V) : E1 D U V := Or.inr (Ev.of_inF h)

end E1

theorem donor_form {D D' : F} (hD : RowEq D D') :
    ∃ (m : F) (ε : Bool), D' = m * mk (dsgn (core D) ε) * m⁻¹ := by
  rcases (RowEq.of_conj (core_conj D)).trans hD with h | h
  · obtain ⟨m, hm⟩ := isConj_iff.1 h; exact ⟨m, true, hm.symm⟩
  · obtain ⟨m, hm⟩ := isConj_iff.1 h
    refine ⟨m, false, ?_⟩
    simp only [dsgn, mk_invRev]
    rw [← inv_inv D', ← hm]; group

theorem event_form {D U V : F} (h : Ev D U V) :
    ∃ (g : F) (ε : Bool), RowEq V (mk (core U) * (g * mk (dsgn (core D) ε) * g⁻¹)) := by
  obtain ⟨U', D', hU, hD, hV⟩ := h
  have hV' := E1.right_form hV
  obtain ⟨m, ε, rfl⟩ := donor_form hD
  rcases (RowEq.of_conj (core_conj U)).trans hU with h | h
  · obtain ⟨k, rfl⟩ := isConj_iff.1 h
    exact ⟨k⁻¹ * m, ε, hV'.conj_right (isConj_iff.2 ⟨k⁻¹, by group⟩)⟩
  · obtain ⟨k, hk⟩ := isConj_iff.1 h
    have hU' : U' = (k * mk (core U) * k⁻¹)⁻¹ := by rw [hk, inv_inv]
    refine ⟨k⁻¹ * m, !ε, hV'.trans (Or.inr (isConj_iff.2 ⟨(k⁻¹ * m) * mk (dsgn (core D) ε) *
      (k⁻¹ * m)⁻¹ * k⁻¹, ?_⟩))⟩
    rw [hU', ← dsgn_invRev, mk_invRev]; group

theorem oe_core {d : Word} : ∀ (h a : Word), IsCyclicallyReduced a →
    FreeGroup.IsReduced (h ++ d ++ invRev h) →
    (∃ a', IsRot a' a ∧ IsConj (mk (a ++ (h ++ d ++ invRev h)) : F) (mk (a' ++ d))) ∨
    (∃ w, IsCyclicallyReduced w ∧ IsConj (mk (a ++ (h ++ d ++ invRev h)) : F) (mk w) ∧
      IsConj (mk (w ++ invRev d) : F) (mk a)) := by
  intro h
  induction h with
  | nil =>
    intro a _ _
    exact Or.inl ⟨a, IsRot.refl a, by
      simp only [List.nil_append, invRev_nil', List.append_nil]; exact IsConj.refl _⟩
  | cons y h' ih =>
    intro a ha hred
    have hred' : FreeGroup.IsReduced (h' ++ d ++ invRev h') := by
      rw [sandwich_eq] at hred; exact hred.infix ⟨[y], [linv y], by simp⟩
    by_cases ha0 : a = []
    · subst ha0
      exact Or.inl ⟨[], IsRot.refl [], isConj_iff.2 ⟨(mk (y :: h'))⁻¹, by wgroup⟩⟩
    rcases List.eq_nil_or_concat a with h0 | ⟨a₀, b, hb⟩
    · exact absurd h0 ha0
    rw [List.concat_eq_append] at hb
    subst hb
    by_cases hby : b = linv y
    · have hrot : IsRot (b :: a₀) (a₀ ++ [b]) := ⟨a₀, [b], rfl, rfl⟩
      have hconj : IsConj (mk (a₀ ++ [b] ++ (y :: h' ++ d ++ invRev (y :: h'))) : F)
          (mk ((b :: a₀) ++ (h' ++ d ++ invRev h'))) :=
        isConj_iff.2 ⟨(ltr y)⁻¹, by subst hby; wgroup⟩
      rcases ih (b :: a₀) (hrot.cr ha) hred' with ⟨a', ha', hc⟩ | ⟨w, hw, hc1, hc2⟩
      · exact Or.inl ⟨a', ha'.trans hrot, hconj.trans hc⟩
      · exact Or.inr ⟨w, hw, hconj.trans hc1, hc2.trans hrot.isConj.symm⟩
    obtain ⟨z, t, hzt⟩ := List.exists_cons_of_ne_nil ha0
    by_cases hzy : z = y
    · subst hzy
      have hrot : IsRot (t ++ [z]) (a₀ ++ [b]) := by rw [hzt]; exact ⟨[z], t, rfl, rfl⟩
      have hconj : IsConj (mk (a₀ ++ [b] ++ (z :: h' ++ d ++ invRev (z :: h'))) : F)
          (mk ((t ++ [z]) ++ (h' ++ d ++ invRev h'))) :=
        isConj_iff.2 ⟨(ltr z)⁻¹, by rw [hzt]; wgroup⟩
      rcases ih (t ++ [z]) (hrot.cr ha) hred' with ⟨a', ha', hc⟩ | ⟨w, hw, hc1, hc2⟩
      · exact Or.inl ⟨a', ha'.trans hrot, hconj.trans hc⟩
      · exact Or.inr ⟨w, hw, hconj.trans hc1, hc2.trans hrot.isConj.symm⟩
    ·
      right
      set W := a₀ ++ [b] ++ (y :: h' ++ d ++ invRev (y :: h')) with hW
      have hWcr : IsCyclicallyReduced W := by
        rw [isCyclicallyReduced_iff']
        refine ⟨?_, ?_⟩
        · rw [hW, isReduced_append]
          refine ⟨ha.isReduced, hred, ?_⟩
          intro u hu v hv
          rw [getLast?_snoc] at hu; simp at hu hv; subst hu hv
          rw [Ne, eq_linv_comm]; exact hby
        · intro u hu v hv
          have hW2 : W = (a₀ ++ [b] ++ (y :: h' ++ d ++ invRev h')) ++ [linv y] := by
            rw [hW, invRev_cons']; simp
          rw [hW2, getLast?_snoc] at hu
          rw [hW, List.head?_append, hzt] at hv
          simp at hu hv; subst hu hv
          simpa using hzy
      refine ⟨invRev (y :: h') ++ (a₀ ++ [b]) ++ (y :: h') ++ d, ?_, ?_, ?_⟩
      · have : IsRot (invRev (y :: h') ++ (a₀ ++ [b]) ++ (y :: h') ++ d) W :=
          ⟨a₀ ++ [b] ++ (y :: h') ++ d, invRev (y :: h'), by rw [hW]; simp, by simp⟩
        exact this.cr hWcr
      · exact isConj_iff.2 ⟨(mk (a₀ ++ [b] ++ (y :: h') ++ d))⁻¹, by rw [hW]; wgroup⟩
      · exact isConj_iff.2 ⟨mk (y :: h'), by wgroup⟩

theorem inF_of_form {D U V g : F} {ε : Bool}
    (hV : RowEq V (mk (core U) * (g * mk (dsgn (core D) ε) * g⁻¹))) : InF D U V ∨ InF D V U := by
  have hds : IsCyclicallyReduced (dsgn (core D) ε) := dsgn_cr (core_cr D) ε
  obtain ⟨hh, r, hr, hred, heq⟩ := nf g.toWord hds
  rw [mk_toWord] at heq
  rw [heq, ← mk_append] at hV
  rcases oe_core hh (core U) (core_cr U) hred with ⟨a', ha', hc⟩ | ⟨w, hw, hc1, hc2⟩
  · left; rw [inF_iff]; exact ⟨a', r, ε, ha', hr, hV.conj_right hc⟩
  · right
    refine inF_of_rep (ε := !ε) (e := invRev r) hw (hV.conj_right hc1) ?_ ?_
    · rw [← dsgn_invRev]; exact hr.irev
    · exact RowEq.of_conj ((core_conj U).symm.trans hc2.symm)

theorem ev_iff_inF (D U V : F) : Ev D U V ↔ InF D U V ∨ InF D V U := by
  constructor
  · intro h
    obtain ⟨g, ε, hV⟩ := event_form h
    exact inF_of_form hV
  · rintro (h | h)
    · exact Ev.of_inF h
    · exact (Ev.of_inF h).symm

theorem one_event (D U V : F) : E1 D U V ↔ RowEq U V ∨ InF D U V ∨ InF D V U := by
  unfold E1; rw [ev_iff_inF]

def dpow (D : F) : Bool → F
  | true => D
  | false => D⁻¹

theorem dpow_form {D E : F} (h : RowEq D E) : ∃ (m : F) (ε : Bool), E = m * dpow D ε * m⁻¹ := by
  rcases h with h | h
  · obtain ⟨m, hm⟩ := isConj_iff.1 h; exact ⟨m, true, hm.symm⟩
  · obtain ⟨m, hm⟩ := isConj_iff.1 h
    exact ⟨m, false, by simp only [dpow]; rw [← inv_inv E, ← hm]; group⟩

theorem ev_iff_conj (D A T : F) :
    Ev D A T ↔ ∃ (q : F) (ε : Bool), RowEq T (A * (q * dpow D ε * q⁻¹)) := by
  constructor
  · intro h
    obtain ⟨g, ε, hV⟩ := event_form h
    obtain ⟨k, hk⟩ := isConj_iff.1 (core_conj A)
    obtain ⟨m, ε', hm⟩ := dpow_form (rowEq_dsgn D ε)
    refine ⟨k * g * m, ε', hV.conj_right (isConj_iff.2 ⟨k, ?_⟩)⟩
    rw [hm]; conv_rhs => rw [← hk]
    group
  · rintro ⟨q, ε, h⟩
    refine ⟨A, q * dpow D ε * q⁻¹, RowEq.refl A, ?_, Or.inl h⟩
    cases ε
    · exact Or.inr (isConj_iff.2 ⟨q, by simp only [dpow]; group⟩)
    · exact Or.inl (isConj_iff.2 ⟨q, rfl⟩)

theorem one_event_conj (D A T : F) :
    (∃ (q : F) (ε : Bool), RowEq T (A * (q * dpow D ε * q⁻¹))) ↔ InF D A T ∨ InF D T A := by
  rw [← ev_iff_conj, ev_iff_inF]

theorem isRot_swap (p s : Word) : IsRot (s ++ p) (p ++ s) := ⟨p, s, rfl, rfl⟩

theorem peel : ∀ (a d : Word), FreeGroup.IsReduced a → FreeGroup.IsReduced d →
    ∃ a₁ s d₁, a = a₁ ++ s ∧ d = invRev s ++ d₁ ∧ FreeGroup.IsReduced (a₁ ++ d₁) := by
  intro a
  induction a using List.reverseRecOn with
  | nil => intro d _ hd; exact ⟨[], [], d, by simp, by simp, by simpa using hd⟩
  | append_singleton a₀ x ih =>
    intro d ha hd
    cases d with
    | nil => exact ⟨a₀ ++ [x], [], [], by simp, by simp, by simpa using ha⟩
    | cons y d' =>
      by_cases hxy : y = linv x
      · obtain ⟨a₁, s, d₁, h1, h2, h3⟩ :=
          ih d' (ha.infix ⟨[], [x], by simp⟩) (hd.infix ⟨[y], [], by simp⟩)
        refine ⟨a₁, s ++ [x], d₁, by simp [h1], ?_, h3⟩
        rw [invRev_append, invRev_singleton, ← hxy, h2]; simp
      · refine ⟨a₀ ++ [x], [], y :: d', by simp, by simp, ?_⟩
        rw [isReduced_append]
        refine ⟨ha, hd, ?_⟩
        intro u hu v hv
        rw [getLast?_snoc] at hu; simp at hu hv; subst hu hv; exact hxy

theorem peel2 : ∀ (u v : Word), FreeGroup.IsReduced (u ++ v) →
    ∃ t u' v', u = t ++ u' ∧ v = v' ++ invRev t ∧ FreeGroup.IsReduced (u' ++ v') ∧
      (u' = [] ∨ v' = [] ∨ IsCyclicallyReduced (u' ++ v')) := by
  intro u
  induction u with
  | nil => intro v h; exact ⟨[], [], v, by simp, by simp, by simpa using h, Or.inl rfl⟩
  | cons x u₀ ih =>
    intro v h
    rcases List.eq_nil_or_concat v with rfl | ⟨v₀, y, hv⟩
    · exact ⟨[], x :: u₀, [], by simp, by simp, by simpa using h, Or.inr (Or.inl rfl)⟩
    · rw [List.concat_eq_append] at hv; subst hv
      by_cases hxy : y = linv x
      · obtain ⟨t, u', v', h1, h2, h3, h4⟩ := ih v₀ (h.infix ⟨[x], [y], by simp⟩)
        refine ⟨x :: t, u', v', by simp [h1], ?_, h3, h4⟩
        rw [invRev_cons', h2, hxy]; simp
      · refine ⟨[], x :: u₀, v₀ ++ [y], by simp, by simp, by simpa using h, Or.inr (Or.inr ?_)⟩
        rw [isCyclicallyReduced_iff']
        refine ⟨h, ?_⟩
        intro a ha b hb
        rw [← List.append_assoc, getLast?_snoc] at ha
        simp at ha hb; subst ha hb
        rw [Ne, eq_linv_comm]; exact hxy

theorem second_arm_key {D U V : F} (h : InF D V U) : Delete D V U ∨ InF D U V := by
  rw [inF_iff] at h
  obtain ⟨a, d, ε, ha, hd, hU⟩ := h
  have hacr := ha.cr (core_cr V)
  have hdcr := hd.cr (dsgn_cr (core_cr D) ε)
  obtain ⟨a₁, s, d₁, rfl, rfl, hr1⟩ := peel a d hacr.isReduced hdcr.isReduced
  obtain ⟨t, u', v', rfl, rfl, hr2, hcase⟩ := peel2 a₁ d₁ hr1
  have hUc : RowEq U (mk (u' ++ v')) := hU.conj_right (isConj_iff.2 ⟨(mk t)⁻¹, by wgroup⟩)
  have hVa : IsConj V (mk (t ++ u' ++ s)) := (core_conj V).symm.trans ha.isConj
  have hdinv : IsRot (t ++ invRev v' ++ s) (dsgn (core D) (!ε)) := by
    rw [← dsgn_invRev]
    have := hd.irev
    rwa [invRev_append, invRev_append, invRev_invRev, invRev_invRev] at this
  rcases hcase with hu | hv | hcr
  ·
    subst hu
    right
    have hv'red : FreeGroup.IsReduced v' := by simpa using hr2
    have hk := reduceCyclically.conj_conjugator_reduceCyclically v'
    set k := reduceCyclically.conjugator v'
    set c := reduceCyclically v'
    have hccr : IsCyclicallyReduced c := reduceCyclically.isCyclicallyReduced hv'red
    refine inF_of_rep (ε := !ε) (e := invRev c ++ invRev k ++ s ++ t ++ k) hccr ?_ ?_ ?_
    · refine hUc.conj_right (isConj_iff.2 ⟨(mk k)⁻¹, ?_⟩)
      rw [List.nil_append, ← hk]; wgroup
    · refine IsRot.trans ?_ hdinv
      have hv2 : invRev v' = k ++ invRev c ++ invRev k := by
        rw [← hk, invRev_append, invRev_append, invRev_invRev, List.append_assoc]
      rw [hv2]
      exact ⟨t ++ k, invRev c ++ invRev k ++ s, by simp, by simp⟩
    · exact RowEq.of_conj (hVa.trans (isConj_iff.2 ⟨(mk k)⁻¹ * (mk t)⁻¹, by wgroup⟩))
  ·
    subst hv
    left
    obtain ⟨i, hi⟩ := exists_rot ((isRot_swap (t ++ u') s).trans ha)
    obtain ⟨j, hj⟩ := exists_rot ((isRot_swap t s).trans
      (by simpa using hdinv : IsRot (t ++ s) (dsgn (core D) (!ε))))
    refine ⟨i, j, !ε, u', by rw [← hi, ← hj]; simp, by simpa using hUc⟩
  ·
    right
    refine inF_of_rep (ε := !ε) (e := invRev v' ++ s ++ t) hcr hUc ?_ ?_
    · refine IsRot.trans ?_ hdinv
      exact ⟨t, invRev v' ++ s, by simp, by simp⟩
    · exact RowEq.of_conj (hVa.trans (isConj_iff.2 ⟨(mk t)⁻¹, by wgroup⟩))

theorem delete_inF {D V U : F} (h : Delete D V U) : InF D V U := by
  obtain ⟨i, j, ε, u, he, hU⟩ := h
  rw [inF_iff]
  refine ⟨u ++ rot (dsgn (core D) ε) j, invRev (rot (dsgn (core D) ε) j), !ε, ?_, ?_, ?_⟩
  · exact (isRot_swap _ _).trans (by rw [← he]; exact isRot_rot _ _)
  · rw [← dsgn_invRev]; exact (isRot_rot _ _).irev
  · refine hU.conj_right (isConj_iff.2 ⟨1, by wgroup⟩)

theorem second_arm (D A T : F) : (InF D A T ∨ InF D T A) ↔ (Delete D A T ∨ InF D T A) := by
  constructor
  · rintro (h | h)
    · exact second_arm_key h
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl (delete_inF h)
    · exact Or.inr h

theorem first_index (D A C : F) : (InF D A C ∨ InF D C A) ↔ (InF D A C ∨ Delete D C A) := by
  have := second_arm D C A
  constructor
  · intro h; rcases this.1 h.symm with h | h
    · exact Or.inr h
    · exact Or.inl h
  · intro h; rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (delete_inF h)

theorem split_le {a b c d : Word} (h : a ++ b = c ++ d) (hl : c.length ≤ a.length) :
    ∃ v, a = c ++ v ∧ d = v ++ b := by
  rcases List.append_eq_append_iff.1 h with ⟨as, h1, h2⟩ | ⟨bs, h1, h2⟩
  · have hl' := congrArg List.length h1
    simp only [List.length_append] at hl'
    have has : as = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst has
    exact ⟨[], by simpa using h1.symm, by simpa using h2.symm⟩
  · exact ⟨bs, h1, h2⟩

theorem rowEq_rot {X : F} {p s : Word} (h : RowEq X (mk (p ++ s))) : RowEq X (mk (s ++ p)) :=
  rowEq_mk_rot h (isRot_swap p s)

theorem surgery_overlap {D A T : F} {e₁ u₁ e₂ u₂ P S : Word} (h1 : e₁ ++ u₁ = P ++ S)
    (h2 : e₂ ++ u₂ = S ++ P) (hlen : e₁.length = e₂.length) (hP : P ≠ [])
    (hPn : P.length < e₁.length) (hu : u₁ ≠ []) (hD1 : RowEq D (mk e₁)) (hD2 : RowEq D (mk e₂))
    (hA : RowEq A (mk u₁)) (hT : RowEq T (mk u₂)) :
    ∃ ℓ : Word, ℓ.length < (e₁ ++ u₁).length ∧ E1 D A (mk ℓ) ∧ E1 D (mk ℓ) T := by
  obtain ⟨v, rfl, rfl⟩ := split_le h1 hPn.le
  have hPl : 0 < P.length := List.length_pos_iff.2 hP
  have hul : 0 < u₁.length := List.length_pos_iff.2 hu
  simp only [List.length_append] at hlen hPn
  by_cases hc : P.length ≤ u₁.length
  ·
    obtain ⟨C, hC1, rfl⟩ := split_le (a := v ++ u₁) (b := P) (c := e₂) (d := u₂)
      (by simp [h2]) (by simp; omega)
    obtain ⟨w, rfl, rfl⟩ := split_le hC1.symm (by omega)
    refine ⟨C ++ invRev v, ?_, ?_, ?_⟩
    · simp only [List.length_append, invRev_length] at hlen ⊢; omega
    · refine Or.inr ⟨mk (C ++ w), (mk (v ++ w))⁻¹, rowEq_rot hA, hD2.inv_right, Or.inl ?_⟩
      exact RowEq.of_conj (isConj_iff.2 ⟨1, by wgroup⟩)
    · refine Or.inr ⟨mk (C ++ invRev v), mk (v ++ P), RowEq.refl _, rowEq_rot hD1, Or.inl ?_⟩
      exact hT.conj_right (isConj_iff.2 ⟨1, by wgroup⟩)
  ·
    rw [not_le] at hc
    obtain ⟨P₁, rfl, hP₁⟩ := split_le (a := e₂) (b := u₂) (c := v ++ u₁) (d := P)
      (by simp [h2]) (by simp; omega)
    subst hP₁
    have hNA : E1 D (mk (invRev (P₁ ++ v))) A := by
      refine Or.inr ⟨mk (invRev (P₁ ++ v)), mk (P₁ ++ (v ++ u₁)), RowEq.refl _,
        rowEq_rot hD2, Or.inl ?_⟩
      exact hA.conj_right (isConj_iff.2 ⟨1, by wgroup⟩)
    refine ⟨invRev (P₁ ++ v), ?_, hNA.symm, ?_⟩
    · simp only [List.length_append, invRev_length] at hlen ⊢; omega
    · refine Or.inr ⟨mk (invRev (v ++ P₁)), mk (v ++ (P₁ ++ u₂)), ?_, ?_, Or.inl ?_⟩
      · rw [invRev_append, invRev_append]; exact rowEq_rot (RowEq.refl _)
      · exact rowEq_mk_rot hD1 ⟨P₁ ++ u₂, v, by simp, by simp⟩
      · exact hT.conj_right (isConj_iff.2 ⟨1, by wgroup⟩)

theorem surgery {D A T : F} {e₁ u₁ e₂ u₂ : Word} (hpos : 0 < e₁.length)
    (hlen : e₁.length = e₂.length) (hu : u₁ ≠ []) (hrot : IsRot (e₂ ++ u₂) (e₁ ++ u₁))
    (hD1 : RowEq D (mk e₁)) (hD2 : RowEq D (mk e₂)) (hA : RowEq A (mk u₁))
    (hT : RowEq T (mk u₂)) :
    RowEq A T ∨ ∃ ℓ : Word, ℓ.length < (e₁ ++ u₁).length ∧ E1 D A (mk ℓ) ∧ E1 D (mk ℓ) T := by
  obtain ⟨P, S, h1, h2⟩ := hrot
  have hL := congrArg List.length h1
  have hL2 := congrArg List.length h2
  simp only [List.length_append] at hL hL2
  by_cases hP0 : P = []
  · subst hP0
    simp only [List.nil_append, List.append_nil] at h1 h2
    obtain ⟨-, rfl⟩ := List.append_inj (h1.trans h2.symm) hlen
    exact Or.inl (hA.trans hT.symm)
  by_cases hS0 : S = []
  · subst hS0
    simp only [List.nil_append, List.append_nil] at h1 h2
    obtain ⟨-, rfl⟩ := List.append_inj (h1.trans h2.symm) hlen
    exact Or.inl (hA.trans hT.symm)
  right
  by_cases hPn : P.length < e₁.length
  · exact surgery_overlap h1 h2 hlen hP0 hPn hu hD1 hD2 hA hT
  by_cases hSn : S.length < e₂.length
  · have hu2 : u₂ ≠ [] := by
      have := List.length_pos_iff.2 hu
      intro h; subst h; simp at hL2; omega
    obtain ⟨ℓ, hℓ, hTℓ, hℓA⟩ := surgery_overlap h2 h1 hlen.symm hS0 hSn hu2 hD2 hD1 hT hA
    refine ⟨ℓ, ?_, hℓA.symm, hTℓ.symm⟩
    simp only [List.length_append] at hℓ ⊢; omega
  ·
    rw [not_lt] at hPn hSn
    obtain ⟨C, rfl, rfl⟩ := split_le h1.symm hPn
    obtain ⟨E, rfl, rfl⟩ := split_le h2.symm hSn
    refine ⟨C ++ E, ?_, ?_, ?_⟩
    · simp only [List.length_append] at hlen ⊢; omega
    · refine Or.inr ⟨mk (E ++ (C ++ e₂)), (mk e₂)⁻¹, ?_, hD2.inv_right, Or.inl ?_⟩
      · exact rowEq_mk_rot hA ⟨C ++ e₂, E, by simp, by simp⟩
      · exact RowEq.of_conj (isConj_iff.2 ⟨mk E, by wgroup⟩)
    · refine Or.inr ⟨mk (C ++ E), mk e₁, RowEq.refl _, hD1, Or.inl ?_⟩
      exact hT.conj_right (isConj_iff.2 ⟨mk C, by wgroup⟩)

theorem length_dsgn (d : Word) (ε : Bool) : (dsgn d ε).length = d.length := by
  cases ε <;> simp [dsgn, invRev_length]

theorem length_rot (w : Word) (i : ℕ) : (rot w i).length = w.length := (isRot_rot w i).length_eq

theorem InF.congr_right {D U M M₂ : F} (h : InF D U M) (hM : RowEq M M₂) : InF D U M₂ := by
  obtain ⟨i, j, ε, h⟩ := h; exact ⟨i, j, ε, hM.symm.trans h⟩

theorem two_event_necessity {D A T : F} (hD : D ≠ 1) (hA : A ≠ 1) :
    ∀ n (M : F), (core M).length = n → E1 D A M → E1 D M T →
      E1 D A T ∨ ∃ M, (InF D A M ∨ InF D T M) ∧ E1 D A M ∧ E1 D M T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hn hAM hMT
  rcases (one_event D A M).1 hAM with h | h | h
  · exact Or.inl (hMT.congr_left h.symm)
  · exact Or.inr ⟨M, Or.inl h, hAM, hMT⟩
  rcases second_arm_key h with hdelA | h'
  swap
  · exact Or.inr ⟨M, Or.inl h', hAM, hMT⟩
  rcases (one_event D M T).1 hMT with g | g | g
  · exact Or.inl (hAM.congr_right g)
  swap
  · exact Or.inr ⟨M, Or.inr g, hAM, hMT⟩
  rcases second_arm_key g with hdelT | g'
  swap
  · exact Or.inr ⟨M, Or.inr g', hAM, hMT⟩

  obtain ⟨i₁, j₁, ε₁, u₁, he₁, hA1⟩ := hdelA
  obtain ⟨i₂, j₂, ε₂, u₂, he₂, hT2⟩ := hdelT
  have hlen1 : (rot (dsgn (core D) ε₁) j₁).length = (core D).length := by
    rw [length_rot, length_dsgn]
  have hlen2 : (rot (dsgn (core D) ε₂) j₂).length = (core D).length := by
    rw [length_rot, length_dsgn]
  have hpos : 0 < (core D).length := List.length_pos_iff.2 (fun h => hD (core_eq_nil h))
  have hu : u₁ ≠ [] := by
    rintro rfl; exact hA (RowEq.eq_one (by simpa using hA1))
  have hrot : IsRot (rot (dsgn (core D) ε₂) j₂ ++ u₂) (rot (dsgn (core D) ε₁) j₁ ++ u₁) := by
    rw [← he₁, ← he₂]; exact (isRot_rot _ _).trans (isRot_rot _ _).symm
  rcases surgery (by omega) (hlen1.trans hlen2.symm) hu hrot
      (rowEq_mk_rot (rowEq_dsgn D ε₁) (isRot_rot _ _))
      (rowEq_mk_rot (rowEq_dsgn D ε₂) (isRot_rot _ _)) hA1 hT2 with h | ⟨ℓ, hℓ, h1, h2⟩
  · exact Or.inl (E1.of_rowEq h)
  · have hlt : (core (mk ℓ)).length < n := by
      have := core_mk_length_le ℓ
      rw [← he₁, length_rot] at hℓ
      omega
    exact ih _ hlt (mk ℓ) rfl h1 h2

theorem two_event (D A T : F) (hD : D ≠ 1) (hA : A ≠ 1) :
    E2 D A T ↔ E1 D A T ∨ ∃ M, (InF D A M ∨ InF D T M) ∧ E1 D A M ∧ E1 D M T := by
  constructor
  · rintro ⟨M, h1, h2⟩; exact two_event_necessity hD hA _ M rfl h1 h2
  · rintro (h | ⟨M, -, h1, h2⟩)
    · exact ⟨T, h, E1.of_rowEq (RowEq.refl T)⟩
    · exact ⟨M, h1, h2⟩

theorem two_event_tests (D A T : F) (hD : D ≠ 1) (hA : A ≠ 1) :
    E2 D A T ↔ E1 D A T ∨ (∃ M, InF D A M ∧ InF D T M) ∨
      (∃ M, InF D A M ∧ Delete D M T) ∨ (∃ M, InF D T M ∧ Delete D M A) := by
  rw [two_event D A T hD hA]
  constructor
  · rintro (h | ⟨M, hM | hM, hAM, hMT⟩)
    · exact Or.inl h
    · rcases (one_event D M T).1 hMT with g | g | g
      · exact Or.inl (E1.of_inF (hM.congr_right g))
      · rcases second_arm_key g with g' | g'
        · exact Or.inr (Or.inr (Or.inl ⟨M, hM, g'⟩))
        · exact Or.inr (Or.inl ⟨M, hM, g'⟩)
      · exact Or.inr (Or.inl ⟨M, hM, g⟩)
    · rcases (one_event D A M).1 hAM with g | g | g
      · exact Or.inl (E1.of_inF (hM.congr_right g.symm)).symm
      · exact Or.inr (Or.inl ⟨M, g, hM⟩)
      · rcases second_arm_key g with g' | g'
        · exact Or.inr (Or.inr (Or.inr ⟨M, hM, g'⟩))
        · exact Or.inr (Or.inl ⟨M, g', hM⟩)
  · rintro (h | ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨M, Or.inl h1, E1.of_inF h1, (E1.of_inF h2).symm⟩
    · exact Or.inr ⟨M, Or.inl h1, E1.of_inF h1, E1.of_inF (delete_inF h2)⟩
    · exact Or.inr ⟨M, Or.inr h1, (E1.of_inF (delete_inF h2)).symm, (E1.of_inF h1).symm⟩

theorem rot_min (w : Word) (i : ℕ) : rot w i = rot w (min i w.length) := by
  rcases le_total i w.length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, rot_of_le h, rot_of_le le_rfl]

def rotList (w : Word) : List Word := (List.range (w.length + 1)).map (rot w)

theorem isRot_iff_mem (r w : Word) : IsRot r w ↔ r ∈ rotList w := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := exists_rot h
    rw [rot_min]
    exact List.mem_map.2 ⟨min i w.length, List.mem_range.2 (by omega), rfl⟩
  · intro h
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
    exact isRot_rot w i

def rowEqB (U V : F) : Bool :=
  decide (core U ∈ rotList (core V)) || decide (core U ∈ rotList (invRev (core V)))

theorem rowEqB_iff (U V : F) : rowEqB U V = true ↔ RowEq U V := by
  rw [conj_core_iff, isRot_iff_mem, isRot_iff_mem]; simp [rowEqB]

instance (U V : F) : Decidable (RowEq U V) := decidable_of_iff _ (rowEqB_iff U V)

def fList (D U : F) : List F :=
  (List.range ((core U).length + 1)).flatMap fun i =>
    (List.range ((core D).length + 1)).flatMap fun j =>
      [true, false].map fun ε => mk (rot (core U) i ++ rot (dsgn (core D) ε) j)

theorem inF_iff_fList {D U M : F} : InF D U M ↔ ∃ X ∈ fList D U, RowEq M X := by
  constructor
  · rintro ⟨i, j, ε, h⟩
    refine ⟨_, ?_, h⟩
    rw [rot_min (core U) i, rot_min _ j, length_dsgn]
    simp only [fList, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨min i (core U).length, by omega, min j (core D).length, by omega, ε,
      by cases ε <;> simp, rfl⟩
  · rintro ⟨X, hX, h⟩
    simp only [fList, List.mem_flatMap, List.mem_range, List.mem_map] at hX
    obtain ⟨i, -, j, -, ε, -, rfl⟩ := hX
    exact ⟨i, j, ε, h⟩

instance (D U M : F) : Decidable (InF D U M) := decidable_of_iff _ inF_iff_fList.symm

instance (D U V : F) : Decidable (E1 D U V) := decidable_of_iff _ (one_event D U V).symm

theorem delete_iff {D V U : F} : Delete D V U ↔
    ∃ i ∈ List.range ((core V).length + 1), ∃ j ∈ List.range ((core D).length + 1),
      ∃ ε ∈ [true, false], (rot (core V) i).take (core D).length = rot (dsgn (core D) ε) j ∧
        RowEq U (mk ((rot (core V) i).drop (core D).length)) := by
  constructor
  · rintro ⟨i, j, ε, u, he, hU⟩
    have hl : (rot (dsgn (core D) ε) j).length = (core D).length := by
      rw [length_rot, length_dsgn]
    refine ⟨min i (core V).length, List.mem_range.2 (by omega), min j (core D).length,
      List.mem_range.2 (by omega), ε, by cases ε <;> simp, ?_⟩
    rw [← rot_min, ← length_dsgn _ ε, ← rot_min, length_dsgn, he, ← hl]
    simpa using hU
  · rintro ⟨i, -, j, -, ε, -, h1, h2⟩
    refine ⟨i, j, ε, _, ?_, h2⟩
    rw [← h1, List.take_append_drop]

instance (D V U : F) : Decidable (Delete D V U) := decidable_of_iff _ delete_iff.symm

theorem InF.congr_src {D U U₂ M : F} (h : InF D U M) (hU : RowEq U U₂) : InF D U₂ M := by
  rw [inF_iff] at h
  obtain ⟨a, e, ε, ha, he, hM⟩ := h
  exact inF_of_rep (ha.cr (core_cr U)) (hU.symm.trans
    (RowEq.of_conj ((core_conj U).symm.trans ha.isConj))) he hM

theorem donor_rot_congr {D D₂ : F} (hD : RowEq D D₂) {e : Word} {ε : Bool}
    (he : IsRot e (dsgn (core D) ε)) : ∃ ε₂, IsRot e (dsgn (core D₂) ε₂) := by
  rcases rowEq_rep (core_cr D) (hD.symm.trans (RowEq.of_conj (core_conj D).symm)) with h | h
  ·
    cases ε
    · exact ⟨false, he.trans h.irev⟩
    · exact ⟨true, he.trans h⟩
  · cases ε
    · exact ⟨true, by simpa [dsgn] using he.trans h⟩
    · refine ⟨false, he.trans ?_⟩
      simpa [dsgn, invRev_invRev] using h.irev

theorem InF.congr_donor {D D₂ U M : F} (h : InF D U M) (hD : RowEq D D₂) : InF D₂ U M := by
  rw [inF_iff] at h ⊢
  obtain ⟨a, e, ε, ha, he, hM⟩ := h
  obtain ⟨ε₂, he₂⟩ := donor_rot_congr hD he
  exact ⟨a, e, ε₂, ha, he₂, hM⟩

theorem Delete.congr_src {D V V₂ U : F} (h : Delete D V U) (hV : RowEq V V₂) : Delete D V₂ U := by
  obtain ⟨i, j, ε, u, he, hU⟩ := h
  have hrot : IsRot (rot (dsgn (core D) ε) j ++ u) (core V) := by rw [← he]; exact isRot_rot _ _
  rcases rowEq_rep (core_cr V) (hV.symm.trans (RowEq.of_conj (core_conj V).symm)) with h | h
  · obtain ⟨i₂, hi⟩ := exists_rot (hrot.trans h)
    exact ⟨i₂, j, ε, u, hi.symm, hU⟩
  ·
    have h2 : IsRot (invRev (rot (dsgn (core D) ε) j) ++ invRev u) (core V₂) := by
      have := hrot.irev.trans h
      rw [invRev_append] at this
      exact (isRot_swap _ _).trans this
    obtain ⟨i₂, hi⟩ := exists_rot h2
    have he2 : IsRot (invRev (rot (dsgn (core D) ε) j)) (dsgn (core D) (!ε)) := by
      rw [← dsgn_invRev]; exact (isRot_rot _ _).irev
    obtain ⟨j₂, hj⟩ := exists_rot he2
    refine ⟨i₂, j₂, !ε, invRev u, by rw [← hi, ← hj], ?_⟩
    rw [mk_invRev]; exact hU.inv_right

theorem Delete.congr_right {D V U U₂ : F} (h : Delete D V U) (hU : RowEq U U₂) :
    Delete D V U₂ := by
  obtain ⟨i, j, ε, u, he, h⟩ := h; exact ⟨i, j, ε, u, he, hU.symm.trans h⟩

theorem Delete.congr_donor {D D₂ V U : F} (h : Delete D V U) (hD : RowEq D D₂) :
    Delete D₂ V U := by
  obtain ⟨i, j, ε, u, he, hU⟩ := h
  obtain ⟨ε₂, he₂⟩ := donor_rot_congr hD (isRot_rot (dsgn (core D) ε) j)
  obtain ⟨j₂, hj⟩ := exists_rot he₂
  exact ⟨i, j₂, ε₂, u, by rw [he, ← hj], hU⟩

def e2B (D A T : F) : Bool :=
  decide (E1 D A T) ||
  (fList D A).any (fun X => (fList D T).any (fun Y => decide (RowEq X Y))) ||
  (fList D A).any (fun X => decide (Delete D X T)) ||
  (fList D T).any (fun X => decide (Delete D X A))

theorem e2B_iff (D A T : F) (hD : D ≠ 1) (hA : A ≠ 1) : e2B D A T = true ↔ E2 D A T := by
  rw [two_event_tests D A T hD hA]
  simp only [e2B, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro (((h | ⟨X, hX, Y, hY, hXY⟩) | ⟨X, hX, hd⟩) | ⟨X, hX, hd⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨X, inF_iff_fList.2 ⟨X, hX, RowEq.refl X⟩,
        inF_iff_fList.2 ⟨Y, hY, hXY⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨X, inF_iff_fList.2 ⟨X, hX, RowEq.refl X⟩, hd⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨X, inF_iff_fList.2 ⟨X, hX, RowEq.refl X⟩, hd⟩))
  · rintro (h | ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩ | ⟨M, h1, h2⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · obtain ⟨X, hX, hMX⟩ := inF_iff_fList.1 h1
      obtain ⟨Y, hY, hMY⟩ := inF_iff_fList.1 h2
      exact Or.inl (Or.inl (Or.inr ⟨X, hX, Y, hY, hMX.symm.trans hMY⟩))
    · obtain ⟨X, hX, hMX⟩ := inF_iff_fList.1 h1
      exact Or.inl (Or.inr ⟨X, hX, h2.congr_src hMX⟩)
    · obtain ⟨X, hX, hMX⟩ := inF_iff_fList.1 h1
      exact Or.inr ⟨X, hX, h2.congr_src hMX⟩

theorem ff_iff (D A T : F) : (∃ M, InF D A M ∧ InF D T M) ↔
    (fList D A).any (fun X => (fList D T).any (fun Y => decide (RowEq X Y))) = true := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨M, h1, h2⟩
    obtain ⟨X, hX, hMX⟩ := inF_iff_fList.1 h1
    obtain ⟨Y, hY, hMY⟩ := inF_iff_fList.1 h2
    exact ⟨X, hX, Y, hY, hMX.symm.trans hMY⟩
  · rintro ⟨X, hX, Y, hY, hXY⟩
    exact ⟨X, inF_iff_fList.2 ⟨X, hX, RowEq.refl X⟩, inF_iff_fList.2 ⟨Y, hY, hXY⟩⟩

inductive FreeMove : F × F → F × F → Prop
  | conjD (g d u : F) : FreeMove (d, u) (g * d * g⁻¹, u)
  | invD (d u : F) : FreeMove (d, u) (d⁻¹, u)
  | conjU (g d u : F) : FreeMove (d, u) (d, g * u * g⁻¹)
  | invU (d u : F) : FreeMove (d, u) (d, u⁻¹)

inductive EventMove : F × F → F × F → Prop
  | right (d u : F) : EventMove (d, u) (d, u * d)
  | left (d u : F) : EventMove (d, u) (d, d * u)

inductive Path : ℕ → F × F → F × F → Prop
  | refl (k : ℕ) (s : F × F) : Path k s s
  | free {k : ℕ} {s t r : F × F} : FreeMove s t → Path k t r → Path k s r
  | event {k : ℕ} {s t r : F × F} : EventMove s t → Path k t r → Path (k + 1) s r

theorem E1.congr_donor {D D₂ U V : F} (h : E1 D U V) (hD : RowEq D D₂) : E1 D₂ U V := by
  rcases h with h | ⟨U', D', h1, h2, h3⟩
  · exact Or.inl h
  · exact Or.inr ⟨U', D', h1, hD.symm.trans h2, h3⟩

def ChainE (D : F) : ℕ → F → F → Prop
  | 0, U, V => RowEq U V
  | k + 1, U, V => ∃ M, E1 D U M ∧ ChainE D k M V

theorem ChainE.refl (D : F) : ∀ k U, ChainE D k U U
  | 0, U => RowEq.refl U
  | k + 1, U => ⟨U, E1.of_rowEq (RowEq.refl U), ChainE.refl D k U⟩

theorem ChainE.congr_donor {D D₂ : F} (hD : RowEq D D₂) : ∀ {k U V}, ChainE D k U V → ChainE D₂ k U V
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨M, h1, h2⟩ => ⟨M, h1.congr_donor hD, ChainE.congr_donor hD h2⟩

theorem ChainE.congr_left {D : F} : ∀ {k U U₂ V}, ChainE D k U V → RowEq U U₂ → ChainE D k U₂ V
  | 0, _, _, _, h, hU => hU.symm.trans h
  | _ + 1, _, _, _, ⟨M, h1, h2⟩, hU => ⟨M, h1.congr_left hU, h2⟩

theorem ChainE.congr_right {D : F} : ∀ {k U V V₂}, ChainE D k U V → RowEq V V₂ → ChainE D k U V₂
  | 0, _, _, _, h, hV => h.trans hV
  | _ + 1, _, _, _, ⟨M, h1, h2⟩, hV => ⟨M, h1, ChainE.congr_right h2 hV⟩

theorem path_sound {k : ℕ} {s t : F × F} (h : Path k s t) : RowEq s.1 t.1 ∧ ChainE s.1 k s.2 t.2 := by
  induction h with
  | refl k s => exact ⟨RowEq.refl _, ChainE.refl _ _ _⟩
  | free hm _ ih =>
    cases hm with
    | conjD g d u =>
      have hr : RowEq (g * d * g⁻¹) d := RowEq.of_conj (isConj_iff.2 ⟨g⁻¹, by group⟩)
      exact ⟨hr.symm.trans ih.1, ih.2.congr_donor hr⟩
    | invD d u =>
      have hr : RowEq d⁻¹ d := (RowEq.refl d).inv_left
      exact ⟨hr.symm.trans ih.1, ih.2.congr_donor hr⟩
    | conjU g d u =>
      exact ⟨ih.1, ih.2.congr_left (RowEq.of_conj (isConj_iff.2 ⟨g⁻¹, by group⟩))⟩
    | invU d u => exact ⟨ih.1, ih.2.congr_left (RowEq.refl u).inv_left⟩
  | event hm _ ih =>
    cases hm with
    | right d u =>
      exact ⟨ih.1, ⟨u * d, Or.inr ⟨u, d, RowEq.refl _, RowEq.refl _, Or.inl (RowEq.refl _)⟩, ih.2⟩⟩
    | left d u =>
      exact ⟨ih.1, ⟨d * u, Or.inr ⟨u, d, RowEq.refl _, RowEq.refl _, Or.inr (RowEq.refl _)⟩, ih.2⟩⟩

theorem Path.mono {k : ℕ} {s t : F × F} (h : Path k s t) : ∀ {k'}, k ≤ k' → Path k' s t := by
  induction h with
  | refl k s => intro k' _; exact Path.refl k' s
  | free hm _ ih => intro k' hk; exact Path.free hm (ih hk)
  | event hm _ ih =>
    intro k' hk
    obtain ⟨k'', rfl⟩ : ∃ k'', k' = k'' + 1 := ⟨k' - 1, by omega⟩
    exact Path.event hm (ih (by omega))

theorem Path.append {j : ℕ} {s t : F × F} (h : Path j s t) :
    ∀ {k r}, Path k t r → Path (j + k) s r := by
  induction h with
  | refl j s => intro k r h; exact h.mono (by omega)
  | free hm _ ih => intro k r h; exact Path.free hm (ih h)
  | event hm _ ih =>
    intro k r h
    rw [Nat.add_right_comm]; exact Path.event hm (ih h)

theorem path_recipient {D U V : F} (h : RowEq U V) (k : ℕ) : Path k (D, U) (D, V) := by
  rcases h with h | h
  · obtain ⟨g, rfl⟩ := isConj_iff.1 h
    exact Path.free (FreeMove.conjU g D U) (Path.refl _ _)
  · obtain ⟨g, hg⟩ := isConj_iff.1 h
    have : V = (g * U * g⁻¹)⁻¹ := by rw [hg, inv_inv]
    rw [this]
    exact Path.free (FreeMove.conjU g D U) (Path.free (FreeMove.invU _ _) (Path.refl _ _))

theorem path_donor {D D' U : F} (h : RowEq D D') (k : ℕ) : Path k (D, U) (D', U) := by
  rcases h with h | h
  · obtain ⟨g, rfl⟩ := isConj_iff.1 h
    exact Path.free (FreeMove.conjD g D U) (Path.refl _ _)
  · obtain ⟨g, hg⟩ := isConj_iff.1 h
    have : D' = (g * D * g⁻¹)⁻¹ := by rw [hg, inv_inv]
    rw [this]
    exact Path.free (FreeMove.conjD g D U) (Path.free (FreeMove.invD _ _) (Path.refl _ _))

theorem path_of_E1 {D U V : F} (h : E1 D U V) : Path 1 (D, U) (D, V) := by
  rcases h with h | ⟨U', D', hU, hD, hV⟩
  · exact path_recipient h 1
  have p1 : Path 0 (D, U) (D', U') := (path_recipient hU 0).append (path_donor hD 0)
  have p3 : ∀ W, RowEq V W → Path 0 (D', W) (D, V) := fun W hW =>
    (path_recipient hW.symm 0).append (path_donor hD.symm 0)
  rcases hV with hV | hV
  · have := p1.append (Path.event (EventMove.right D' U') (p3 _ hV))
    simpa using this
  · have := p1.append (Path.event (EventMove.left D' U') (p3 _ hV))
    simpa using this

theorem path_complete {D : F} : ∀ {k U V}, ChainE D k U V → Path k (D, U) (D, V)
  | 0, _, _, h => path_recipient h 0
  | k + 1, _, _, ⟨_, h1, h2⟩ => by
    have := (path_of_E1 h1).append (path_complete h2)
    rwa [Nat.add_comm] at this

theorem path_two_iff (D A T : F) :
    (∃ D' T', Path 2 (D, A) (D', T') ∧ RowEq T T') ↔ E2 D A T := by
  constructor
  · rintro ⟨D', T', hp, hT⟩
    obtain ⟨-, M, h1, M', h2, h3⟩ := path_sound hp
    exact ⟨M, h1, h2.congr_right (h3.trans hT.symm)⟩
  · rintro ⟨M, h1, h2⟩
    exact ⟨D, T, path_complete ⟨M, h1, T, h2, RowEq.refl T⟩, RowEq.refl T⟩

theorem path_one_iff (D U V : F) :
    (∃ D' V', Path 1 (D, U) (D', V') ∧ RowEq V V') ↔ E1 D U V := by
  constructor
  · rintro ⟨D', V', hp, hV⟩
    obtain ⟨-, M, h1, h2⟩ := path_sound hp
    exact h1.congr_right (h2.trans hV.symm)
  · intro h; exact ⟨D, V, path_of_E1 h, RowEq.refl V⟩

theorem two_event_path (D A T : F) (hD : D ≠ 1) (hA : A ≠ 1) :
    (∃ D' T', Path 2 (D, A) (D', T') ∧ RowEq T T') ↔
      E1 D A T ∨ ∃ M, (InF D A M ∨ InF D T M) ∧ E1 D A M ∧ E1 D M T := by
  rw [path_two_iff, two_event D A T hD hA]

def ab : F →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (if i = 0 then ((1 : ℤ), (0 : ℤ)) else (0, 1))

def det2 (U V : F) : ℤ :=
  (Multiplicative.toAdd (ab U)).1 * (Multiplicative.toAdd (ab V)).2 -
    (Multiplicative.toAdd (ab U)).2 * (Multiplicative.toAdd (ab V)).1

theorem ne_one_of_det {U V : F} (h : det2 U V = 1 ∨ det2 U V = -1) : U ≠ 1 ∧ V ≠ 1 := by
  constructor <;> rintro rfl <;> simp [det2] at h

theorem two_event_det (D A T : F) (hdet : det2 D A = 1 ∨ det2 D A = -1) :
    (∃ D' T', Path 2 (D, A) (D', T') ∧ RowEq T T') ↔
      E1 D A T ∨ ∃ M, (InF D A M ∨ InF D T M) ∧ E1 D A M ∧ E1 D M T :=
  two_event_path D A T (ne_one_of_det hdet).1 (ne_one_of_det hdet).2

end TwoEvent
