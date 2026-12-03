import Bluepug.FastWords
import Bluepug.Group

/-! Normal-closure certificate checker and sixty presentations, named by their defining words. Uppercase denotes an inverse. -/
namespace TrivialGroupCertificates

open AC Bluepug Function

inductive WordTrie where
  | empty : WordTrie
  | node : LW → WordTrie → WordTrie → WordTrie

def trieGet : Nat → WordTrie → Nat → LW
  | 0, _, _ => []
  | _ + 1, .empty, _ => []
  | _ + 1, .node v _ _, 0 => v
  | fuel + 1, .node _ l r, n + 1 =>
      if n % 2 == 0 then trieGet fuel l (n / 2) else trieGet fuel r (n / 2)

def trieSet : Nat → WordTrie → Nat → LW → WordTrie
  | 0, t, _, _ => t
  | _ + 1, .empty, 0, v => .node v .empty .empty
  | fuel + 1, .empty, n + 1, v =>
      if n % 2 == 0 then .node [] (trieSet fuel .empty (n / 2) v) .empty
      else .node [] .empty (trieSet fuel .empty (n / 2) v)
  | _ + 1, .node _ l r, 0, v => .node v l r
  | fuel + 1, .node u l r, n + 1, v =>
      if n % 2 == 0 then .node u (trieSet fuel l (n / 2) v) r
      else .node u l (trieSet fuel r (n / 2) v)

def TrieMem (N : Subgroup (Word 2)) : WordTrie → Prop
  | .empty => True
  | .node v l r => FreeGroup.mk v ∈ N ∧ TrieMem N l ∧ TrieMem N r

theorem trieGet_mem {N : Subgroup (Word 2)} :
    ∀ (fuel : Nat) (t : WordTrie) (idx : Nat), TrieMem N t → FreeGroup.mk (trieGet fuel t idx) ∈ N
  | 0, _, _, _ => N.one_mem
  | _ + 1, .empty, _, _ => N.one_mem
  | _ + 1, .node _ _ _, 0, ⟨hv, _, _⟩ => hv
  | fuel + 1, .node _ l r, n + 1, ⟨_, hl, hr⟩ => by
      simp only [trieGet]
      split_ifs
      · exact trieGet_mem fuel l (n / 2) hl
      · exact trieGet_mem fuel r (n / 2) hr

theorem trieSet_mem {N : Subgroup (Word 2)} :
    ∀ (fuel : Nat) (t : WordTrie) (idx : Nat) (v : LW),
      TrieMem N t → FreeGroup.mk v ∈ N → TrieMem N (trieSet fuel t idx v)
  | 0, _, _, _, ht, _ => ht
  | _ + 1, .empty, 0, _, _, hv => ⟨hv, trivial, trivial⟩
  | fuel + 1, .empty, n + 1, v, _, hv => by
      simp only [trieSet]
      have h1 : FreeGroup.mk ([] : LW) ∈ N := N.one_mem
      split_ifs
      · exact ⟨h1, trieSet_mem fuel .empty (n / 2) v trivial hv, trivial⟩
      · exact ⟨h1, trivial, trieSet_mem fuel .empty (n / 2) v trivial hv⟩
  | _ + 1, .node _ l r, 0, _, ⟨_, hl, hr⟩, hv => ⟨hv, hl, hr⟩
  | fuel + 1, .node u l r, n + 1, v, ⟨hu, hl, hr⟩, hv => by
      simp only [trieSet]
      split_ifs
      · exact ⟨hu, trieSet_mem fuel l (n / 2) v hl hv, hr⟩
      · exact ⟨hu, hl, trieSet_mem fuel r (n / 2) v hr hv⟩

abbrev trieDepth : Nat := 12

inductive NCStep where
  | inv : Nat → NCStep
  | mul : Nat → Nat → NCStep
  | conj : LW → Bool → Bool → NCStep

def evalNCStep (p : LW × LW) (t : WordTrie) : NCStep → LW
  | .inv a => invT (trieGet trieDepth t a)
  | .mul a b => mulT (trieGet trieDepth t a) (trieGet trieDepth t b)
  | .conj cw useRel1 posSgn =>
      let base := if useRel1 then p.2 else p.1
      let signed := if posSgn then base else invT base
      mulT (mulT cw signed) (invT cw)

theorem evalNCStep_mem (p : LW × LW) (t : WordTrie)
    (ht : TrieMem (Subgroup.normalClosure (Set.range (toRel p))) t) (st : NCStep) :
    FreeGroup.mk (evalNCStep p t st) ∈ Subgroup.normalClosure (Set.range (toRel p)) := by
  let N := Subgroup.normalClosure (Set.range (toRel p))
  cases st with
  | inv a =>
      simp only [evalNCStep, mk_invT]
      exact N.inv_mem (trieGet_mem trieDepth t a ht)
  | mul a b =>
      simp only [evalNCStep, mk_mulT]
      exact N.mul_mem (trieGet_mem trieDepth t a ht) (trieGet_mem trieDepth t b ht)
  | conj cw useRel1 posSgn =>
      have hbase : FreeGroup.mk (if useRel1 then p.2 else p.1) ∈ N := by
        cases useRel1
        · exact Subgroup.subset_normalClosure ⟨0, rfl⟩
        · exact Subgroup.subset_normalClosure ⟨1, rfl⟩
      have hsigned : FreeGroup.mk (if posSgn then (if useRel1 then p.2 else p.1)
          else invT (if useRel1 then p.2 else p.1)) ∈ N := by
        cases posSgn
        · simp only [Bool.false_eq_true, ↓reduceIte, mk_invT]
          exact N.inv_mem hbase
        · simp only [↓reduceIte]
          exact hbase
      simp only [evalNCStep, mk_mulT, mk_invT]
      exact Subgroup.normalClosure_normal.conj_mem _ hsigned (FreeGroup.mk cw)

def runNCDagAux (p : LW × LW) : WordTrie → Nat → List NCStep → WordTrie
  | t, _, [] => t
  | t, cur, st :: rest =>
      runNCDagAux p (trieSet trieDepth t cur (evalNCStep p t st)) (cur + 1) rest

theorem runNCDagAux_mem (p : LW × LW) (steps : List NCStep) :
    ∀ (t : WordTrie) (cur : Nat),
      TrieMem (Subgroup.normalClosure (Set.range (toRel p))) t →
      TrieMem (Subgroup.normalClosure (Set.range (toRel p))) (runNCDagAux p t cur steps) := by
  induction steps with
  | nil => intro _ _ ht; exact ht
  | cons st rest ih =>
      intro t cur ht
      exact ih (trieSet trieDepth t cur (evalNCStep p t st)) (cur + 1)
        (trieSet_mem trieDepth t cur (evalNCStep p t st) ht (evalNCStep_mem p t ht st))

def initNCTrie (p : LW × LW) : WordTrie :=
  trieSet trieDepth (trieSet trieDepth (trieSet trieDepth .empty 0 []) 1 p.1) 2 p.2

theorem initNCTrie_mem (p : LW × LW) :
    TrieMem (Subgroup.normalClosure (Set.range (toRel p))) (initNCTrie p) := by
  let N := Subgroup.normalClosure (Set.range (toRel p))
  have h0 : FreeGroup.mk ([] : LW) ∈ N := N.one_mem
  have h1 : FreeGroup.mk p.1 ∈ N := Subgroup.subset_normalClosure ⟨0, rfl⟩
  have h2 : FreeGroup.mk p.2 ∈ N := Subgroup.subset_normalClosure ⟨1, rfl⟩
  exact trieSet_mem trieDepth _ 2 p.2
    (trieSet_mem trieDepth _ 1 p.1 (trieSet_mem trieDepth .empty 0 [] trivial h0) h1) h2

def checkNCDagT (p : LW × LW) (steps : List NCStep) (ix iy : Nat) : Bool :=
  let finalTrie := runNCDagAux p (initNCTrie p) 3 steps
  decide (trieGet trieDepth finalTrie ix = [(0, true)] ∧ trieGet trieDepth finalTrie iy = [(1, true)])

theorem word_mem_of_gens_mem {N : Subgroup (Word 2)}
    (hx : FreeGroup.mk [(0, true)] ∈ N) (hy : FreeGroup.mk [(1, true)] ∈ N)
    (w : Word 2) : w ∈ N := by
  refine Quot.ind (fun L => ?_) w
  change FreeGroup.mk L ∈ N
  induction L with
  | nil => exact N.one_mem
  | cons g gs ih =>
      have hcons : FreeGroup.mk (g :: gs) = FreeGroup.mk [g] * FreeGroup.mk gs := by
        rw [FreeGroup.mul_mk]; rfl
      rw [hcons]
      refine N.mul_mem ?_ ih
      obtain ⟨i, b⟩ := g
      fin_cases i <;> cases b
      · change FreeGroup.mk [((0 : Fin 2), false)] ∈ N
        have hinv : FreeGroup.mk [((0 : Fin 2), false)] = (FreeGroup.mk [(0, true)])⁻¹ := rfl
        rw [hinv]; exact N.inv_mem hx
      · exact hx
      · change FreeGroup.mk [((1 : Fin 2), false)] ∈ N
        have hinv : FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.mk [(1, true)])⁻¹ := rfl
        rw [hinv]; exact N.inv_mem hy
      · exact hy

theorem presentsTrivialGroup_of_checkNCDagT {p : LW × LW} {steps : List NCStep} {ix iy : Nat}
    (h : checkNCDagT p steps ix iy = true) :
    PresentsTrivialGroup (toRel p) := by
  suffices hN : Subgroup.normalClosure (Set.range (toRel p)) = ⊤ by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := PresentedGroup.mk_surjective _ a
    obtain ⟨b, rfl⟩ := PresentedGroup.mk_surjective _ b
    apply eq_of_inv_mul_eq_one
    rw [← map_inv, ← map_mul, PresentedGroup.mk_eq_one_iff, hN]
    exact Subgroup.mem_top _
  apply eq_top_iff.mpr
  unfold checkNCDagT at h
  simp only [decide_eq_true_eq] at h
  obtain ⟨hx_eq, hy_eq⟩ := h
  have hmem := runNCDagAux_mem p steps (initNCTrie p) 3 (initNCTrie_mem p)
  let finalTrie := runNCDagAux p (initNCTrie p) 3 steps
  have hx : FreeGroup.mk [(0, true)] ∈ Subgroup.normalClosure (Set.range (toRel p)) := by
    rw [← hx_eq]; exact trieGet_mem trieDepth finalTrie ix hmem
  have hy : FreeGroup.mk [(1, true)] ∈ Subgroup.normalClosure (Set.range (toRel p)) := by
    rw [← hy_eq]; exact trieGet_mem trieDepth finalTrie iy hmem
  intro w _
  exact word_mem_of_gens_mem hx hy w

private def dag_YYXXyx_YYYYYXyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false), (1, false)] false true, .inv 6, .conj [(1, false), (1, false)] true true,
     .mul 8 7, .conj [(1, false), (1, false), (0, false)] false true, .mul 10 5, .mul 8 11, .inv 12, .conj [(1, false), (1, false), (0, false)] true true,
     .mul 14 5, .mul 8 15, .inv 16, .conj [(1, false), (1, false), (0, false), (0, false)] false true, .mul 4 18, .inv 19,
     .mul 5 17, .conj [(1, false), (1, false), (0, false), (0, false)] true true, .mul 22 20, .inv 21, .mul 24 23, .inv 25,
     .conj [(1, false), (1, false), (0, false), (0, false), (1, true)] false true, .mul 4 27, .inv 28, .conj [(1, false), (1, false), (0, false), (0, false), (1, true)] true true, .mul 30 29, .mul 24 31,
     .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 33, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 35 34, .inv 36, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 38 17, .inv 39, .mul 40 40, .mul 40 41, .mul 41 9, .mul 40 43,
     .mul 40 44, .inv 42, .mul 46 45, .inv 47, .mul 13 46, .mul 46 16,
     .inv 44, .mul 51 43, .mul 7 52, .inv 53, .mul 5 49, .mul 33 51,
     .mul 53 48, .inv 56, .mul 33 54, .mul 58 59, .inv 60, .inv 59,
     .mul 62 37, .inv 63, .mul 57 12, .mul 19 65, .mul 57 50, .inv 67,
     .mul 57 46, .mul 4 69, .mul 55 32, .inv 66, .mul 72 19, .inv 71,
     .mul 74 67, .mul 53 61, .inv 76, .mul 64 60, .inv 78, .mul 79 77,
     .mul 72 26, .mul 67 81, .inv 82, .inv 75, .mul 84 70, .mul 66 85,
     .inv 86, .mul 70 87, .inv 88, .mul 86 83, .inv 90, .mul 4 91,
     .mul 89 92, .inv 93, .mul 75 88, .inv 95, .mul 96 28, .mul 66 97,
     .mul 93 98, .mul 88 99, .inv 100, .mul 101 73, .mul 3 102, .inv 103,
     .mul 4 104, .mul 101 105, .mul 68 106, .mul 94 107, .inv 108, .mul 109 107]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXXyx_YYYYYXyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (0, false), (1, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXXyx_YYYYYXyyyyx) (ix := 110) (iy := 80)
    (of_decide_eq_true rfl)

private def dag_YYXXYx_YYYYYXyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .inv 6, .conj [(1, false), (1, false)] false true,
     .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (0, false)] false true, .mul 9 10, .conj [(1, false), (1, false), (0, false)] true true, .mul 12 5, .mul 9 13,
     .conj [(1, false), (1, false), (0, false), (0, false)] false true, .mul 4 15, .inv 16, .conj [(1, false), (1, false), (0, false), (0, false)] true true, .mul 18 17, .mul 4 19,
     .inv 20, .conj [(1, false), (1, false), (0, false), (0, false), (1, false)] false true, .mul 4 22, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 24, .conj [(1, false), (1, false), (1, false), (1, false)] true true,
     .inv 26, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 28, .mul 14 29, .mul 30 30, .mul 29 31,
     .mul 30 31, .mul 33 9, .mul 30 34, .inv 35, .mul 36 28, .inv 37,
     .mul 36 34, .mul 8 39, .mul 37 32, .mul 16 41, .mul 11 37, .inv 40,
     .mul 44 8, .mul 6 36, .mul 42 43, .inv 47, .mul 48 16, .inv 49,
     .mul 48 21, .inv 51, .mul 52 38, .mul 23 37, .mul 44 25, .inv 55,
     .mul 44 27, .mul 46 56, .inv 58, .inv 53, .mul 35 40, .mul 4 60,
     .inv 62, .mul 54 63, .inv 64, .mul 47 65, .inv 66, .mul 57 61,
     .mul 36 68, .mul 69 59, .inv 70, .mul 7 71, .mul 69 72, .mul 1 73,
     .inv 74, .mul 62 38, .mul 50 76, .inv 77, .mul 67 48, .mul 50 79,
     .mul 4 78, .mul 80 81, .mul 45 82, .inv 83, .mul 78 84, .mul 75 85,
     .inv 86, .mul 83 87, .mul 85 88, .inv 89, .mul 90 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXXYx_YYYYYXyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (0, false), (1, false), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXXYx_YYYYYXyyyyx) (ix := 91) (iy := 69)
    (of_decide_eq_true rfl)

private def dag_YYxyXX_YYYYYYXyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false), (1, false), (0, true)] true true, .inv 4, .conj [(1, false), (1, false), (0, true), (1, true)] true true, .conj [(1, false), (1, false), (0, true), (1, true), (0, false)] true true, .mul 7 1,
     .mul 6 8, .conj [(1, false), (1, false), (1, false)] false true, .mul 9 10, .inv 11, .mul 5 11, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .inv 13, .mul 15 14, .inv 16, .mul 17 12, .mul 9 18, .inv 19,
     .mul 20 9, .mul 19 19, .mul 19 22, .mul 19 23, .mul 24 6, .mul 19 25,
     .inv 26, .mul 27 21, .mul 3 28, .inv 29, .mul 29 17, .mul 2 31,
     .inv 32, .mul 33 2, .mul 29 33, .mul 35 30, .mul 31 36, .inv 37,
     .mul 30 37, .inv 39, .mul 40 38, .mul 41 34]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxyXX_YYYYYYXyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (1, true), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxyXX_YYYYYYXyyyyyx) (ix := 42) (iy := 37)
    (of_decide_eq_true rfl)

private def dag_YYxxYX_YYYYYYXyyyyyx : List NCStep :=
    [.conj [(1, false)] false true, .conj [(1, false)] true true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (0, true), (0, true)] true true,
     .inv 8, .conj [(1, false), (1, false), (0, true), (0, true), (1, false)] true true, .mul 10 1, .inv 11, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 13,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 15 12, .mul 7 16, .inv 17, .mul 9 18, .mul 19 7,
     .mul 19 20, .mul 19 21, .mul 19 22, .mul 19 23, .mul 19 24, .inv 25,
     .mul 5 19, .mul 6 25, .inv 27, .inv 28, .mul 3 25, .mul 4 25,
     .mul 26 29, .mul 29 14, .inv 34, .mul 31 35, .inv 36, .mul 4 37,
     .inv 32, .mul 39 38, .inv 33, .mul 41 30, .mul 26 42, .mul 26 26,
     .inv 43, .mul 45 44, .mul 40 3, .inv 46, .mul 41 32, .mul 26 49,
     .mul 50 26, .mul 29 51, .mul 50 47, .mul 26 53, .mul 48 26, .mul 29 55,
     .mul 56 56, .inv 57, .mul 56 29, .mul 58 52, .mul 54 52, .inv 61,
     .mul 62 26, .mul 1 63, .inv 64, .inv 60, .mul 66 65, .mul 56 67,
     .inv 68, .mul 65 69, .mul 59 70, .mul 56 71, .mul 2 72, .inv 73,
     .mul 74 2]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxxYX_YYYYYYXyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (0, true), (1, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxxYX_YYYYYYXyyyyyx) (ix := 75) (iy := 56)
    (of_decide_eq_true rfl)

private def dag_YYXXYx_YYYYYYXyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (0, false)] false true,
     .mul 7 8, .conj [(1, false), (1, false), (0, false)] true true, .mul 10 5, .mul 7 11, .conj [(1, false), (1, false), (0, false), (0, false)] false true, .mul 4 13,
     .inv 14, .conj [(1, false), (1, false), (0, false), (0, false)] true true, .mul 16 15, .mul 4 17, .inv 18, .conj [(1, false), (1, false), (0, false), (0, false), (1, false)] false true,
     .mul 4 20, .inv 21, .conj [(1, false), (1, false), (0, false), (0, false), (1, false)] true true, .mul 23 22, .mul 4 24, .inv 25,
     .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 27, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .inv 29, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 31,
     .mul 12 32, .mul 33 33, .mul 33 34, .mul 32 35, .mul 33 35, .mul 37 7,
     .mul 33 38, .inv 39, .mul 40 31, .inv 41, .mul 40 38, .mul 6 43,
     .mul 41 36, .mul 14 45, .mul 9 41, .inv 44, .mul 46 47, .inv 49,
     .mul 50 19, .inv 51, .mul 52 42, .mul 21 41, .mul 4 41, .mul 48 28,
     .inv 56, .mul 48 30, .inv 58, .inv 53, .mul 54 57, .inv 61,
     .mul 62 26, .mul 39 44, .mul 4 60, .inv 65, .inv 64, .mul 56 66,
     .mul 39 68, .inv 69, .mul 67 59, .inv 71, .mul 70 72, .inv 73,
     .mul 1 74, .inv 75, .mul 74 4, .mul 39 77, .mul 71 78, .inv 79,
     .mul 71 63, .inv 81, .mul 76 80, .inv 83, .mul 55 82, .mul 84 85,
     .mul 79 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXXYx_YYYYYYXyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (0, false), (1, false), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXXYx_YYYYYYXyyyyyx) (ix := 87) (iy := 86)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YXXXyxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false)] true true, .inv 7,
     .conj [(1, false), (1, false)] false true, .inv 9, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false)] false true, .inv 12, .conj [(1, false), (1, false), (1, false)] true true,
     .inv 14, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 16 15, .mul 12 17, .inv 18, .conj [(1, false), (1, false), (1, false), (0, false)] true true,
     .mul 12 20, .inv 21, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 12 23, .inv 24, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] true true,
     .mul 26 25, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 28 5, .mul 12 29, .inv 30, .conj [(1, false), (0, false)] false true,
     .mul 32 8, .mul 6 33, .inv 34, .conj [(1, false), (0, false)] true true, .mul 36 31, .mul 6 37,
     .mul 8 35, .conj [(1, false), (0, false), (0, false)] false true, .mul 40 31, .inv 39, .mul 42 41, .inv 43,
     .conj [(1, false), (0, false), (0, false)] true true, .mul 7 45, .inv 46, .mul 31 44, .conj [(1, false), (0, false), (0, false), (0, false)] false true, .mul 49 47,
     .inv 48, .mul 51 50, .inv 52, .conj [(1, false), (0, false), (0, false), (0, false)] true true, .mul 54 47, .mul 30 55,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 57 38, .inv 58, .mul 59 14, .inv 60, .mul 59 19,
     .inv 62, .mul 60 11, .mul 60 22, .inv 65, .mul 10 65, .conj [(1, false), (1, false), (0, false)] false true,
     .inv 67, .mul 69 68, .inv 70, .mul 64 71, .mul 72 56, .mul 66 72,
     .inv 74, .mul 73 46, .mul 61 76, .inv 77, .mul 58 73, .mul 73 53,
     .mul 63 80, .mul 74 74, .inv 82, .mul 75 83, .inv 84, .mul 85 66,
     .mul 13 86, .inv 87, .mul 77 4, .mul 87 60, .mul 60 90, .mul 87 91,
     .mul 87 64, .inv 93, .mul 79 94, .mul 87 81, .inv 89, .mul 97 93,
     .inv 95, .mul 99 88, .mul 24 100, .mul 78 96, .mul 88 102, .mul 98 87,
     .inv 104, .mul 27 101, .mul 92 106, .mul 100 107, .mul 101 88, .mul 108 88,
     .mul 24 110, .inv 109, .mul 112 111, .mul 105 108, .mul 103 114, .inv 110,
     .mul 116 115]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YXXXyxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (0, false), (0, false), (0, false), (1, true), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YXXXyxx) (ix := 113) (iy := 117)
    (of_decide_eq_true rfl)

private def dag_YYXYYxx_YYYYYYXyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (0, false)] false true, .mul 9 6, .conj [(1, false), (1, false), (0, false), (1, false), (1, false)] false true, .mul 7 11, .inv 12, .conj [(1, false), (1, false), (0, false), (1, false), (1, false)] true true,
     .mul 7 14, .inv 15, .conj [(1, false), (1, false), (0, false), (1, false), (1, false), (0, true)] false true, .mul 4 17, .conj [(1, false), (1, false), (0, false), (1, false), (1, false), (0, true)] true true, .mul 19 8,
     .mul 4 20, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 21 23, .inv 24, .mul 24 24,
     .inv 26, .mul 27 22, .inv 28, .mul 27 25, .inv 30, .mul 23 31,
     .mul 31 24, .mul 33 4, .mul 24 34, .mul 10 29, .mul 32 18, .inv 35,
     .mul 3 38, .inv 39, .inv 36, .mul 41 16, .inv 42, .mul 7 39,
     .inv 44, .mul 43 40, .inv 46, .mul 37 36, .mul 44 48, .inv 49,
     .mul 36 50, .inv 51, .mul 52 13, .inv 53, .mul 47 45, .mul 7 55,
     .mul 49 56, .inv 57, .mul 49 58, .mul 49 7, .mul 49 60, .inv 60,
     .mul 62 61, .mul 61 63, .mul 59 64, .mul 54 65, .mul 65 63, .mul 64 63,
     .inv 67, .mul 69 68, .inv 70, .mul 67 71, .mul 66 71, .inv 72,
     .mul 74 73, .mul 63 71, .mul 63 76, .inv 77, .mul 78 76, .mul 75 75,
     .mul 78 80]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXYYxx_YYYYYYXyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXYYxx_YYYYYYXyyyyyx) (ix := 81) (iy := 79)
    (of_decide_eq_true rfl)

private def dag_YYXYxx_YYYYYYYXyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (0, false)] true true, .mul 9 6, .mul 7 10, .inv 11, .conj [(1, false), (1, false), (0, false), (1, false)] false true, .mul 7 13,
     .inv 14, .conj [(1, false), (1, false), (0, false), (1, false), (0, true)] false true, .mul 16 15, .mul 4 17, .conj [(1, false), (1, false), (0, false), (1, false), (0, true)] true true, .mul 19 8,
     .mul 4 20, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 23 12, .inv 24, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .inv 26, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 28, .mul 22 26, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 30,
     .mul 32 31, .inv 33, .mul 34 27, .inv 35, .mul 34 29, .mul 36 36,
     .mul 36 38, .mul 36 39, .mul 31 40, .mul 36 40, .mul 41 18, .mul 42 4,
     .mul 36 44, .inv 45, .mul 3 46, .mul 46 44, .mul 14 47, .mul 43 49,
     .mul 47 50, .mul 51 25, .mul 48 52, .inv 53, .mul 37 54, .mul 53 55,
     .mul 48 56, .inv 57, .mul 58 1, .mul 58 59, .inv 59, .mul 61 60,
     .inv 62, .mul 48 59, .mul 61 64]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXYxx_YYYYYYYXyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXYxx_YYYYYYYXyyyyyyx) (ix := 63) (iy := 65)
    (of_decide_eq_true rfl)

private def dag_YYYXyxx_YYYYYYYXyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 7 9, .inv 10, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 12 11, .mul 7 13,
     .inv 14, .mul 11 15, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] false true, .mul 17 16, .mul 4 18, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] true true,
     .mul 20 8, .mul 4 21, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .inv 24, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 22 26, .mul 27 23, .mul 27 27, .mul 28 25, .mul 27 29, .mul 31 19,
     .mul 26 32, .mul 27 31, .mul 33 14, .mul 27 34, .mul 35 10, .mul 36 4,
     .mul 27 38, .inv 39, .mul 3 40, .inv 41, .mul 41 28, .inv 43,
     .mul 5 41, .inv 45, .mul 7 41, .mul 47 33, .mul 43 41, .mul 41 30,
     .inv 50, .mul 49 51, .mul 42 52, .mul 48 46, .inv 53, .mul 53 53,
     .inv 56, .mul 57 42, .mul 55 58, .inv 54, .mul 60 37, .mul 6 61,
     .inv 62, .mul 42 63, .mul 60 64, .inv 59, .inv 65, .mul 1 67,
     .mul 66 44, .mul 1 69, .inv 68, .mul 71 70, .mul 63 72, .inv 73,
     .mul 74 70]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyxx_YYYYYYYXyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyxx_YYYYYYYXyyyyyyx) (ix := 75) (iy := 55)
    (of_decide_eq_true rfl)

private def dag_YYxxyX_YYYYYYYXyyyyyyx : List NCStep :=
    [.conj [(1, false)] true true, .conj [(1, false), (1, false)] false true, .inv 4, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (0, true)] false true, .mul 4 7,
     .conj [(1, false), (1, false), (0, true)] true true, .mul 4 9, .conj [(1, false), (1, false), (0, true), (0, true)] true true, .mul 11 5, .mul 8 12, .inv 13,
     .conj [(1, false), (1, false), (0, true), (0, true), (1, true)] false true, .mul 8 15, .conj [(1, false), (1, false), (0, true), (0, true), (1, true)] true true, .mul 17 1, .mul 8 18, .inv 19,
     .conj [(1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .mul 19 22, .inv 23, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 25 20,
     .mul 10 26, .inv 27, .mul 14 28, .mul 29 10, .mul 29 14, .mul 29 30,
     .mul 29 31, .mul 29 32, .mul 29 33, .mul 29 34, .mul 29 35, .mul 29 36,
     .mul 29 38, .mul 5 29, .inv 40, .inv 39, .mul 42 41, .inv 43,
     .mul 6 40, .mul 40 24, .mul 40 29, .inv 45, .mul 21 46, .mul 47 37,
     .inv 50, .mul 3 44, .mul 21 44, .mul 49 51, .inv 54, .mul 55 53,
     .inv 56, .mul 44 48, .mul 55 21, .mul 16 59, .inv 60, .mul 61 16,
     .mul 43 39, .mul 58 57, .mul 63 52, .inv 64, .mul 66 65, .inv 67,
     .mul 66 41, .mul 62 69, .mul 66 70, .inv 71, .inv 70, .mul 73 72,
     .inv 74, .mul 64 75, .mul 75 76, .mul 68 77, .inv 78, .mul 43 79,
     .mul 80 2]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxxyX_YYYYYYYXyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (0, true), (1, true), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxxyX_YYYYYYYXyyyyyyx) (ix := 81) (iy := 73)
    (of_decide_eq_true rfl)

private def dag_YYxxYX_YYYYYYYXyyyyyyx : List NCStep :=
    [.conj [(1, false)] false true, .conj [(1, false)] true true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (0, true), (0, true)] true true,
     .inv 8, .conj [(1, false), (1, false), (0, true), (0, true), (1, false)] false true, .conj [(1, false), (1, false), (0, true), (0, true), (1, false)] true true, .mul 11 1, .inv 12, .conj [(1, false), (1, false), (1, false), (1, false)] false true,
     .mul 12 14, .inv 15, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 17 13, .mul 7 18, .inv 19,
     .mul 9 20, .mul 21 7, .mul 21 9, .mul 21 22, .mul 21 23, .mul 21 24,
     .mul 21 25, .mul 21 26, .mul 21 27, .mul 21 28, .mul 21 30, .mul 21 21,
     .mul 21 31, .inv 33, .mul 5 21, .mul 32 29, .mul 6 33, .inv 35,
     .mul 10 36, .inv 39, .inv 37, .mul 3 33, .mul 4 33, .mul 34 38,
     .mul 16 40, .mul 38 45, .inv 43, .inv 44, .mul 48 41, .mul 46 10,
     .mul 34 50, .mul 33 33, .mul 33 49, .inv 51, .mul 54 47, .mul 2 46,
     .mul 2 52, .inv 55, .mul 56 55, .inv 59, .mul 48 60, .mul 1 61,
     .mul 34 48, .mul 62 2, .mul 50 64, .mul 62 57, .mul 63 58, .inv 67,
     .mul 68 53, .inv 69, .inv 65, .mul 34 71, .mul 51 66, .mul 68 72,
     .inv 74, .mul 34 75, .mul 73 76, .inv 77, .mul 70 78, .mul 34 67,
     .inv 79, .mul 81 80, .mul 1 82, .mul 77 83, .inv 84, .mul 65 78,
     .mul 72 85, .mul 42 87, .inv 86, .mul 89 88]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxxYX_YYYYYYYXyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (0, true), (1, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxxYX_YYYYYYYXyyyyyyx) (ix := 90) (iy := 71)
    (of_decide_eq_true rfl)

private def dag_YYXyxx_YYYYYYYXyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] true true, .inv 5, .conj [(1, false), (1, false), (0, false), (1, true), (0, true)] true true, .mul 7 6,
     .mul 4 8, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 11, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 9 13,
     .mul 14 10, .mul 14 14, .mul 15 12, .mul 14 16, .mul 14 18, .mul 14 19,
     .mul 20 4, .mul 14 21, .inv 22, .mul 3 23, .inv 24, .mul 24 15,
     .inv 26, .mul 26 24, .inv 28, .mul 17 29, .mul 24 30, .inv 31,
     .mul 25 32, .mul 32 33, .inv 33, .mul 34 27, .mul 1 36, .inv 37,
     .mul 38 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXyxx_YYYYYYYXyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXyxx_YYYYYYYXyyyyyyx) (ix := 39) (iy := 35)
    (of_decide_eq_true rfl)

private def dag_YYYXXYx_YYYYYYYXyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (0, false)] false true,
     .mul 7 8, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 10 5, .mul 7 11, .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] false true, .mul 4 13,
     .inv 14, .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] true true, .mul 16 15, .mul 4 17, .inv 18, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 23, .mul 12 24, .mul 25 25,
     .mul 25 26, .mul 24 27, .mul 25 27, .mul 25 29, .mul 30 7, .mul 25 31,
     .inv 32, .mul 33 23, .inv 34, .mul 33 31, .mul 6 36, .mul 34 28,
     .mul 14 38, .mul 9 34, .inv 37, .mul 39 40, .inv 42, .mul 43 14,
     .inv 44, .mul 43 19, .inv 46, .mul 47 35, .mul 41 22, .inv 48,
     .mul 41 33, .mul 4 50, .mul 33 49, .inv 53, .mul 51 54, .inv 55,
     .mul 32 56, .mul 52 56, .inv 57, .mul 59 37, .mul 1 60, .mul 59 55,
     .mul 55 55, .mul 35 61, .mul 52 64, .mul 45 65, .mul 58 20, .mul 34 67,
     .inv 66, .mul 69 68, .inv 70, .inv 63, .mul 72 56, .inv 73,
     .mul 71 74, .mul 62 75, .inv 76]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXXYx_YYYYYYYXyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (0, false), (1, false), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXXYx_YYYYYYYXyyyyyyx) (ix := 77) (iy := 56)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YYYYXXyxxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .inv 6, .conj [(1, false)] true true,
     .mul 8 7, .conj [(1, false), (1, false)] false true, .inv 10, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .inv 13,
     .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 15 14, .mul 12 16, .inv 17, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 12 19,
     .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 21 5, .mul 12 22, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 24 5, .mul 12 25,
     .inv 26, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 28, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 28 30, .inv 31,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] false true, .mul 33 27, .mul 31 34, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, true)] false true, .mul 36 32, .mul 23 37,
     .inv 38, .conj [(1, true)] false true, .mul 10 40, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 28 42, .mul 29 35,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .inv 44, .mul 46 45, .inv 47, .mul 43 48, .inv 49,
     .mul 9 48, .inv 51, .mul 31 48, .mul 48 28, .inv 53, .mul 55 39,
     .inv 54, .mul 55 35, .inv 58, .mul 57 27, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 61 48,
     .inv 60, .mul 63 62, .mul 52 52, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 66 65, .mul 64 67,
     .inv 68, .mul 48 69, .mul 69 59, .mul 64 71, .mul 7 70, .mul 69 26,
     .inv 74, .mul 69 72, .mul 73 47, .mul 73 50, .inv 78, .mul 76 55,
     .mul 11 80, .inv 81, .inv 77, .mul 1 73, .inv 84, .mul 73 12,
     .mul 10 73, .mul 69 20, .mul 53 82, .mul 81 89, .inv 90, .mul 41 86,
     .mul 67 92, .mul 75 93, .inv 86, .mul 79 91, .inv 96, .mul 97 13,
     .mul 83 98, .mul 97 18, .inv 100, .mul 87 101, .mul 67 102, .mul 78 47,
     .inv 88, .mul 105 104, .inv 106, .mul 82 91, .mul 56 85, .inv 108,
     .mul 110 109, .mul 83 111, .inv 99, .mul 113 112, .inv 114, .mul 107 115,
     .mul 47 116, .mul 110 117, .inv 118, .mul 6 90, .mul 94 119, .inv 121,
     .mul 122 54, .mul 95 123, .mul 99 119, .inv 125, .mul 83 112, .mul 126 127,
     .mul 1 128, .mul 118 129, .inv 130, .mul 103 131, .mul 120 131, .mul 47 133,
     .inv 132, .mul 135 134]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YYYYXXyxxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, true), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YYYYXXyxxx) (ix := 136) (iy := 124)
    (of_decide_eq_true rfl)

private def dag_YYXYYxx_YYYYYYYXyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (0, false)] false true, .mul 9 6, .conj [(1, false), (1, false), (0, false), (1, false), (1, false), (0, true)] false true, .mul 4 11, .conj [(1, false), (1, false), (0, false), (1, false), (1, false), (0, true)] true true, .mul 13 8,
     .mul 4 14, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 18, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 15 20, .inv 21, .mul 21 21, .inv 23, .mul 24 17, .mul 24 22,
     .inv 26, .mul 27 21, .mul 20 28, .mul 21 28, .mul 25 16, .mul 25 19,
     .mul 30 4, .mul 21 33, .mul 29 12, .inv 34, .mul 3 36, .mul 37 25,
     .mul 7 37, .inv 38, .mul 39 35, .mul 37 31, .inv 42, .mul 37 41,
     .mul 44 10, .mul 38 37, .inv 46, .mul 32 47, .mul 37 48, .mul 45 5,
     .mul 43 50, .inv 49, .mul 52 51, .inv 51, .mul 53 40, .mul 1 55,
     .inv 56, .mul 57 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXYYxx_YYYYYYYXyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXYYxx_YYYYYYYXyyyyyyx) (ix := 58) (iy := 54)
    (of_decide_eq_true rfl)

private def dag_YYxxyX_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.conj [(1, false)] true true, .conj [(1, false), (1, false)] false true, .inv 4, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (0, true)] false true, .mul 4 7,
     .conj [(1, false), (1, false), (0, true)] true true, .mul 4 9, .conj [(1, false), (1, false), (0, true), (0, true)] true true, .mul 11 5, .mul 8 12, .inv 13,
     .conj [(1, false), (1, false), (0, true), (0, true), (1, true)] true true, .mul 15 1, .mul 8 16, .inv 17, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 19 18,
     .mul 10 20, .inv 21, .mul 14 22, .mul 23 10, .mul 23 24, .mul 23 25,
     .mul 23 26, .mul 23 27, .mul 23 28, .mul 23 29, .mul 5 23, .inv 31,
     .inv 30, .mul 33 32, .inv 34, .mul 6 31, .mul 3 35, .mul 36 34,
     .inv 38, .mul 34 30, .mul 40 37, .mul 41 34, .mul 31 42, .mul 39 34,
     .mul 31 44, .mul 45 45, .inv 46, .mul 45 31, .mul 47 43, .inv 49,
     .mul 45 50, .inv 51, .mul 48 52, .mul 45 53, .mul 2 54, .inv 55,
     .mul 56 2]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxxyX_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (0, true), (1, true), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxxyX_YYYYYYYYXyyyyyyyx) (ix := 57) (iy := 45)
    (of_decide_eq_true rfl)

private def dag_YYXyxx_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (0, false), (1, true)] false true, .mul 7 9, .inv 10, .conj [(1, false), (1, false), (0, false), (1, true)] true true, .mul 12 11, .mul 7 13,
     .inv 14, .mul 11 15, .conj [(1, false), (1, false), (0, false), (1, true), (0, true)] false true, .mul 17 16, .mul 4 18, .conj [(1, false), (1, false), (0, false), (1, true), (0, true)] true true,
     .mul 20 8, .mul 4 21, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 25,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 22 27, .mul 28 24, .mul 28 28, .mul 29 26, .mul 28 30,
     .mul 29 23, .mul 28 32, .mul 28 34, .mul 35 19, .mul 27 36, .mul 28 35,
     .mul 37 14, .mul 38 4, .mul 28 40, .mul 39 10, .inv 41, .mul 3 43,
     .inv 44, .mul 44 29, .inv 46, .mul 5 44, .inv 48, .mul 7 44,
     .mul 50 37, .mul 51 49, .mul 46 44, .inv 53, .mul 31 54, .mul 44 55,
     .inv 52, .mul 57 42, .mul 6 58, .inv 59, .mul 45 60, .mul 57 61,
     .mul 33 62, .inv 56, .mul 64 63, .mul 47 65, .mul 64 66, .mul 45 67,
     .mul 64 68, .inv 69, .mul 64 45, .mul 60 70, .inv 72, .mul 47 73,
     .mul 66 70, .inv 75, .mul 76 74, .inv 71, .mul 77 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXyxx_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXyxx_YYYYYYYYXyyyyyyyx) (ix := 79) (iy := 78)
    (of_decide_eq_true rfl)

private def dag_YYYxxYX_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (0, true)] true true,
     .conj [(1, false), (1, false), (1, false), (0, true), (0, true)] true true, .inv 9, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] true true, .mul 11 1, .inv 12, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .inv 14, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 16 13, .mul 8 17, .inv 18, .mul 10 19,
     .mul 20 8, .mul 20 21, .mul 20 22, .mul 20 23, .mul 20 24, .mul 20 25,
     .mul 20 26, .mul 20 27, .inv 28, .mul 6 20, .mul 7 28, .inv 30,
     .inv 31, .mul 4 28, .mul 5 28, .mul 29 32, .mul 32 15, .inv 37,
     .mul 34 38, .inv 39, .mul 5 40, .inv 35, .mul 42 41, .mul 3 28,
     .inv 36, .mul 45 33, .inv 46, .mul 47 29, .mul 43 4, .inv 48,
     .mul 45 35, .mul 29 51, .mul 52 29, .mul 32 53, .mul 52 49, .mul 29 55,
     .mul 50 29, .mul 32 57, .mul 58 58, .mul 58 32, .mul 56 54, .inv 61,
     .mul 62 29, .mul 3 63, .inv 64, .mul 3 59, .mul 65 66, .mul 60 67,
     .mul 58 68, .mul 29 69, .inv 66, .mul 71 44, .mul 72 67, .mul 58 73,
     .inv 74, .mul 70 75, .mul 29 54, .inv 76, .mul 78 77]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxxYX_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxxYX_YYYYYYYYXyyyyyyyx) (ix := 79) (iy := 58)
    (of_decide_eq_true rfl)

private def dag_YYxxyxx_YYYXyyxyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 2, .conj [(1, false)] false true, .inv 6, .conj [(1, false)] true true,
     .mul 8 7, .inv 9, .conj [(1, false), (1, false)] false true, .inv 11, .conj [(1, false), (1, false)] true true, .mul 13 12,
     .inv 14, .mul 12 15, .conj [(1, false), (1, false), (0, true)] false true, .mul 17 16, .conj [(1, false), (1, false), (0, true)] true true, .inv 19,
     .conj [(1, false), (1, false), (0, true), (0, true), (1, true), (0, true)] true true, .mul 21 18, .mul 4 22, .inv 23, .conj [(1, false), (1, false), (1, false)] true true, .mul 25 20,
     .inv 26, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .inv 28, .mul 20 27, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 31 29,
     .mul 25 32, .inv 33, .mul 29 34, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)] false true, .mul 36 35, .mul 24 37,
     .inv 38, .mul 5 29, .conj [(0, true)] false true, .mul 41 40, .inv 42, .mul 42 34,
     .mul 44 39, .mul 45 14, .conj [(0, true)] true true, .mul 47 7, .inv 46, .mul 49 48,
     .inv 50, .mul 9 51, .mul 52 11, .inv 53, .mul 52 15, .conj [(1, false), (1, false), (1, false), (0, true)] false true,
     .mul 56 30, .inv 57, .mul 10 55, .mul 59 38, .inv 60, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, true), (0, true)] true true,
     .mul 61 62, .inv 63, .mul 58 64, .mul 65 39, .mul 65 66, .inv 66,
     .mul 68 67, .inv 69, .mul 55 70, .inv 71, .mul 67 72, .inv 73,
     .mul 74 26, .mul 54 75, .mul 71 38, .mul 54 77, .mul 76 19, .inv 79,
     .mul 78 33, .mul 81 43, .mul 80 71, .inv 83, .mul 82 84, .mul 72 85,
     .inv 86, .mul 84 87]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxxyxx_YYYXyyxyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (0, true), (1, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxxyxx_YYYXyyxyx) (ix := 88) (iy := 71)
    (of_decide_eq_true rfl)

private def dag_YYYXXyx_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false), (1, false), (1, false)] false true, .inv 7,
     .conj [(1, false), (1, false), (1, false)] true true, .mul 9 8, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 11 5, .mul 9 12, .inv 13,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 15, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .mul 17 16, .inv 18, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 20 14, .inv 21, .mul 22 22, .mul 22 23, .mul 22 24, .mul 22 25,
     .mul 26 10, .mul 22 27, .inv 28, .mul 29 27, .mul 8 30, .inv 31,
     .mul 15 29, .inv 33, .mul 15 32, .mul 34 35, .inv 36, .inv 35,
     .mul 38 19, .inv 39, .mul 6 37, .mul 31 37, .inv 42, .mul 40 36,
     .inv 44, .mul 45 43, .inv 46, .mul 47 47, .inv 48, .mul 46 49,
     .mul 50 31, .mul 1 50, .mul 47 52, .inv 53, .mul 54 41, .inv 55,
     .mul 51 56]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXXyx_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXXyx_YYYYYYYYXyyyyyyyx) (ix := 57) (iy := 46)
    (of_decide_eq_true rfl)

private def dag_YYYXXYx_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true,
     .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 8 9, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 11 5, .mul 8 12, .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] false true,
     .mul 4 14, .inv 15, .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] true true, .mul 17 16, .mul 4 18, .inv 19,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 23, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 25,
     .mul 13 26, .mul 27 27, .mul 27 28, .mul 27 29, .mul 26 30, .mul 27 30,
     .mul 27 32, .mul 33 8, .mul 27 34, .inv 35, .mul 36 25, .inv 37,
     .mul 36 34, .mul 7 39, .mul 37 31, .mul 15 41, .mul 10 37, .inv 40,
     .mul 42 43, .inv 45, .mul 46 15, .mul 46 20, .inv 48, .mul 49 38,
     .mul 44 22, .mul 44 24, .mul 6 36, .inv 53, .inv 50, .mul 51 54,
     .mul 44 36, .inv 57, .mul 4 55, .inv 59, .inv 56, .mul 52 58,
     .mul 36 62, .inv 63, .mul 63 61, .mul 38 65, .mul 59 66, .mul 64 64,
     .mul 67 68, .mul 60 69, .inv 70, .mul 71 38, .inv 68, .inv 69,
     .mul 74 47, .inv 72, .mul 76 75, .mul 74 38, .mul 64 78, .mul 73 79,
     .inv 80, .mul 77 81, .mul 72 82]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXXYx_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (0, false), (1, false), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXXYx_YYYYYYYYXyyyyyyyx) (ix := 83) (iy := 63)
    (of_decide_eq_true rfl)

private def dag_YYXYxx_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (0, false)] true true, .mul 9 6, .mul 7 10, .inv 11, .conj [(1, false), (1, false), (0, false), (1, false)] false true, .mul 7 13,
     .inv 14, .conj [(1, false), (1, false), (0, false), (1, false), (0, true)] false true, .mul 16 15, .mul 4 17, .conj [(1, false), (1, false), (0, false), (1, false), (0, true)] true true, .mul 19 8,
     .mul 4 20, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 23 12, .inv 24, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 27, .mul 22 27, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 29, .mul 31 30,
     .inv 32, .mul 33 28, .inv 34, .mul 33 26, .mul 35 35, .mul 35 37,
     .mul 35 38, .mul 35 39, .mul 35 40, .mul 30 41, .mul 35 41, .mul 42 18,
     .mul 43 4, .mul 35 45, .inv 46, .mul 3 47, .mul 47 45, .mul 14 48,
     .mul 44 50, .mul 48 51, .inv 49, .mul 48 36, .inv 54, .mul 52 25,
     .inv 56, .mul 48 57, .inv 58, .mul 53 59, .inv 60, .mul 49 59,
     .inv 62, .mul 53 60, .mul 63 64, .inv 65, .mul 66 55, .mul 61 64,
     .inv 68, .mul 5 67, .mul 68 70, .mul 54 71, .mul 67 72, .mul 70 68,
     .mul 5 73, .inv 74, .mul 76 75]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXYxx_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXYxx_YYYYYYYYYXyyyyyyyyx) (ix := 77) (iy := 69)
    (of_decide_eq_true rfl)

private def dag_YYYXYxx_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false)] false true, .conj [(1, false), (1, false), (1, false)] false true, .inv 6, .conj [(1, false), (1, false), (1, false)] true true,
     .inv 8, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 10 7, .mul 8 11, .inv 12, .conj [(1, false), (1, false), (1, false), (0, false), (1, false)] false true,
     .mul 8 14, .inv 15, .conj [(1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] false true, .mul 17 16, .mul 4 18, .conj [(1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] true true,
     .mul 20 9, .mul 4 21, .inv 22, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 24, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true,
     .mul 26 13, .mul 23 24, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 28, .mul 30 29, .inv 31,
     .mul 32 25, .inv 33, .mul 32 6, .mul 32 13, .inv 36, .mul 34 34,
     .mul 34 38, .mul 34 39, .mul 34 40, .mul 29 41, .mul 34 41, .mul 37 27,
     .inv 44, .mul 42 19, .mul 34 43, .mul 47 4, .mul 34 48, .inv 49,
     .mul 3 50, .inv 51, .mul 50 48, .mul 51 32, .mul 15 51, .mul 46 55,
     .mul 51 56, .inv 53, .inv 54, .mul 51 35, .inv 57, .mul 51 36,
     .inv 62, .mul 57 45, .mul 64 63, .mul 58 65, .inv 66, .mul 64 61,
     .mul 53 68, .mul 67 69, .inv 69, .mul 60 71, .inv 72, .mul 53 69,
     .mul 71 74, .mul 52 75, .inv 76, .mul 77 52, .mul 72 78, .mul 70 73,
     .inv 80, .mul 81 59, .mul 5 82, .mul 79 73, .mul 73 84, .inv 85,
     .mul 86 73, .mul 5 84, .inv 83, .mul 89 88]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXYxx_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXYxx_YYYYYYYYYXyyyyyyyyx) (ix := 90) (iy := 87)
    (of_decide_eq_true rfl)

private def dag_YYYYXyxx_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 6, .conj [(1, false), (1, false), (1, false), (1, false)] true true,
     .inv 8, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 10 7, .mul 8 11, .inv 12, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] true true,
     .mul 14 9, .mul 4 15, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 18, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true,
     .mul 20 13, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 16 22, .mul 23 17, .mul 23 23, .mul 24 19,
     .inv 26, .mul 23 25, .mul 23 28, .mul 23 29, .mul 23 30, .mul 23 31,
     .mul 32 4, .mul 23 33, .inv 34, .mul 3 35, .inv 36, .mul 35 33,
     .mul 36 24, .inv 38, .mul 8 36, .inv 41, .mul 39 36, .mul 36 26,
     .mul 43 27, .mul 1 45, .mul 37 43, .inv 47, .mul 44 48, .inv 49,
     .mul 46 21, .mul 40 51, .mul 50 50, .inv 53, .mul 54 37, .mul 49 55,
     .mul 52 42, .mul 3 57, .mul 58 8, .mul 56 59, .mul 49 6, .mul 49 61,
     .inv 60, .mul 56 49, .mul 63 64, .mul 62 65, .mul 5 53, .inv 66,
     .mul 68 67]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYYXyxx_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYYXyxx_YYYYYYYYYXyyyyyyyyx) (ix := 69) (iy := 49)
    (of_decide_eq_true rfl)

private def dag_YYYYXYxx_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 9 6, .mul 7 10, .inv 11, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, false)] false true, .mul 7 13,
     .inv 14, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] false true, .mul 16 15, .mul 4 17, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] true true, .mul 19 8,
     .mul 4 20, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 23, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true,
     .mul 26 12, .mul 22 23, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 28, .mul 30 29, .inv 31,
     .mul 32 24, .inv 33, .mul 25 31, .mul 34 34, .mul 34 36, .mul 34 37,
     .mul 29 38, .mul 34 38, .mul 39 18, .mul 34 40, .mul 34 42, .mul 43 4,
     .mul 34 44, .mul 35 27, .inv 46, .inv 45, .mul 3 48, .mul 48 44,
     .mul 49 32, .mul 14 49, .mul 41 52, .mul 49 53, .mul 54 47, .inv 55,
     .mul 49 56, .mul 51 57, .inv 58, .mul 58 1, .mul 50 59, .mul 58 61]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYYXYxx_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYYXYxx_YYYYYYYYYXyyyyyyyyx) (ix := 60) (iy := 62)
    (of_decide_eq_true rfl)

private def dag_YXXyxxx_YYYXyXyX : List NCStep :=
    [.inv 1, .conj [(1, false)] false true, .conj [(1, false)] true true, .inv 5, .conj [(1, false), (0, false)] false true, .conj [(1, false), (0, false)] true true,
     .inv 8, .inv 7, .conj [(1, false), (0, false), (0, false)] false true, .mul 11 10, .inv 12, .conj [(1, false), (0, false), (0, false)] true true,
     .conj [(1, false), (0, false), (0, false), (1, true)] false true, .mul 7 15, .inv 16, .conj [(1, false), (0, false), (0, false), (1, true)] true true, .conj [(1, false), (0, false), (0, false), (1, true), (0, true)] false true, .mul 19 17,
     .mul 18 20, .conj [(1, false), (0, false), (0, false), (1, true), (0, true)] true true, .mul 18 22, .mul 1 6, .conj [(1, false), (0, false), (0, false), (1, true), (0, true), (0, true)] true true, .mul 25 24,
     .mul 23 26, .conj [(1, false), (1, false)] true true, .mul 28 9, .inv 29, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true,
     .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 31 33, .mul 2 3, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, true)] false true, .mul 36 35, .mul 34 37,
     .inv 38, .mul 18 39, .inv 40, .mul 40 31, .conj [(1, true)] true true, .inv 43,
     .conj [(1, false), (1, false), (1, false), (1, false)] false true, .mul 45 41, .inv 46, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 40 48, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, true)] false true,
     .mul 50 5, .mul 49 51, .inv 52, .mul 53 23, .inv 54, .mul 53 47,
     .inv 56, .mul 30 57, .conj [(1, false), (0, false), (1, false)] true true, .inv 58, .mul 60 59, .inv 61,
     .mul 14 62, .mul 62 42, .mul 62 21, .mul 63 1, .mul 5 66, .mul 63 55,
     .mul 62 52, .inv 69, .mul 63 70, .inv 71, .mul 72 56, .mul 72 70,
     .mul 12 65, .inv 67, .mul 76 5, .mul 68 63, .mul 8 78, .inv 74,
     .mul 80 79, .mul 68 53, .mul 73 29, .inv 83, .inv 79, .mul 85 8,
     .mul 4 86, .mul 68 75, .mul 77 76, .inv 89, .inv 81, .mul 91 84,
     .inv 87, .mul 27 90, .mul 82 94, .inv 95, .mul 88 13, .mul 93 97,
     .inv 98, .mul 92 64, .mul 68 99, .inv 101, .mul 96 102, .inv 103,
     .mul 93 104, .mul 32 105, .inv 106, .mul 107 32, .mul 66 108, .inv 109,
     .mul 100 110, .mul 77 111, .inv 112, .mul 110 113, .mul 84 113, .inv 115,
     .mul 116 113, .mul 110 117, .mul 101 114, .inv 119, .mul 118 120, .inv 121,
     .mul 44 122, .mul 118 123]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YXXyxxx_YYYXyXyX :
    PresentsTrivialGroup (toRel ([(1, false), (0, false), (0, false), (1, true), (0, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, true), (0, false)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YXXyxxx_YYYXyXyX) (ix := 124) (iy := 117)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YYXyXyxxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .inv 2, .conj [(1, false)] false true, .inv 7,
     .conj [(1, false)] true true, .mul 9 8, .inv 10, .inv 9, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true,
     .inv 14, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .inv 17, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 19 18,
     .mul 16 20, .inv 21, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 16 23, .inv 24, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true,
     .mul 26 5, .mul 16 27, .inv 28, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 30 5, .mul 17 31,
     .inv 32, .conj [(1, false), (1, false), (0, false)] false true, .mul 34 15, .mul 13 35, .inv 36, .conj [(1, false), (1, false), (0, false)] true true,
     .mul 38 15, .mul 13 39, .conj [(1, false), (1, false), (0, false), (1, true)] false true, .mul 13 41, .inv 42, .conj [(1, false), (1, false), (0, false), (1, true), (0, false), (1, true)] false true,
     .mul 44 33, .mul 42 45, .inv 46, .conj [(1, false), (1, false), (0, false), (1, true), (0, false), (1, true), (0, true)] false true, .mul 48 43, .mul 28 49,
     .conj [(0, true)] false true, .inv 51, .mul 6 29, .conj [(0, true)] true true, .mul 54 53, .conj [(1, true)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 55 58, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 57 60, .inv 61,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 57 63, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 65 11, .mul 57 66, .inv 67,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 69 11, .mul 59 70, .inv 71, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, true)] false true, .mul 73 72,
     .mul 24 74, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, true), (0, true)] false true, .mul 76 25, .mul 67 77, .inv 78, .mul 12 68,
     .conj [(1, false), (0, true)] true true, .mul 81 80, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .mul 82 84, .inv 85,
     .mul 86 82, .mul 87 67, .mul 47 88, .inv 89, .mul 11 90, .inv 91,
     .mul 91 17, .mul 91 22, .mul 64 94, .mul 61 91, .inv 95, .mul 97 64,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 99 87, .mul 83 100, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 83 102, .inv 103,
     .mul 96 104, .mul 62 105, .mul 106 101, .mul 107 95, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, true)] false true, .inv 108,
     .mul 110 109, .inv 111, .mul 112 98, .mul 112 97, .mul 40 114, .inv 115,
     .inv 113, .mul 117 14, .mul 117 37, .mul 92 119, .inv 120, .inv 118,
     .mul 122 112, .mul 122 93, .inv 124, .mul 13 122, .mul 115 84, .mul 123 79,
     .mul 123 24, .inv 129, .mul 13 123, .inv 126, .mul 122 7, .mul 59 132,
     .mul 50 127, .mul 128 116, .inv 136, .inv 134, .inv 131, .mul 125 52,
     .inv 140, .mul 118 129, .inv 142, .mul 71 143, .mul 121 138, .mul 135 137,
     .inv 146, .mul 147 50, .mul 133 148, .inv 149, .mul 136 150, .inv 151,
     .mul 130 56, .inv 144, .mul 130 152, .inv 155, .mul 139 145, .inv 157,
     .mul 158 75, .inv 159, .mul 71 155, .mul 154 161, .inv 162, .mul 153 163,
     .mul 156 164, .inv 165, .mul 144 166, .inv 167, .mul 168 160, .inv 169]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YYXyXyxxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (1, false), (0, false), (1, true), (0, false), (1, true), (0, true), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YYXyXyxxx) (ix := 141) (iy := 170)
    (of_decide_eq_true rfl)

private def dag_xYxxYxxYXyXXy_YYxxyX : List NCStep :=
    [.inv 1, .mul 1 2, .conj [(0, true)] false true, .inv 5, .conj [(0, true)] true true, .conj [(0, true), (1, false)] false true,
     .mul 8 7, .inv 9, .conj [(0, true), (1, false)] true true, .inv 11, .conj [(0, true), (1, false), (0, true)] false true, .conj [(0, true), (1, false), (0, true)] true true,
     .inv 14, .conj [(0, true), (1, false), (0, true), (0, true)] true true, .inv 16, .conj [(0, true), (1, false), (0, true), (0, true), (1, false)] true true, .inv 18, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true)] true true,
     .inv 20, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true)] true true, .inv 22, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false)] false true, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false)] true true, .inv 25,
     .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false)] false true, .mul 24 27, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false)] true true, .mul 28 29, .inv 30, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false)] false true,
     .inv 32, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false)] true true, .mul 34 21, .mul 32 35, .inv 36, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false)] true true,
     .mul 38 33, .mul 39 36, .mul 40 19, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false), (1, false)] false true, .mul 42 41, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false), (1, false)] true true,
     .inv 44, .mul 4 7, .mul 46 10, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false), (1, false), (0, true)] false true, .mul 48 43, .inv 47,
     .mul 50 49, .mul 3 26, .conj [(0, false)] false true, .inv 52, .mul 54 53, .conj [(0, false)] true true,
     .mul 56 3, .mul 55 57, .inv 58, .conj [(1, true)] false true, .conj [(1, true)] true true, .mul 1 61,
     .inv 62, .mul 10 51, .mul 64 18, .mul 65 15, .conj [(0, true), (0, true), (1, false)] false true, .mul 67 66,
     .inv 68, .mul 5 23, .conj [(0, true), (0, true), (1, false), (0, true)] false true, .inv 70, .mul 72 71, .inv 73,
     .mul 69 74, .inv 75, .mul 75 31, .mul 76 12, .inv 78, .mul 4 75,
     .mul 75 6, .inv 81, .mul 75 13, .inv 83, .mul 75 37, .inv 85,
     .inv 80, .mul 14 87, .mul 83 83, .inv 88, .mul 90 69, .mul 87 45,
     .mul 43 92, .mul 87 93, .mul 87 43, .mul 17 95, .mul 58 91, .inv 97,
     .mul 75 94, .mul 98 55, .mul 60 100, .mul 94 90, .mul 99 39, .inv 101,
     .mul 104 60, .mul 102 77, .mul 102 75, .mul 103 32, .inv 107, .mul 109 108,
     .inv 110, .mul 76 103, .mul 76 106, .mul 75 110, .inv 114, .mul 112 86,
     .mul 75 116, .mul 115 117, .inv 118, .mul 109 114, .inv 120, .mul 121 25,
     .inv 122, .mul 123 115, .mul 75 124, .mul 115 125, .inv 126, .mul 79 110,
     .mul 118 128, .inv 129, .mul 110 1, .mul 119 131, .inv 132, .mul 133 79,
     .inv 134, .mul 28 135, .mul 113 136, .inv 137, .mul 127 135, .inv 131,
     .mul 121 97, .mul 63 141, .mul 130 131, .inv 143, .mul 144 59, .inv 145,
     .mul 140 111, .mul 140 135, .mul 138 96, .inv 149, .mul 138 150, .inv 151,
     .mul 109 152, .mul 147 153, .mul 82 154, .mul 142 155, .inv 156, .mul 139 157,
     .mul 84 158, .inv 158, .mul 160 159, .mul 160 89, .inv 162, .mul 154 157,
     .mul 146 164, .inv 165, .mul 166 97, .inv 167, .mul 105 168, .mul 161 169,
     .mul 163 170, .mul 148 161, .mul 163 172, .inv 171, .mul 174 173]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_xYxxYxxYXyXXy_YYxxyX :
    PresentsTrivialGroup (toRel ([(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false), (1, true)], [(1, false), (1, false), (0, true), (0, true), (1, true), (0, false)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_xYxxYxxYXyXXy_YYxxyX) (ix := 161) (iy := 175)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YXXYxxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false)] true true, .inv 7,
     .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true, .inv 10, .conj [(1, false), (1, false), (1, false)] false true, .inv 12, .conj [(1, false), (1, false), (1, false)] true true,
     .inv 14, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 12 16, .inv 17, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 19 15,
     .mul 12 20, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 12 22, .inv 23, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 25 24,
     .mul 14 26, .inv 27, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 29 5, .mul 12 30, .mul 24 28,
     .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 33 5, .inv 32, .mul 35 34, .inv 36, .conj [(1, false), (0, false)] false true,
     .mul 6 38, .inv 39, .conj [(1, false), (0, false)] true true, .mul 41 8, .mul 6 42, .inv 43,
     .conj [(1, false), (0, false), (0, false)] false true, .mul 45 8, .mul 39 46, .inv 47, .mul 8 44, .conj [(1, false), (0, false), (0, false)] true true,
     .mul 50 49, .mul 36 51, .inv 52, .conj [(1, false), (0, false), (0, false), (1, false)] false true, .mul 54 37, .mul 39 55,
     .inv 56, .conj [(1, false), (0, false), (0, false), (1, false), (0, true)] false true, .mul 58 40, .mul 31 59, .inv 60, .conj [(1, false), (0, false), (0, false), (1, false), (0, true)] true true,
     .mul 62 37, .mul 31 63, .inv 64, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .inv 67,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 66 69, .inv 70, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 66 72, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true,
     .mul 67 74, .conj [(1, false), (1, false), (0, false)] false true, .mul 76 48, .mul 9 77, .inv 78, .conj [(1, false), (1, false), (0, false)] true true,
     .mul 80 11, .mul 9 81, .inv 82, .mul 11 18, .conj [(1, false), (1, false), (0, false), (0, false)] false true, .mul 85 84,
     .mul 47 86, .inv 87, .mul 44 53, .mul 11 83, .conj [(1, false), (1, false), (0, false), (0, false)] true true, .mul 91 90,
     .inv 89, .mul 93 92, .inv 94, .conj [(1, false), (1, false), (0, false), (0, false), (1, false)] true true, .mul 96 89, .mul 47 97,
     .inv 98, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 100, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 102, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] false true,
     .mul 104 75, .mul 100 105, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 107 103, .mul 79 108, .inv 109,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 102 111, .mul 18 88, .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] false true, .mul 114 15, .inv 113,
     .mul 116 115, .inv 117, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 121 112,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 119 123, .inv 124, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 120 126, .inv 127,
     .mul 122 95, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false)] false true, .inv 129, .mul 131 130, .inv 132, .mul 133 57,
     .mul 119 134, .mul 133 65, .mul 18 136, .mul 87 133, .mul 133 27, .inv 139,
     .mul 133 71, .inv 141, .mul 11 137, .inv 138, .mul 53 144, .mul 98 144,
     .inv 146, .mul 118 147, .mul 133 148, .mul 139 133, .mul 141 150, .mul 141 66,
     .mul 13 152, .inv 153, .mul 44 145, .inv 149, .mul 156 102, .mul 99 157,
     .mul 156 110, .mul 147 159, .inv 151, .mul 21 161, .mul 143 141, .mul 143 31,
     .mul 9 143, .mul 155 61, .mul 8 166, .inv 167, .mul 155 154, .inv 169,
     .mul 145 79, .inv 171, .mul 75 145, .inv 173, .mul 145 47, .mul 106 175,
     .mul 150 68, .mul 140 176, .mul 120 178, .mul 142 168, .inv 180, .mul 181 179,
     .inv 182, .mul 53 158, .inv 160, .mul 185 147, .mul 149 174, .inv 187,
     .mul 139 149, .inv 162, .mul 13 190, .inv 191, .mul 163 73, .inv 164,
     .mul 194 193, .inv 195, .mul 181 120, .inv 197, .mul 165 168, .mul 167 125,
     .inv 200, .mul 172 196, .inv 202, .mul 176 183, .mul 101 204, .mul 203 205,
     .mul 164 206, .mul 170 207, .inv 208, .mul 177 188, .mul 183 209, .mul 7 209,
     .inv 211, .mul 213 212, .inv 214, .mul 209 215, .mul 199 216, .mul 184 217,
     .mul 215 170, .inv 210, .mul 220 198, .mul 188 221, .mul 75 218, .inv 222,
     .mul 224 223, .inv 189, .mul 226 135, .mul 186 227, .mul 156 198, .inv 229,
     .mul 230 228, .inv 231, .mul 192 219, .mul 128 180, .inv 233, .mul 235 234,
     .mul 225 236, .inv 237, .mul 238 170, .mul 170 170, .mul 239 170, .mul 201 241,
     .mul 232 240, .mul 135 243, .inv 242, .mul 245 244]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YXXYxxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (0, false), (0, false), (1, false), (0, true), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YXXYxxx) (ix := 246) (iy := 169)
    (of_decide_eq_true rfl)

private def dag_YYXYxx_YYYYYYYYYYXyyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (0, false)] true true, .mul 9 6, .mul 7 10, .inv 11, .conj [(1, false), (1, false), (0, false), (1, false)] false true, .mul 7 13,
     .inv 14, .conj [(1, false), (1, false), (0, false), (1, false), (0, true)] false true, .mul 16 15, .mul 4 17, .conj [(1, false), (1, false), (0, false), (1, false), (0, true)] true true, .mul 19 8,
     .mul 4 20, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 23, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 25 12,
     .inv 26, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 29, .mul 22 29, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .inv 31, .mul 33 32, .inv 34, .mul 35 30, .inv 36, .mul 35 28,
     .mul 37 37, .mul 37 39, .mul 37 40, .mul 37 41, .mul 37 42, .mul 37 43,
     .mul 32 44, .mul 37 44, .mul 45 18, .mul 46 4, .mul 37 48, .inv 49,
     .mul 3 50, .mul 50 48, .mul 14 51, .mul 47 53, .mul 51 54, .mul 7 55,
     .inv 56, .inv 52, .mul 51 38, .inv 59, .mul 53 57, .inv 61,
     .mul 62 14, .mul 55 27, .inv 64, .mul 51 65, .inv 66, .mul 58 67,
     .inv 68, .mul 67 24, .mul 63 70, .inv 71, .mul 7 67, .mul 58 68,
     .mul 72 73, .inv 75, .mul 76 60, .inv 77, .inv 73, .mul 79 63,
     .mul 6 80, .mul 78 75, .mul 69 74, .inv 83, .mul 81 76, .inv 82,
     .mul 5 86, .mul 85 87, .mul 87 83, .mul 88 83, .mul 5 90, .inv 89,
     .mul 92 91]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXYxx_YYYYYYYYYYXyyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXYxx_YYYYYYYYYYXyyyyyyyyyx) (ix := 93) (iy := 84)
    (of_decide_eq_true rfl)

private def dag_YYYXYxx_YYYYYYYYYYXyyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false)] true true, .mul 7 6,
     .inv 8, .conj [(1, false), (1, false), (1, false)] false true, .inv 10, .conj [(1, false), (1, false), (1, false)] true true, .inv 12, .conj [(1, false), (1, false), (1, false), (0, false)] true true,
     .mul 14 11, .mul 12 15, .inv 16, .conj [(1, false), (1, false), (1, false), (0, false), (1, false)] false true, .mul 12 18, .inv 19,
     .conj [(1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] false true, .mul 21 20, .mul 4 22, .conj [(1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] true true, .mul 24 13, .mul 4 25,
     .inv 26, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 28, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .mul 30 17, .inv 31,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 33, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 35, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 27 33,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 38, .mul 40 39, .inv 41, .mul 42 34, .inv 43,
     .mul 42 36, .mul 44 44, .mul 44 46, .mul 44 47, .mul 44 48, .mul 44 49,
     .mul 39 50, .mul 44 50, .mul 51 23, .mul 44 52, .mul 54 4, .mul 44 55,
     .inv 56, .mul 3 57, .inv 58, .mul 57 55, .mul 19 58, .mul 53 61,
     .mul 58 62, .mul 12 63, .inv 64, .inv 60, .mul 61 65, .inv 67,
     .mul 68 19, .mul 5 58, .mul 63 32, .mul 8 70, .mul 71 59, .mul 66 73,
     .mul 60 71, .mul 72 37, .mul 66 74, .inv 73, .mul 75 45, .mul 60 79,
     .inv 80, .mul 12 74, .mul 66 77, .mul 78 83, .inv 82, .mul 81 83,
     .mul 75 86, .inv 87, .mul 85 69, .inv 83, .mul 90 1, .mul 88 90,
     .inv 92, .mul 90 77, .inv 94, .mul 84 93, .inv 96, .mul 97 29,
     .mul 5 98, .mul 93 95, .mul 89 100, .inv 101, .mul 102 99, .inv 103,
     .mul 94 97, .inv 105, .mul 11 106, .mul 92 107, .mul 102 9, .mul 94 109,
     .inv 110, .inv 91, .mul 112 95, .inv 113, .mul 108 114, .mul 59 94,
     .mul 104 115, .inv 117, .mul 59 118, .inv 116, .mul 120 119, .inv 121,
     .mul 111 115, .mul 76 122, .inv 123, .mul 125 124]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXYxx_YYYYYYYYYYXyyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXYxx_YYYYYYYYYYXyyyyyyyyyx) (ix := 126) (iy := 94)
    (of_decide_eq_true rfl)

private def dag_YYYxyyXX_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (1, false), (0, true), (1, true), (1, true)] true true,
     .conj [(1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (0, false)] true true, .mul 9 1, .mul 8 10, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 11 12, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 7 15, .inv 16, .mul 11 17, .mul 18 13, .mul 17 19,
     .inv 20, .mul 18 18, .mul 18 22, .mul 18 23, .mul 18 24, .mul 18 25,
     .mul 18 26, .mul 27 8, .mul 18 28, .inv 29, .mul 30 16, .mul 3 31,
     .inv 32, .mul 30 28, .mul 32 20, .mul 2 35, .inv 34, .inv 36,
     .mul 38 2, .mul 4 32, .mul 32 38, .mul 21 32, .inv 42, .mul 41 33,
     .mul 35 44, .inv 45, .mul 33 45, .inv 47, .mul 45 40, .mul 37 49,
     .mul 48 46, .mul 46 46, .inv 52, .mul 43 52, .mul 37 50, .inv 55,
     .mul 1 51, .inv 57, .mul 51 20, .mul 39 59, .inv 60, .mul 54 51,
     .mul 6 61, .mul 53 63, .mul 1 64, .inv 65, .mul 54 45, .mul 62 66,
     .inv 68, .mul 69 67, .mul 56 70, .mul 58 70, .mul 14 72, .inv 71,
     .mul 74 73, .mul 39 75, .inv 76, .mul 77 39]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxyyXX_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxyyXX_YYYYYYYYYXyyyyyyyyx) (ix := 78) (iy := 45)
    (of_decide_eq_true rfl)

private def dag_YYYxYYXX_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (1, false), (0, true), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (0, true), (1, false), (1, false), (0, false)] true true,
     .mul 8 1, .mul 7 9, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 10 11, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 6 14, .inv 15, .mul 10 16, .inv 17, .mul 17 17, .inv 19,
     .mul 20 18, .inv 21, .mul 22 17, .inv 23, .mul 21 12, .mul 16 25,
     .mul 24 18, .inv 27, .mul 28 17, .mul 17 29, .mul 30 7, .mul 17 31,
     .mul 26 5, .inv 33, .inv 32, .mul 35 15, .mul 3 36, .inv 37,
     .mul 35 31, .mul 37 26, .mul 2 40, .inv 41, .mul 42 2, .mul 4 37,
     .mul 37 42, .mul 37 37, .mul 43 46, .inv 47, .mul 45 38, .mul 40 49,
     .inv 50, .mul 38 50, .inv 52, .mul 50 44, .mul 39 54, .mul 53 51,
     .mul 51 51, .inv 57, .mul 48 57, .mul 39 55, .inv 60, .mul 1 56,
     .inv 62, .mul 59 56, .mul 58 34, .mul 1 65, .inv 66, .mul 37 67,
     .mul 58 68, .mul 43 69, .mul 59 50, .mul 64 70, .inv 72, .mul 73 71,
     .mul 61 74, .mul 63 74, .mul 13 76, .inv 75, .mul 78 77, .mul 43 79,
     .inv 80, .mul 81 43]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxYYXX_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (1, false), (1, false), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxYYXX_YYYYYYYYYXyyyyyyyyx) (ix := 82) (iy := 50)
    (of_decide_eq_true rfl)

private def dag_YYYXXyx_YYYYYYYYYYXyyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] false true,
     .inv 8, .conj [(1, false), (1, false), (1, false)] true true, .mul 10 9, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 12 5, .mul 10 13,
     .inv 14, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 16 5, .mul 10 17, .inv 18, .mul 5 19,
     .inv 20, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] false true, .mul 4 22, .inv 23, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] true true, .mul 25 24,
     .mul 21 26, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 28, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .mul 30 29, .inv 31,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 34 19, .inv 35, .mul 36 36, .mul 36 37,
     .mul 36 38, .mul 36 39, .mul 36 40, .mul 36 41, .inv 42, .mul 15 43,
     .mul 43 18, .mul 42 11, .mul 36 46, .mul 5 44, .inv 48, .inv 47,
     .mul 50 41, .mul 50 46, .mul 9 52, .inv 53, .mul 28 50, .mul 53 51,
     .inv 55, .mul 28 54, .mul 57 58, .inv 59, .inv 58, .mul 61 32,
     .mul 56 45, .mul 7 60, .inv 64, .mul 49 63, .mul 6 60, .inv 66,
     .mul 53 60, .inv 69, .mul 62 70, .mul 60 71, .inv 72, .mul 68 27,
     .inv 74, .mul 72 67, .mul 23 76, .inv 77, .inv 71, .mul 79 58,
     .mul 1 80, .mul 79 73, .mul 73 73, .mul 78 75, .inv 84, .mul 85 33,
     .mul 5 86, .inv 87, .mul 23 81, .mul 74 89, .mul 82 88, .mul 1 91,
     .inv 83, .inv 92, .mul 94 93, .inv 95, .mul 90 73, .inv 97,
     .mul 98 4, .mul 93 99, .inv 100, .mul 71 101, .mul 96 101, .mul 65 103,
     .inv 102, .mul 105 104]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXXyx_YYYYYYYYYYXyyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXXyx_YYYYYYYYYYXyyyyyyyyyx) (ix := 106) (iy := 72)
    (of_decide_eq_true rfl)

private def dag_YXXyxxx_YYYXyXyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false)] false true, .inv 5, .conj [(1, false)] true true, .conj [(1, false), (0, false)] false true,
     .mul 8 6, .mul 7 9, .inv 10, .conj [(1, false), (0, false)] true true, .mul 7 12, .mul 6 11,
     .conj [(1, false), (0, false), (0, false)] false true, .mul 15 14, .mul 13 16, .inv 17, .conj [(1, false), (0, false), (0, false)] true true, .mul 19 6,
     .mul 13 20, .inv 21, .conj [(1, false), (0, false), (0, false), (1, true)] false true, .inv 14, .mul 24 23, .inv 25,
     .conj [(1, false), (0, false), (0, false), (1, true)] true true, .mul 27 26, .mul 13 28, .inv 29, .mul 26 30, .conj [(1, false), (0, false), (0, false), (1, true), (0, true), (0, true)] false true,
     .mul 32 31, .mul 4 33, .conj [(1, false), (1, false)] false true, .inv 35, .conj [(1, false), (1, false)] true true, .mul 37 22,
     .inv 38, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .inv 41, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 43 34,
     .mul 40 44, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, false)] true true, .mul 46 34, .conj [(1, false), (1, false), (0, false)] true true, .mul 21 48, .mul 36 42,
     .conj [(1, false), (1, false), (0, false), (0, false)] true true, .mul 51 50, .mul 49 52, .conj [(1, false), (1, false), (0, false), (0, false), (1, true)] true true, .mul 54 11, .mul 49 55,
     .inv 56, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 58, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 61 59,
     .mul 60 62, .inv 63, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 58 65, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false)] false true, .mul 57 53,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false)] true true, .mul 69 68, .inv 70, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (0, false), (0, false), (1, true)] true true, .mul 72 18, .mul 66 73,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, false)] false true, .mul 70 41, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, false), (1, false)] false true, .inv 76, .mul 78 77, .mul 79 75,
     .inv 80, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 79 82, .mul 39 64, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, false), (1, false), (0, false), (1, true), (0, false)] true true, .inv 84,
     .mul 86 85, .inv 87, .mul 74 88, .inv 89, .mul 64 90, .inv 91,
     .mul 92 58, .inv 93, .mul 92 66, .mul 92 95, .inv 95, .mul 97 96,
     .mul 39 93, .mul 98 10, .mul 98 18, .mul 67 101, .mul 98 98, .mul 96 100,
     .mul 94 104, .inv 105, .mul 6 106, .inv 107, .mul 93 108, .inv 109,
     .mul 13 110, .inv 111, .mul 99 40, .mul 47 113, .mul 99 45, .inv 104,
     .mul 116 38, .inv 102, .mul 118 81, .mul 83 119, .inv 120, .inv 100,
     .inv 117, .mul 122 57, .mul 122 103, .mul 107 109, .inv 126, .inv 114,
     .mul 128 47, .mul 115 29, .inv 130, .mul 131 118, .mul 125 132, .mul 6 133,
     .inv 134, .mul 118 135, .mul 96 136, .inv 137, .mul 138 96, .mul 5 139,
     .inv 140, .mul 13 138, .mul 139 142, .inv 143, .mul 112 141, .inv 145,
     .mul 123 146, .inv 147, .mul 121 34, .mul 121 4, .inv 150, .mul 126 151,
     .inv 152, .mul 136 153, .inv 154, .mul 127 155, .mul 152 156, .mul 53 148,
     .mul 124 158, .mul 21 159, .mul 152 157, .inv 161, .mul 144 153, .inv 163,
     .mul 127 164, .mul 152 165, .inv 166, .mul 71 102, .mul 147 168, .mul 129 169,
     .mul 96 160, .inv 171, .mul 172 167, .mul 129 173, .inv 170, .mul 175 174,
     .mul 149 162, .mul 21 177, .mul 150 1, .mul 153 179, .inv 180, .mul 181 152,
     .inv 182, .mul 176 183, .mul 178 183, .inv 185, .mul 186 184]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YXXyxxx_YYYXyXyx :
    PresentsTrivialGroup (toRel ([(1, false), (0, false), (0, false), (1, true), (0, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (0, false), (1, true), (0, false), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YXXyxxx_YYYXyXyx) (ix := 187) (iy := 181)
    (of_decide_eq_true rfl)

private def dag_YYYYXXYx_YYYYYYYYYYXyyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] true true,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 8 9, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 11 5, .mul 8 12, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] false true,
     .mul 4 14, .inv 15, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] true true, .mul 17 16, .mul 4 18, .inv 19,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 22, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 24, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .inv 26, .mul 13 27, .mul 28 28, .mul 28 29, .mul 28 30, .mul 28 31,
     .mul 27 32, .mul 28 32, .mul 28 34, .mul 28 35, .mul 36 8, .mul 28 37,
     .inv 38, .mul 39 26, .inv 40, .mul 39 37, .mul 7 42, .mul 40 33,
     .mul 15 44, .mul 10 40, .inv 43, .mul 45 46, .inv 48, .mul 49 20,
     .inv 50, .mul 51 41, .mul 47 23, .mul 47 25, .mul 6 39, .inv 55,
     .inv 52, .mul 53 56, .mul 4 57, .inv 59, .inv 58, .mul 47 39,
     .mul 39 54, .inv 63, .mul 62 64, .inv 65, .mul 38 66, .inv 67,
     .mul 68 65, .inv 69, .mul 65 65, .mul 65 60, .inv 72, .mul 73 21,
     .mul 40 74, .inv 75, .mul 69 43, .mul 1 77, .inv 71, .inv 78,
     .mul 80 79, .inv 81, .mul 70 66, .mul 76 78, .inv 84, .mul 85 83,
     .mul 61 86, .mul 82 65, .inv 88, .mul 89 87, .mul 65 90, .mul 78 91,
     .inv 92, .mul 93 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYYXXYx_YYYYYYYYYYXyyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, false), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYYXXYx_YYYYYYYYYYXyyyyyyyyyx) (ix := 94) (iy := 66)
    (of_decide_eq_true rfl)

private def dag_YYYxxyyX_YYYYXyxxYxx : List NCStep :=
    [.inv 2, .conj [(1, false)] false true, .conj [(1, false)] true true, .conj [(1, false), (1, false)] true true, .inv 6, .conj [(1, false), (1, false), (1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] false true, .mul 11 12, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] false true,
     .mul 13 14, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (1, false)] false true, .mul 13 16, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (1, false)] true true, .mul 13 18, .mul 2 7,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (1, false), (0, true)] false true, .mul 21 20, .mul 17 22, .inv 23, .mul 10 24, .mul 25 19,
     .inv 26, .mul 27 13, .inv 28, .mul 26 29, .inv 30, .mul 28 31,
     .mul 15 28, .inv 33, .mul 32 23, .inv 35, .mul 17 34, .mul 36 29,
     .mul 3 31, .inv 37, .mul 40 23, .mul 39 41, .inv 38, .mul 39 33,
     .mul 4 42, .mul 44 43, .mul 45 6, .inv 47, .mul 2 46, .mul 38 49,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, true)] false true, .mul 8 51, .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, true), (1, true)] false true, .mul 53 47, .mul 52 54, .inv 55,
     .mul 9 56, .mul 57 52, .mul 50 58, .inv 59, .mul 59 59, .inv 61,
     .mul 62 38, .mul 60 63, .inv 64, .mul 65 61, .inv 66, .mul 67 2,
     .mul 4 68, .mul 48 69, .mul 60 70, .mul 5 71, .mul 5 59, .inv 72,
     .mul 74 73]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxxyyX_YYYYXyxxYxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (0, true), (1, true), (1, true), (0, false)], [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (1, false), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxxyyX_YYYYXyxxYxx) (ix := 75) (iy := 60)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YXyXYxyxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .inv 6, .conj [(1, false)] true true,
     .inv 8, .conj [(1, false), (1, false)] false true, .inv 10, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false)] false true, .inv 13,
     .conj [(1, false), (1, false), (1, false)] true true, .inv 15, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 17 16, .mul 13 18, .inv 19,
     .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 21 16, .mul 13 22, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 24 5, .mul 13 25,
     .inv 26, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 28 5, .inv 29, .conj [(1, false), (0, false)] false true, .mul 31 9,
     .mul 6 32, .inv 33, .conj [(1, false), (0, false)] true true, .mul 35 9, .mul 6 36, .inv 37,
     .conj [(1, false), (0, false), (1, true)] false true, .mul 39 27, .mul 6 40, .inv 41, .mul 41 23, .inv 43,
     .conj [(1, false), (0, false), (1, true)] true true, .mul 8 45, .inv 46, .conj [(1, false), (0, false), (1, true), (0, false)] false true, .mul 48 47, .mul 26 49,
     .conj [(1, false), (0, false), (1, true), (0, false), (1, false), (0, true), (1, true)] false true, .mul 51 30, .mul 26 52, .inv 53, .conj [(1, false), (0, false), (1, true), (0, false), (1, false), (0, true), (1, true)] true true, .mul 55 30,
     .mul 46 56, .mul 41 50, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 59 58, .mul 11 60, .mul 61 57,
     .mul 62 54, .inv 63, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 65 41, .mul 34 66, .conj [(1, false), (1, false), (0, false), (1, true)] false true,
     .mul 10 68, .inv 69, .mul 69 67, .conj [(1, false), (1, false), (0, false), (1, true)] true true, .mul 12 72, .inv 73,
     .conj [(1, false), (1, false), (0, false), (1, true), (0, false)] false true, .mul 75 74, .conj [(1, false), (1, false), (0, false), (1, true), (0, false)] true true, .mul 77 74, .inv 78, .conj [(1, false), (1, false), (0, false), (1, true), (0, false), (1, false), (0, true), (1, true)] false true,
     .mul 80 38, .mul 33 81, .inv 82, .conj [(1, false), (1, false), (0, false), (1, true), (0, false), (1, false), (0, true), (1, true)] true true, .mul 84 38, .mul 73 85,
     .conj [(1, false), (0, true)] false true, .inv 87, .conj [(1, false), (0, true)] true true, .mul 89 7, .inv 90, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true,
     .mul 92 69, .inv 93, .mul 93 76, .mul 27 95, .mul 14 95, .mul 96 73,
     .mul 96 79, .mul 97 86, .mul 26 99, .mul 100 37, .mul 71 101, .inv 102,
     .mul 104 88, .mul 100 83, .inv 106, .mul 11 103, .inv 108, .mul 44 100,
     .inv 110, .mul 110 91, .mul 16 112, .mul 104 108, .mul 13 113, .inv 115,
     .mul 111 20, .inv 117, .inv 114, .mul 119 8, .mul 119 120, .inv 120,
     .mul 122 34, .mul 6 123, .mul 98 119, .mul 119 105, .inv 121, .mul 127 70,
     .inv 128, .mul 6 127, .mul 44 124, .mul 118 131, .inv 132, .mul 26 125,
     .mul 126 116, .inv 135, .mul 127 109, .mul 130 94, .mul 107 129, .mul 124 139,
     .mul 42 140, .mul 118 15, .mul 133 134, .inv 143, .mul 128 142, .mul 126 145,
     .mul 71 141, .mul 128 147, .mul 60 144, .mul 128 149, .mul 1 150, .inv 151,
     .inv 137, .mul 64 153, .mul 138 154, .mul 110 155, .mul 132 152, .inv 157,
     .mul 136 146, .mul 158 159, .mul 3 160, .mul 161 156]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YXyXYxyxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (0, false), (1, true), (0, false), (1, false), (0, true), (1, true), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YXyXYxyxx) (ix := 162) (iy := 148)
    (of_decide_eq_true rfl)

private def dag_YYYxyyXX_YYYYYYYYYYXyyyyyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (1, false), (0, true), (1, true)] false true, .conj [(1, false), (1, false), (1, false), (0, true), (1, true), (1, true)] true true, .conj [(1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (0, false)] true true,
     .mul 8 1, .mul 7 9, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 10 11, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 5 14, .inv 15, .mul 10 16, .mul 17 12, .mul 16 18, .mul 17 17,
     .mul 17 20, .mul 17 21, .mul 19 4, .mul 13 23, .mul 17 22, .inv 24,
     .mul 17 25, .mul 17 27, .mul 17 28, .mul 29 7, .mul 17 30, .inv 31,
     .mul 32 15, .mul 3 33, .inv 34, .mul 34 19, .mul 2 36, .inv 37,
     .mul 38 2, .mul 32 26, .mul 34 38, .mul 6 40, .inv 42, .mul 34 43,
     .mul 44 6, .mul 41 35, .mul 36 46, .inv 47, .mul 35 47, .inv 49,
     .mul 50 45, .mul 39 51, .mul 50 48, .inv 53, .inv 52, .mul 55 39,
     .mul 55 54, .mul 23 57, .mul 53 58, .mul 56 59, .inv 60, .mul 61 56]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxyyXX_YYYYYYYYYYXyyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (1, true), (1, true), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxyyXX_YYYYYYYYYYXyyyyyyyyyx) (ix := 62) (iy := 47)
    (of_decide_eq_true rfl)

private def dag_YYYYXXyx_YYYYYYYYYYYXyyyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] false true,
     .inv 8, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 10 9, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 12 5, .mul 10 13,
     .inv 14, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 16, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .mul 18 17, .inv 19,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 22 15, .inv 23, .mul 24 24, .mul 24 25,
     .mul 24 26, .mul 24 27, .mul 24 28, .mul 24 29, .mul 24 30, .mul 31 11,
     .mul 24 32, .inv 33, .mul 34 32, .mul 9 35, .inv 36, .mul 16 34,
     .inv 38, .mul 16 37, .mul 39 40, .inv 41, .inv 40, .mul 43 20,
     .mul 7 42, .mul 6 42, .mul 36 42, .inv 47, .mul 46 40, .inv 49,
     .mul 42 44, .mul 51 48, .inv 52, .mul 53 53, .inv 54, .mul 52 55,
     .inv 56, .mul 52 45, .mul 50 58, .mul 41 52, .mul 59 21, .inv 61,
     .inv 60, .mul 63 53, .inv 64, .mul 57 53, .mul 62 66, .inv 67,
     .mul 68 65]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYYXXyx_YYYYYYYYYYYXyyyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYYXXyx_YYYYYYYYYYYXyyyyyyyyyyx) (ix := 69) (iy := 52)
    (of_decide_eq_true rfl)

private def dag_YYYYXXYx_YYYYYYYYYYYXyyyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] true true,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 8 9, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 11 5, .mul 8 12, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] false true,
     .mul 4 14, .inv 15, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] true true, .mul 17 16, .mul 4 18, .inv 19,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 23, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 25,
     .mul 13 26, .mul 27 27, .mul 27 28, .mul 27 29, .mul 27 30, .mul 27 31,
     .mul 26 32, .mul 27 32, .mul 27 34, .mul 27 35, .mul 36 8, .mul 27 37,
     .inv 38, .mul 39 25, .inv 40, .mul 39 37, .mul 7 42, .mul 40 33,
     .mul 15 44, .mul 10 40, .inv 43, .mul 45 46, .inv 48, .mul 49 15,
     .mul 49 20, .inv 51, .mul 52 41, .mul 47 22, .mul 47 24, .inv 53,
     .mul 6 39, .inv 57, .mul 4 56, .mul 54 58, .inv 60, .mul 47 39,
     .inv 62, .mul 55 63, .mul 39 64, .inv 65, .mul 65 61, .mul 41 67,
     .mul 66 66, .mul 59 68, .inv 70, .mul 71 50, .mul 67 72, .mul 71 41,
     .inv 74, .mul 73 75, .mul 69 66, .inv 77, .inv 76, .mul 67 77,
     .mul 79 80, .mul 78 65, .inv 82, .mul 75 83, .inv 84, .mul 85 81]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYYXXYx_YYYYYYYYYYYXyyyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, false), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYYXXYx_YYYYYYYYYYYXyyyyyyyyyyx) (ix := 86) (iy := 65)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YYXXyXYxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .inv 6, .conj [(1, false)] true true,
     .mul 8 7, .inv 9, .conj [(1, false), (1, false)] false true, .inv 11, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (1, false)] true true, .inv 15, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 14 17, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 19 5,
     .mul 14 20, .conj [(1, false), (1, false), (0, false)] false true, .mul 11 22, .conj [(1, false), (1, false), (0, false)] true true, .mul 11 24, .inv 25,
     .conj [(1, false), (1, false), (0, false), (0, false)] true true, .mul 27 26, .mul 23 28, .inv 29, .conj [(1, false), (1, false), (0, false), (0, false), (1, true)] true true, .mul 23 31,
     .inv 32, .conj [(1, false), (1, false), (0, false), (0, false), (1, true), (0, false)] false true, .mul 34 33, .mul 21 35, .inv 36, .conj [(1, true)] false true,
     .inv 38, .conj [(1, true)] true true, .mul 40 39, .mul 8 41, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true,
     .mul 43 44, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 43 46, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 43 48, .inv 49,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 51 50, .mul 43 52, .inv 53, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 55 10,
     .mul 43 56, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 58 10, .mul 47 59, .inv 60, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] false true,
     .mul 18 62, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, false)] false true, .mul 57 64, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, false), (1, false)] false true, .mul 66 61, .mul 57 67,
     .inv 68, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] false true, .mul 71 13, .mul 45 72, .inv 73,
     .mul 23 74, .inv 75, .mul 63 61, .mul 77 69, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .inv 78,
     .mul 80 79, .inv 81, .mul 82 68, .mul 37 83, .mul 33 84, .mul 85 47,
     .mul 5 86, .mul 3 87, .mul 85 70, .inv 89, .mul 85 76, .mul 85 54,
     .mul 42 92, .mul 91 23, .mul 93 65, .inv 94, .mul 96 16, .mul 25 96,
     .mul 95 42, .inv 99, .mul 97 90, .mul 11 97, .inv 102, .inv 98,
     .mul 104 30, .mul 95 105, .inv 106, .mul 107 104, .mul 101 100, .mul 6 109,
     .inv 110, .mul 105 108, .inv 112, .mul 113 111, .mul 101 12, .mul 88 115,
     .inv 116, .mul 103 117, .inv 118, .inv 114, .mul 120 118, .mul 88 121,
     .inv 115, .mul 119 123, .inv 124, .mul 115 125, .mul 124 126]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YYXXyXYxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (1, false), (0, false), (0, false), (1, true), (0, false), (1, false), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YYXXyXYxx) (ix := 127) (iy := 122)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YYXXXXYYxxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .inv 2, .conj [(1, false)] false true, .inv 7,
     .conj [(1, false)] true true, .mul 9 8, .inv 10, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true, .inv 13,
     .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 15 17, .inv 18, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true,
     .mul 20 5, .mul 15 21, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 23 5, .conj [(1, false), (1, false), (0, false)] false true, .mul 12 25,
     .conj [(1, false), (1, false), (0, false)] true true, .mul 12 27, .conj [(1, false), (1, false), (0, false), (0, false)] false true, .mul 26 29, .inv 30, .conj [(1, false), (1, false), (0, false), (0, false), (0, false)] false true,
     .mul 30 32, .inv 33, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, false)] false true, .inv 35, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, false), (1, false), (0, true)] false true, .mul 22 37,
     .inv 38, .conj [(0, true)] false true, .mul 6 34, .conj [(0, true)] true true, .mul 42 41, .inv 43,
     .conj [(1, true)] false true, .inv 45, .conj [(1, true)] true true, .mul 47 46, .mul 9 48, .conj [(1, false), (1, false), (1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false)] true true, .inv 51, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 50 53, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 55 11,
     .inv 56, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (0, false), (0, false)] false true, .mul 58 24, .inv 59, .mul 35 60, .mul 61 57,
     .inv 62, .mul 28 60, .inv 64, .mul 18 65, .inv 66, .mul 61 49,
     .mul 38 68, .inv 69, .mul 69 45, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] false true, .mul 54 72, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (0, false)] false true,
     .mul 74 13, .mul 73 75, .inv 76, .mul 13 31, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (0, false), (0, false)] false true, .mul 79 63,
     .inv 78, .mul 81 80, .inv 82, .mul 36 83, .mul 84 44, .mul 59 85,
     .mul 84 30, .mul 11 86, .inv 87, .mul 87 87, .inv 90, .mul 91 60,
     .mul 26 91, .mul 8 88, .mul 91 14, .inv 95, .inv 92, .mul 97 77,
     .mul 18 98, .mul 97 87, .inv 100, .mul 96 101, .mul 84 93, .mul 22 103,
     .mul 100 70, .mul 18 105, .inv 106, .mul 100 87, .inv 108, .mul 102 108,
     .mul 16 98, .mul 99 73, .inv 110, .mul 39 107, .mul 104 114, .inv 115,
     .mul 94 40, .mul 106 71, .mul 67 118, .inv 112, .mul 120 106, .inv 121,
     .mul 109 19, .inv 123, .inv 119, .mul 125 111, .inv 126, .mul 120 124,
     .mul 113 128, .inv 129, .mul 122 110, .mul 117 89, .inv 132, .mul 133 109,
     .inv 134, .inv 131, .mul 123 116, .mul 1 137, .inv 138, .mul 127 130,
     .inv 140, .mul 141 54, .mul 136 139, .inv 143, .mul 144 142, .inv 145,
     .mul 112 146, .mul 113 146, .mul 131 148, .mul 52 147, .mul 113 150, .mul 144 151,
     .mul 149 152, .mul 136 153, .mul 153 152, .mul 152 152, .mul 154 152, .inv 157,
     .mul 135 132, .mul 158 151, .inv 160, .mul 161 159, .mul 155 162, .mul 15 162,
     .inv 163, .mul 165 164, .inv 166, .mul 162 167, .mul 156 168, .inv 169,
     .mul 170 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YYXXXXYYxxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, false), (1, false), (0, true), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YYXXXXYYxxx) (ix := 171) (iy := 166)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YXXYxxYx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false)] false true, .inv 5, .conj [(1, false)] true true, .inv 7,
     .conj [(1, false), (1, false)] false true, .inv 9, .conj [(1, false), (1, false)] true true, .inv 11, .conj [(1, false), (1, false), (1, false)] false true, .inv 13,
     .conj [(1, false), (1, false), (1, false)] true true, .inv 15, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 13 17, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 13 19,
     .inv 20, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 22 16, .mul 13 23, .inv 24, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true,
     .mul 13 26, .inv 27, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 29 28, .mul 15 30, .inv 31,
     .conj [(1, false), (0, false)] false true, .mul 5 33, .inv 34, .conj [(1, false), (0, false)] true true, .mul 5 36, .conj [(1, false), (0, false), (0, false)] false true,
     .mul 34 38, .inv 39, .conj [(1, false), (0, false), (0, false)] true true, .mul 41 40, .conj [(1, false), (0, false), (0, false), (1, false)] false true, .mul 34 43,
     .inv 44, .conj [(1, false), (0, false), (0, false), (1, false)] true true, .mul 34 46, .inv 47, .conj [(1, false), (0, false), (0, false), (1, false), (0, true)] false true, .mul 49 35,
     .mul 4 21, .conj [(1, false), (0, false), (0, false), (1, false), (0, true), (0, true)] false true, .inv 51, .mul 53 52, .mul 21 54, .mul 55 50,
     .inv 56, .mul 3 28, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 59 61,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false)] true true, .inv 63, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 59 65, .conj [(1, false), (1, false), (0, false)] false true, .mul 9 67,
     .inv 68, .conj [(1, false), (1, false), (0, false)] true true, .mul 9 70, .conj [(1, false), (1, false), (0, false), (0, false)] false true, .mul 68 72, .inv 73,
     .conj [(1, false), (1, false), (0, false), (0, false), (1, false)] false true, .mul 68 75, .inv 76, .conj [(1, false), (1, false), (0, false), (0, false), (1, false), (0, true)] false true, .mul 78 69, .conj [(1, false), (1, false), (0, false), (0, false), (1, false), (0, true)] true true,
     .mul 80 74, .inv 81, .mul 7 6, .mul 83 64, .conj [(1, false), (1, false), (0, false), (0, false), (1, false), (0, true), (0, true)] false true, .inv 84,
     .mul 86 85, .inv 87, .mul 64 87, .mul 89 79, .inv 90, .mul 7 40,
     .conj [(1, false), (1, false), (0, false), (0, false), (1, false), (0, true), (0, true)] true true, .inv 92, .mul 94 93, .inv 95, .mul 58 32, .conj [(1, false), (0, true)] true true,
     .mul 98 97, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 100, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] true true, .inv 102, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, false)] false true,
     .mul 104 56, .mul 18 105, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, false)] true true, .mul 107 56, .mul 18 108, .inv 109,
     .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, false), (0, true)] true true, .mul 11 10, .mul 112 103, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, false), (0, true), (0, true)] false true, .inv 113, .mul 115 114,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] false true, .mul 118 100, .mul 117 119, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .inv 121,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] true true, .mul 91 124, .inv 125, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, false)] false true, .mul 127 90,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, false)] true true, .mul 129 90, .mul 25 100, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, false), (0, true)] false true, .inv 131, .mul 133 132,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false)] false true, .inv 119, .mul 136 135, .mul 18 56, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false)] true true, .mul 139 138,
     .mul 117 140, .inv 141, .mul 96 142, .mul 143 120, .inv 144, .mul 87 144,
     .mul 144 71, .mul 8 147, .inv 148, .mul 148 144, .mul 146 137, .mul 148 74,
     .mul 5 148, .mul 150 134, .mul 150 101, .mul 7 155, .mul 148 12, .mul 152 82,
     .mul 39 158, .mul 39 154, .mul 37 154, .mul 151 106, .mul 1 157, .inv 163,
     .mul 159 88, .mul 42 165, .inv 166, .mul 153 77, .mul 66 168, .inv 169,
     .mul 160 123, .mul 42 171, .mul 87 156, .inv 173, .inv 162, .mul 175 167,
     .mul 27 163, .mul 144 91, .inv 177, .mul 167 172, .mul 176 172, .inv 181,
     .mul 128 170, .mul 154 183, .mul 47 184, .mul 175 110, .mul 149 99, .inv 187,
     .mul 18 179, .mul 144 60, .mul 13 190, .inv 191, .mul 145 182, .mul 130 193,
     .mul 161 194, .inv 195, .mul 145 196, .mul 144 116, .inv 198, .mul 181 126,
     .mul 195 200, .inv 201, .mul 185 62, .mul 48 203, .mul 189 122, .mul 196 192,
     .inv 206, .mul 207 57, .mul 207 180, .mul 192 208, .mul 197 210, .mul 202 192,
     .inv 211, .mul 213 212, .mul 163 214, .inv 215, .inv 210, .mul 217 161,
     .mul 163 218, .inv 219, .mul 192 216, .mul 217 221, .inv 222, .mul 3 223,
     .mul 199 220, .inv 225, .mul 226 111, .mul 3 227, .inv 228, .mul 209 180,
     .inv 230, .mul 191 231, .inv 232, .mul 233 207, .inv 234, .mul 162 206,
     .mul 207 236, .mul 207 34, .mul 14 238, .inv 239, .mul 188 229, .mul 204 241,
     .inv 242, .mul 243 240, .mul 243 45, .mul 205 174, .mul 186 246, .mul 245 247,
     .inv 248, .inv 237, .mul 250 233, .mul 64 249, .mul 209 252, .mul 14 253,
     .mul 215 209, .inv 255, .mul 4 215, .inv 257, .mul 251 258, .mul 215 259,
     .inv 260, .mul 219 256, .mul 164 262, .mul 224 263, .mul 244 254, .inv 265,
     .mul 266 264, .inv 267, .mul 262 268, .mul 261 268, .mul 258 270, .mul 235 271,
     .mul 256 269, .mul 178 273, .inv 272, .mul 275 274, .mul 149 276, .inv 277,
     .mul 265 277]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YXXYxxYx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (0, false), (0, false), (1, false), (0, true), (0, true), (1, false), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YXXYxxYx) (ix := 279) (iy := 278)
    (of_decide_eq_true rfl)

private def dag_xYxxYxxYXyXXy_xYYxxy : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(0, true)] false true, .inv 6, .conj [(0, true)] true true,
     .inv 8, .conj [(0, true), (1, false)] false true, .mul 10 4, .inv 11, .conj [(0, true), (1, false)] true true, .inv 13,
     .conj [(0, true), (1, false), (0, true)] false true, .inv 15, .conj [(0, true), (1, false), (0, true)] true true, .inv 17, .conj [(0, true), (1, false), (0, true), (0, true)] false true, .conj [(0, true), (1, false), (0, true), (0, true)] true true,
     .inv 20, .conj [(0, true), (1, false), (0, true), (0, true), (1, false)] true true, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true)] false true, .mul 16 23, .inv 24, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true)] true true,
     .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true)] false true, .mul 27 15, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true)] true true, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false)] false true, .mul 30 26, .inv 31,
     .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false)] true true, .inv 33, .mul 26 22, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false)] false true, .inv 35, .mul 37 36,
     .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false)] false true, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false)] true true, .mul 38 40, .inv 41, .mul 39 42, .inv 43,
     .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false)] false true, .mul 45 12, .mul 39 46, .inv 47, .conj [(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false)] true true, .mul 49 12,
     .mul 41 50, .inv 51, .conj [(0, true), (1, false), (1, false)] false true, .inv 53, .conj [(0, true), (1, false), (1, false)] true true, .mul 55 54,
     .inv 56, .conj [(0, true), (1, false), (1, false), (0, true)] true true, .mul 10 58, .inv 59, .conj [(0, false)] false true, .mul 1 61,
     .mul 3 12, .mul 63 48, .conj [(0, false)] true true, .inv 64, .mul 66 65, .inv 67,
     .mul 62 68, .inv 69, .conj [(1, true)] false true, .inv 71, .conj [(0, true), (0, true)] false true, .conj [(0, true), (0, true), (1, false)] false true,
     .mul 74 8, .conj [(0, true), (0, true), (1, false)] true true, .inv 76, .conj [(0, true), (0, true), (1, false), (0, true)] false true, .mul 7 78, .mul 79 75,
     .inv 80, .conj [(0, true), (0, true), (1, false), (0, true)] true true, .conj [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false)] false true, .mul 83 82, .conj [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false)] true true, .conj [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, true)] false true,
     .mul 7 86, .mul 87 84, .conj [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, true)] true true, .mul 7 89, .mul 90 85, .mul 6 21,
     .conj [(0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true)] true true, .mul 93 92, .inv 94, .conj [(0, true), (0, true), (1, false), (1, false)] false true, .mul 8 4, .mul 97 12,
     .mul 98 48, .conj [(0, true), (0, true), (1, false), (1, false), (0, true)] false true, .inv 99, .mul 101 100, .inv 102, .mul 8 54,
     .conj [(0, true), (0, true), (1, false), (1, false), (0, true)] true true, .inv 104, .mul 106 105, .inv 107, .mul 13 54, .conj [(0, true), (1, false), (0, true), (1, false)] false true,
     .mul 110 109, .conj [(0, true), (1, false), (0, true), (1, false), (0, true)] false true, .mul 48 67, .conj [(0, true), (1, false), (0, true), (1, false), (0, true), (0, true)] false true, .mul 114 113, .mul 24 91,
     .conj [(0, true), (1, false), (0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true)] false true, .mul 117 112, .inv 116, .mul 119 118, .conj [(0, true), (1, false), (0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true)] true true, .mul 121 52,
     .mul 25 122, .inv 123, .mul 22 124, .mul 124 25, .mul 124 91, .mul 18 127,
     .inv 125, .mul 129 32, .inv 130, .mul 20 126, .mul 128 82, .inv 133,
     .inv 132, .mul 135 95, .mul 28 136, .mul 15 135, .mul 14 128, .mul 26 130,
     .mul 77 134, .mul 139 120, .mul 53 142, .mul 79 134, .mul 96 141, .mul 56 143,
     .inv 146, .mul 143 111, .inv 148, .mul 122 130, .inv 150, .mul 145 147,
     .mul 28 150, .mul 81 144, .inv 152, .mul 57 155, .mul 15 150, .inv 157,
     .inv 153, .mul 159 137, .mul 19 160, .inv 161, .mul 47 150, .mul 154 115,
     .mul 5 164, .inv 165, .mul 149 156, .mul 155 96, .mul 159 88, .inv 169,
     .mul 70 158, .inv 163, .mul 172 171, .mul 34 173, .mul 172 67, .inv 175,
     .inv 168, .mul 177 60, .mul 76 178, .mul 170 174, .inv 180, .mul 181 179,
     .inv 182, .mul 181 76, .inv 174, .inv 184, .mul 186 185, .mul 185 34,
     .mul 19 185, .mul 176 173, .mul 165 190, .mul 41 191, .mul 167 103, .mul 108 193,
     .mul 5 168, .inv 195, .mul 186 138, .mul 168 197, .inv 198, .mul 181 134,
     .inv 200, .mul 73 162, .mul 187 26, .mul 187 140, .mul 168 204, .mul 188 151,
     .mul 188 172, .mul 201 207, .inv 189, .mul 209 161, .mul 201 174, .inv 208,
     .mul 212 211, .mul 1 166, .inv 192, .mul 215 44, .inv 216, .mul 194 213,
     .inv 218, .mul 194 131, .mul 196 214, .inv 221, .mul 222 72, .inv 223,
     .mul 222 180, .mul 38 225, .mul 9 197, .inv 227, .mul 202 228, .inv 229,
     .mul 230 73, .mul 199 231, .inv 232, .mul 9 203, .inv 234, .mul 220 235,
     .inv 236, .mul 237 203, .inv 238, .mul 217 219, .mul 205 240, .mul 199 241,
     .inv 242, .mul 206 183, .mul 29 244, .mul 224 206, .mul 219 243, .mul 210 233,
     .mul 29 248, .inv 245, .mul 250 249, .inv 246, .mul 6 239, .mul 210 253,
     .mul 38 254, .mul 226 251, .inv 256, .mul 257 255, .mul 247 258, .mul 224 165,
     .mul 252 260, .inv 251, .mul 243 258, .mul 184 263, .inv 259, .mul 265 264,
     .mul 262 266, .inv 267, .mul 259 268, .inv 269, .inv 241, .mul 151 261,
     .mul 270 272, .inv 273]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_xYxxYxxYXyXXy_xYYxxy :
    PresentsTrivialGroup (toRel ([(0, true), (1, false), (0, true), (0, true), (1, false), (0, true), (0, true), (1, false), (0, false), (1, true), (0, false), (0, false), (1, true)], [(0, true), (1, false), (1, false), (0, true), (0, true), (1, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_xYxxYxxYXyXXy_xYYxxy) (ix := 271) (iy := 274)
    (of_decide_eq_true rfl)

private def dag_YXXXyxx_YYYXXyyX : List NCStep :=
    [.conj [(1, false)] false true, .inv 3, .conj [(1, false)] true true, .conj [(1, false), (0, false)] false true, .inv 6, .conj [(1, false), (0, false)] true true,
     .inv 8, .conj [(1, false), (0, false), (0, false)] false true, .mul 3 10, .inv 11, .conj [(1, false), (0, false), (0, false)] true true, .mul 3 13,
     .inv 14, .conj [(1, false), (0, false), (0, false), (0, false)] false true, .mul 16 12, .mul 6 17, .inv 18, .conj [(1, false), (0, false), (0, false), (0, false)] true true,
     .mul 20 4, .mul 6 21, .inv 22, .conj [(1, false), (0, false), (0, false), (0, false), (1, true)] true true, .mul 6 24, .conj [(1, false), (0, false), (0, false), (0, false), (1, true), (0, true)] true true,
     .mul 26 1, .mul 25 27, .inv 28, .conj [(1, false), (1, false)] false true, .inv 30, .conj [(1, false), (1, false)] true true,
     .mul 32 29, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .inv 35, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .inv 37,
     .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] false true, .mul 34 39, .inv 40, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] false true, .mul 40 42, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] true true,
     .mul 34 44, .conj [(1, false), (1, false), (0, false)] false true, .mul 46 23, .inv 47, .conj [(1, false), (1, false), (0, false)] true true, .inv 49,
     .mul 31 41, .conj [(1, false), (1, false), (0, false), (0, false)] false true, .inv 51, .mul 53 52, .mul 31 36, .conj [(1, false), (1, false), (0, false), (0, false)] true true,
     .inv 55, .mul 57 56, .inv 58, .conj [(1, false), (1, false), (0, false), (0, false), (0, false)] false true, .inv 60, .conj [(1, false), (1, false), (0, false), (0, false), (0, false)] true true,
     .mul 62 55, .inv 63, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 66 50, .inv 67,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false)] false true, .mul 65 69, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (1, true)] false true, .mul 72 5, .mul 71 73,
     .inv 74, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (1, true)] true true, .mul 65 76, .conj [(1, false), (0, false), (1, false)] false true, .inv 78, .conj [(1, false), (0, false), (1, false)] true true,
     .mul 80 75, .conj [(1, false), (0, false), (1, false), (0, false)] false true, .inv 82, .conj [(1, false), (0, false), (1, false), (0, false)] true true, .conj [(1, false), (0, false), (1, false), (0, false), (0, false), (0, false)] true true, .mul 85 79,
     .conj [(1, false), (0, false), (1, false), (1, false)] false true, .mul 9 87, .conj [(1, false), (0, false), (1, false), (1, false)] true true, .mul 89 15, .conj [(1, false), (0, false), (1, false), (1, false), (1, false)] false true, .mul 91 8,
     .inv 92, .mul 49 93, .mul 94 81, .inv 95, .conj [(1, false), (0, false), (1, true)] false true, .mul 11 97,
     .conj [(1, false), (0, false), (1, true)] true true, .mul 88 99, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false)] false true, .mul 54 101, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false)] true true, .mul 103 61,
     .mul 102 104, .inv 105, .mul 11 7, .mul 107 83, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (0, false), (0, false), (1, true)] true true, .mul 109 108,
     .mul 102 110, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (1, false)] false true, .mul 15 112, .inv 113, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (1, false), (1, false)] false true, .mul 115 14,
     .mul 64 116, .inv 117, .mul 84 118, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (1, false), (1, false), (0, false)] false true, .mul 120 14, .mul 90 121,
     .inv 122, .conj [(1, false), (0, false), (1, false), (0, false), (0, false), (0, false), (1, false)] false true, .mul 23 124, .inv 125, .mul 29 126, .mul 126 114,
     .mul 33 128, .mul 127 60, .mul 129 123, .mul 5 130, .mul 127 106, .mul 8 133,
     .mul 77 132, .inv 135, .mul 130 11, .mul 100 137, .mul 130 19, .mul 98 139,
     .mul 134 111, .mul 37 131, .inv 142, .inv 138, .mul 6 144, .inv 145,
     .mul 130 140, .mul 14 141, .inv 148, .mul 142 90, .mul 150 148, .mul 136 70,
     .mul 149 152, .mul 145 88, .inv 154, .mul 151 119, .mul 143 156, .mul 154 78,
     .mul 146 48, .inv 157, .mul 153 34, .inv 161, .mul 153 96, .mul 158 163,
     .inv 164, .mul 145 162, .inv 166, .mul 167 22, .mul 164 49, .mul 164 68,
     .mul 155 170, .inv 169, .mul 28 159, .mul 159 59, .inv 174, .mul 159 165,
     .mul 168 125, .inv 177, .mul 86 171, .mul 146 179, .inv 180, .mul 161 160,
     .inv 182, .mul 162 137, .mul 45 184, .mul 162 139, .mul 43 186, .mul 162 147,
     .inv 188, .mul 165 166, .mul 94 183, .inv 190, .mul 192 191, .mul 2 193,
     .mul 175 172, .mul 172 178, .mul 176 166, .inv 197, .mul 198 196, .inv 199,
     .mul 171 181, .inv 201, .mul 202 155, .mul 156 203, .mul 178 200, .inv 173,
     .mul 206 205, .mul 28 207, .mul 28 195, .inv 208, .mul 210 209, .mul 1 211,
     .mul 38 204, .mul 198 213, .mul 2 214, .inv 194, .mul 216 215, .inv 217,
     .inv 212, .mul 167 218, .mul 1 220, .mul 219 221, .inv 222, .mul 194 223,
     .mul 185 200, .inv 225, .mul 226 45, .mul 1 227, .mul 219 228, .inv 229,
     .mul 43 230, .inv 187, .mul 232 231, .inv 233, .mul 1 234, .mul 219 235,
     .inv 236, .mul 189 224, .inv 238, .mul 239 237]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YXXXyxx_YYYXXyyX :
    PresentsTrivialGroup (toRel ([(1, false), (0, false), (0, false), (0, false), (1, true), (0, true), (0, true)], [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (1, true), (0, false)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YXXXyxx_YYYXXyyX) (ix := 240) (iy := 222)
    (of_decide_eq_true rfl)

private def dag_YXXyyxx_XYXYXYXYxyxyxy : List NCStep :=
    [.mul 1 2, .inv 3, .conj [(1, false)] false true, .inv 5, .conj [(1, false)] true true, .mul 3 7,
     .conj [(1, false), (0, false)] false true, .mul 3 9, .inv 10, .conj [(1, false), (0, false)] true true, .mul 12 4, .mul 5 13,
     .inv 14, .conj [(1, false), (0, false), (0, false)] false true, .mul 16 11, .mul 5 17, .inv 18, .conj [(1, false), (0, false), (0, false)] true true,
     .mul 20 6, .mul 10 21, .inv 22, .mul 11 19, .conj [(1, false), (0, false), (0, false), (1, true)] false true, .inv 24,
     .mul 26 25, .conj [(1, false), (0, false), (0, false), (1, true)] true true, .mul 28 11, .mul 27 29, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true)] true true, .mul 27 31,
     .inv 32, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false)] false true, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false)] true true, .mul 34 35, .inv 36, .mul 33 30,
     .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false)] false true, .mul 39 38, .inv 40, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false)] true true, .inv 42, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false)] false true,
     .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true)] false true, .mul 36 45, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true)] true true, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, true)] false true, .inv 48, .conj [(1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (0, false)] false true, .mul 8 51, .inv 52, .conj [(1, false), (1, false), (0, false), (0, false), (1, true)] true true, .mul 54 53, .mul 15 55,
     .inv 56, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (1, false)] false true, .mul 58 56, .inv 59, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (1, false), (0, false), (1, false), (0, true), (1, true)] false true, .mul 47 61,
     .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, false)] true true, .mul 63 62, .mul 46 64, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, false), (1, true)] true true, .mul 66 64, .mul 23 67,
     .inv 68, .mul 53 69, .mul 70 23, .inv 71, .mul 70 14, .mul 50 73,
     .inv 74, .mul 75 50, .mul 57 75, .inv 77, .mul 72 5, .conj [(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, false), (1, true), (1, true)] true true,
     .mul 80 79, .mul 18 81, .conj [(1, false), (1, false), (0, false), (0, false), (1, true), (0, false)] true true, .mul 83 14, .mul 84 44, .mul 85 37,
     .conj [(1, false), (1, false), (0, false), (0, false), (1, true), (0, false), (0, false)] true true, .mul 87 86, .mul 82 6, .conj [(1, false), (1, false), (0, false), (0, false), (1, true), (0, false), (0, false), (1, true)] true true, .mul 90 88, .inv 89,
     .mul 92 91, .mul 70 93, .mul 93 46, .inv 95, .mul 94 65, .inv 97,
     .mul 72 95, .mul 6 95, .inv 100, .mul 52 97, .inv 102, .mul 76 97,
     .inv 104, .inv 99, .mul 106 41, .mul 10 100, .inv 108, .mul 95 49,
     .mul 76 110, .inv 111, .mul 103 98, .mul 97 52, .mul 96 114, .inv 115,
     .mul 107 43, .mul 109 101, .inv 118, .mul 100 10, .mul 113 116, .inv 121,
     .mul 122 77, .mul 95 123, .mul 99 115, .mul 115 73, .inv 126, .inv 117,
     .mul 128 112, .mul 119 125, .inv 130, .mul 96 131, .inv 120, .mul 124 74,
     .mul 6 134, .mul 124 78, .inv 136, .inv 125, .mul 99 132, .mul 138 139,
     .mul 137 140, .inv 132, .inv 141, .inv 129, .mul 105 144, .mul 120 130,
     .mul 5 142, .mul 146 147, .inv 148, .mul 135 127, .mul 128 132, .mul 145 151,
     .mul 104 152, .mul 60 104, .mul 143 154, .inv 155, .mul 127 149, .inv 157,
     .mul 133 158, .inv 159, .mul 150 149, .inv 161, .mul 150 160, .mul 5 163,
     .mul 140 162, .inv 165, .mul 166 164, .inv 167, .mul 104 156, .inv 169,
     .mul 168 140, .mul 153 171, .inv 172, .mul 173 104, .mul 146 174, .inv 175,
     .mul 104 176, .mul 170 177]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YXXyyxx_XYXYXYXYxyxyxy :
    PresentsTrivialGroup (toRel ([(1, false), (0, false), (0, false), (1, true), (1, true), (0, true), (0, true)], [(0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, false), (1, false), (0, true), (1, true), (0, true), (1, true), (0, true), (1, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YXXyyxx_XYXYXYXYxyxyxy) (ix := 178) (iy := 146)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YYYxxYXXX : List NCStep :=
    [.inv 2, .conj [(1, false)] true true, .conj [(1, false), (1, false)] true true, .inv 5, .conj [(1, false), (1, false), (1, false)] false true, .inv 7,
     .conj [(1, false), (1, false), (1, false)] true true, .inv 9, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 7 11, .inv 12, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] true true,
     .mul 7 14, .mul 1 3, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 17 16, .mul 7 18, .conj [(1, false), (1, false), (1, false), (0, true)] false true,
     .inv 20, .conj [(1, false), (1, false), (1, false), (0, true)] true true, .mul 22 10, .mul 21 23, .inv 24, .conj [(1, false), (1, false), (1, false), (0, true), (0, true)] false true,
     .inv 26, .mul 10 25, .conj [(1, false), (1, false), (1, false), (0, true), (0, true)] true true, .mul 29 28, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] false true, .inv 31,
     .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] true true, .inv 33, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false)] true true, .mul 35 34, .mul 31 36, .inv 37,
     .mul 2 6, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false), (0, false)] false true, .mul 40 39, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false), (0, false)] true true, .mul 42 34, .inv 41,
     .mul 44 43, .inv 45, .conj [(1, false), (1, false), (1, false), (1, false), (0, true)] false true, .inv 47, .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] true true,
     .inv 50, .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false)] false true, .mul 49 52, .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false)] true true, .mul 54 51, .mul 49 55,
     .inv 56, .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false), (0, false)] false true, .mul 58 4, .mul 53 59, .inv 60, .mul 59 10,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false), (0, false)] true true, .mul 63 51, .inv 62, .mul 65 64, .inv 66, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (0, true)] false true,
     .mul 46 68, .inv 69, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 71, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] true true,
     .mul 71 74, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 71 76, .inv 77, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true)] false true, .inv 79,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (0, true)] false true, .mul 67 81, .inv 82, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] false true, .mul 84 9, .mul 67 85,
     .inv 86, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false)] true true, .mul 71 88, .inv 89, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] false true, .mul 91 72,
     .inv 92, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (0, true)] true true, .mul 94 90, .mul 93 95, .inv 96, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, false), (0, true), (0, true)] false true,
     .mul 13 98, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, false)] true true, .mul 80 100, .inv 101, .mul 15 8, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, false), (0, false), (0, false)] false true,
     .mul 104 103, .mul 105 78, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (1, false), (0, false), (0, false)] true true, .mul 107 102, .inv 106, .mul 109 108,
     .inv 110, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] false true, .mul 112 90, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] true true, .mul 114 78, .inv 113,
     .mul 116 115, .inv 117, .mul 19 32, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] false true, .mul 120 112, .inv 119,
     .mul 122 121, .mul 78 118, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] true true, .mul 125 124, .mul 122 126, .inv 127,
     .mul 20 70, .conj [(1, false), (1, false), (1, false), (0, true), (1, false), (1, false)] true true, .mul 130 27, .inv 129, .mul 132 131, .mul 45 38,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (0, true)] false true, .mul 135 134, .inv 136, .mul 136 37, .inv 138, .mul 24 66,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (0, true), (1, false)] false true, .mul 141 140, .mul 139 142, .conj [(1, false), (1, false), (1, false), (0, true), (1, true)] true true, .mul 144 61, .mul 26 145,
     .mul 99 92, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (1, false)] false true, .mul 148 147, .mul 146 56, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (1, false), (1, false), (0, true)] false true, .inv 150,
     .mul 152 151, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (1, false), (1, false), (0, true), (0, true)] false true, .mul 154 150, .inv 155, .mul 30 136, .mul 157 37,
     .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] false true, .mul 159 158, .mul 156 160, .inv 161, .mul 162 57, .inv 163,
     .mul 162 153, .mul 162 50, .mul 162 67, .mul 165 162, .mul 128 168, .inv 166,
     .mul 170 123, .inv 167, .mul 24 172, .mul 172 26, .mul 10 174, .mul 161 149,
     .mul 83 176, .inv 177, .inv 169, .mul 179 128, .mul 179 117, .mul 83 181,
     .mul 162 179, .mul 49 171, .mul 170 31, .mul 30 173, .mul 173 146, .mul 137 187,
     .inv 188, .mul 12 175, .inv 190, .mul 175 20, .mul 172 87, .mul 172 99,
     .mul 75 172, .mul 143 180, .inv 182, .mul 197 79, .mul 111 198, .mul 183 97,
     .mul 183 89, .mul 170 201, .inv 202, .inv 184, .inv 186, .mul 133 205,
     .mul 188 164, .mul 191 203, .mul 33 192, .mul 73 193, .inv 210, .mul 194 204,
     .mul 47 212, .inv 195, .mul 33 214, .inv 209, .mul 216 215, .inv 217,
     .mul 214 178, .inv 219, .inv 196, .mul 221 209, .mul 197 220, .inv 223,
     .mul 185 224, .mul 208 225, .inv 226, .inv 199, .mul 101 220, .mul 228 229,
     .mul 200 218, .mul 207 231, .mul 202 12, .mul 166 233, .inv 206, .mul 173 235,
     .inv 236, .inv 234, .mul 238 188, .inv 239, .mul 208 185, .mul 216 237,
     .inv 242, .mul 211 223, .inv 244, .mul 181 227, .mul 245 246, .mul 161 222,
     .mul 245 248, .inv 249, .mul 213 240, .mul 48 251, .mul 220 247, .inv 253,
     .mul 254 252, .mul 241 247, .inv 256, .mul 257 255, .inv 258, .mul 250 259,
     .mul 224 195, .mul 3 261, .mul 230 247, .mul 224 263, .mul 262 264, .inv 265,
     .mul 260 266, .mul 232 267, .inv 268, .mul 137 243, .mul 269 270, .inv 271,
     .mul 272 188, .mul 243 273, .inv 274, .mul 189 275, .inv 276, .inv 267,
     .mul 278 277]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YYYxxYXXX :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false), (0, false), (0, false)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YYYxxYXXX) (ix := 279) (iy := 188)
    (of_decide_eq_true rfl)

private def dag_YYYxxyX_XyxYxyXyyX : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .inv 6, .conj [(1, false)] true true,
     .mul 8 7, .inv 9, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] false true, .inv 12, .conj [(1, false), (1, false), (1, false)] true true,
     .mul 14 13, .inv 15, .conj [(1, false), (1, false), (1, false), (0, true)] false true, .mul 17 5, .mul 14 18, .conj [(1, false), (1, false), (1, false), (0, true)] true true,
     .mul 20 5, .mul 11 21, .inv 22, .mul 5 23, .conj [(1, false), (1, false), (1, false), (0, true), (0, true)] false true, .inv 24,
     .mul 26 25, .inv 27, .conj [(1, false), (1, false), (1, false), (0, true), (0, true)] true true, .mul 29 28, .inv 30, .conj [(0, false)] false true,
     .conj [(0, false), (1, true)] false true, .inv 33, .conj [(0, false), (1, true)] true true, .conj [(0, false), (1, true), (0, true), (1, false)] false true, .mul 35 36, .inv 37,
     .conj [(0, false), (1, true), (0, true), (1, false)] true true, .mul 39 38, .mul 33 40, .inv 41, .mul 38 42, .conj [(0, false), (1, true), (0, true), (1, false), (0, true)] false true,
     .inv 43, .mul 45 44, .inv 46, .conj [(0, false), (1, true), (0, true), (1, false), (0, true), (1, true), (0, false)] false true, .mul 48 34, .mul 22 49,
     .inv 50, .conj [(1, false), (1, false), (1, false), (1, false), (0, true)] true true, .mul 52 10, .mul 12 53, .inv 54, .mul 10 55,
     .inv 56, .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, true)] false true, .mul 57 58, .inv 59, .mul 6 3, .mul 61 28,
     .conj [(1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (1, true)] true true, .mul 63 60, .inv 62, .mul 65 64, .inv 66, .conj [(1, false), (0, false)] true true,
     .mul 68 13, .mul 32 69, .inv 70, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 72, .conj [(1, false), (1, false), (0, false)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, true)] true true, .mul 75 16, .mul 72 76, .inv 77, .conj [(1, false), (1, false), (1, false), (0, false)] true true, .mul 79 73,
     .mul 74 80, .conj [(1, false), (1, false), (1, false), (0, false), (1, true)] false true, .inv 82, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (1, false), (0, true), (1, true), (0, false)] false true, .mul 84 83, .inv 85,
     .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (1, false), (0, true), (1, true), (0, false), (1, false)] false true, .mul 87 78, .mul 86 88, .inv 89, .mul 81 90, .inv 91,
     .mul 91 91, .inv 93, .mul 94 92, .inv 95, .mul 6 93, .inv 97,
     .mul 98 60, .mul 1 96, .inv 100, .mul 96 71, .mul 99 92, .mul 4 103,
     .inv 104, .mul 92 105, .inv 106, .mul 107 67, .mul 22 108, .mul 102 51,
     .inv 110, .mul 19 104, .mul 19 96, .mul 95 47, .mul 113 112, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (1, false), (0, true), (1, true), (0, false), (1, false), (0, true)] true true,
     .mul 116 115, .inv 114, .mul 118 117, .inv 119, .mul 51 120, .inv 121,
     .mul 109 31, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (0, true)] false true, .inv 123, .mul 125 124, .inv 126, .mul 111 101,
     .mul 128 93, .mul 129 127, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, true), (0, true), (0, true), (1, true), (0, false), (1, false)] false true, .inv 130, .mul 132 131, .inv 133,
     .mul 51 134, .mul 122 135, .inv 136, .mul 91 137]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxxyX_XyxYxyXyyX :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (0, true), (1, true), (0, false)], [(0, false), (1, true), (0, true), (1, false), (0, true), (1, true), (0, false), (1, true), (1, true), (0, false)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxxyX_XyxYxyXyyX) (ix := 138) (iy := 91)
    (of_decide_eq_true rfl)

private def dag_YYYYXyyyx_YYXyxxxyX : List NCStep :=
    [.conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .inv 4, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false)] false true,
     .inv 8, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true, .mul 8 10, .inv 11, .conj [(1, false), (1, false), (0, false)] false true, .mul 4 13,
     .inv 14, .conj [(1, false), (1, false), (0, false), (1, true)] true true, .mul 4 16, .inv 17, .conj [(1, false), (1, false), (0, false), (1, true), (0, true)] false true, .mul 19 5,
     .mul 17 20, .conj [(1, false), (1, false), (0, false), (1, true), (0, true)] true true, .mul 17 22, .inv 23, .conj [(1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] false true, .mul 25 18,
     .mul 23 26, .conj [(1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] true true, .mul 23 28, .conj [(1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (0, true)] false true, .mul 30 24, .mul 29 31,
     .conj [(1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (0, true), (1, true)] false true, .mul 33 2, .mul 29 34, .inv 35, .mul 7 36, .mul 37 32,
     .inv 38, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] false true, .mul 40 42, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true)] true true,
     .mul 40 44, .inv 45, .mul 3 15, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true)] true true, .mul 48 47, .mul 43 49,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] false true, .mul 52 9, .mul 11 53, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] true true, .mul 11 55,
     .inv 56, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] false true, .mul 58 12, .mul 56 59, .inv 60, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] true true,
     .mul 56 62, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (0, true)] false true, .mul 64 57, .mul 63 65, .conj [(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (0, true), (1, true)] false true, .mul 67 6,
     .mul 63 68, .inv 69, .mul 41 70, .mul 71 66, .inv 72, .mul 38 27,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true)] true true, .mul 75 74, .mul 45 76, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] false true, .mul 78 46, .mul 39 79,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true)] true true, .mul 39 81, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (0, true)] false true, .mul 83 38, .mul 82 84, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (0, true), (1, true)] false true,
     .mul 86 7, .mul 82 87, .inv 88, .mul 51 89, .mul 90 85, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false)] true true, .mul 92 93, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true, .mul 92 95, .inv 96, .mul 97 94,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, false), (1, true), (0, true)] false true, .mul 99 98, .mul 100 50, .mul 101 14, .inv 102, .mul 4 103,
     .mul 104 61, .mul 104 54, .mul 105 73, .mul 21 107, .mul 27 108, .mul 77 108,
     .mul 51 106, .mul 106 91, .mul 38 109, .inv 110, .inv 111, .mul 115 90,
     .mul 115 116, .mul 112 80, .inv 118, .mul 113 41, .mul 115 117, .inv 120,
     .mul 114 119, .mul 121 82, .mul 115 124, .mul 122 122, .inv 126, .inv 125,
     .mul 127 120, .inv 129, .mul 130 3, .mul 128 131, .inv 131, .inv 132,
     .mul 125 131, .inv 135, .mul 1 136, .inv 137, .mul 123 138, .mul 136 139,
     .inv 140, .mul 141 132, .mul 133 140, .inv 143, .mul 132 144, .mul 125 145,
     .mul 138 142, .mul 123 147, .inv 146, .mul 149 148]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYYXyyyx_YYXyxxxyX :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (0, true)], [(1, false), (1, false), (0, false), (1, true), (0, true), (0, true), (0, true), (1, true), (0, false)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYYXyyyx_YYXyxxxyX) (ix := 150) (iy := 134)
    (of_decide_eq_true rfl)

private def dag_YYxYXX_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (0, true), (1, false)] true true, .conj [(1, false), (1, false), (0, true), (1, false), (0, false)] true true, .mul 6 1, .mul 5 7,
     .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 8 10, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 4 12, .inv 13,
     .mul 8 14, .inv 15, .mul 15 15, .inv 17, .mul 18 11, .mul 14 19,
     .mul 18 16, .inv 21, .mul 22 15, .mul 20 9, .mul 15 23, .mul 15 25,
     .mul 26 5, .mul 15 27, .inv 28, .mul 29 13, .mul 3 30, .inv 31,
     .mul 31 20, .mul 2 33, .inv 34, .mul 35 2, .mul 31 35, .mul 37 32,
     .mul 33 38, .inv 39, .mul 37 24, .inv 41, .mul 32 39, .mul 42 43,
     .inv 44, .mul 45 40, .mul 36 46, .inv 43, .mul 48 47, .mul 32 49,
     .mul 48 50, .inv 51, .mul 47 52, .inv 53, .mul 54 36]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxYXX_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (1, false), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxYXX_YYYYYYYYXyyyyyyyx) (ix := 55) (iy := 39)
    (of_decide_eq_true rfl)

private def dag_YYYxxyX_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] false true, .inv 5, .conj [(1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (0, true)] false true,
     .mul 5 8, .conj [(1, false), (1, false), (1, false), (0, true)] true true, .mul 5 10, .conj [(1, false), (1, false), (1, false), (0, true), (0, true)] true true, .mul 12 6, .mul 9 13,
     .inv 14, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, true)] true true, .mul 16 1, .mul 9 17, .inv 18, .conj [(1, false), (1, false), (1, false), (1, false)] true true,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 21, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 23 19, .mul 11 24, .inv 25,
     .mul 15 26, .mul 27 11, .mul 27 28, .mul 27 29, .mul 27 30, .mul 27 31,
     .mul 27 32, .mul 27 33, .mul 6 27, .inv 35, .inv 34, .mul 37 36,
     .inv 38, .mul 7 35, .mul 35 22, .inv 40, .mul 20 41, .inv 43,
     .mul 39 44, .mul 4 45, .mul 20 39, .mul 46 47, .inv 48, .mul 39 42,
     .mul 46 20, .mul 50 49, .mul 52 51, .mul 35 53, .inv 54, .mul 52 4,
     .mul 38 56, .mul 55 55, .inv 58, .mul 57 55, .inv 60, .mul 61 38,
     .mul 3 62, .mul 3 59, .inv 63, .mul 65 64, .mul 35 66, .mul 59 67,
     .mul 38 68, .inv 66, .mul 38 54, .mul 70 71, .mul 69 72, .mul 38 55,
     .inv 73, .mul 75 74]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxxyX_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (0, true), (1, true), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxxyX_YYYYYYYYXyyyyyyyx) (ix := 76) (iy := 54)
    (of_decide_eq_true rfl)

private def dag_YYXYYxx_YYYYYYYYXyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .conj [(1, false), (1, false)] true true, .inv 5, .conj [(1, false), (1, false), (0, false), (1, false), (1, false), (0, true)] true true, .mul 7 6,
     .mul 4 8, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .inv 11, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 9 13,
     .inv 14, .mul 14 14, .inv 16, .mul 17 10, .mul 17 15, .inv 19,
     .mul 20 14, .mul 14 21, .mul 18 12, .mul 14 22, .mul 24 4, .mul 14 25,
     .inv 26, .mul 3 27, .inv 28, .mul 28 18, .inv 30, .mul 30 28,
     .inv 32, .mul 23 33, .mul 28 34, .inv 35, .mul 29 36, .mul 36 37,
     .mul 38 31, .mul 1 39, .inv 37, .inv 40, .mul 42 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXYYxx_YYYYYYYYXyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (1, false), (1, false), (0, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXYYxx_YYYYYYYYXyyyyyyyx) (ix := 43) (iy := 41)
    (of_decide_eq_true rfl)

private def dag_YYYXyyx_YYXXXXyxxx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false)] true true, .inv 7,
     .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .inv 10, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 9 12, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] false true,
     .mul 14 5, .mul 9 15, .inv 16, .conj [(1, false), (1, false), (1, false), (0, false), (1, true), (1, true)] true true, .mul 18 5, .inv 19,
     .conj [(1, false), (1, false), (0, false)] false true, .mul 6 21, .conj [(1, false), (1, false), (0, false)] true true, .mul 6 23, .inv 24, .conj [(1, false), (1, false), (0, false), (0, false)] false true,
     .mul 26 8, .mul 22 27, .inv 28, .mul 8 29, .conj [(1, false), (1, false), (0, false), (0, false), (0, false)] false true, .mul 31 25,
     .inv 30, .mul 33 32, .inv 34, .mul 25 35, .inv 36, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, true)] false true,
     .mul 38 20, .mul 37 39, .inv 40, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, true)] true true, .mul 42 20, .mul 24 43,
     .inv 44, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, true), (0, true)] false true, .mul 46 25, .mul 16 47, .inv 48, .mul 11 49,
     .inv 50, .mul 50 9, .mul 13 50, .mul 51 41, .mul 20 45, .conj [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, true), (0, true)] true true,
     .mul 56 55, .mul 16 57, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 50 53, .mul 60 53, .mul 61 53,
     .mul 62 53, .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] true true, .inv 63, .mul 65 64, .inv 66, .mul 51 67,
     .inv 68, .mul 50 66, .mul 69 54, .mul 70 19, .mul 70 45, .inv 73,
     .mul 53 71, .mul 58 74, .mul 69 76, .inv 77, .mul 10 78, .mul 52 72,
     .mul 75 34, .mul 81 79, .mul 72 17, .inv 80, .mul 84 50, .mul 67 81,
     .inv 86, .mul 82 59, .mul 85 88, .mul 83 51, .mul 67 90, .mul 89 87,
     .mul 80 92, .mul 91 93, .inv 94, .mul 95 91, .mul 80 96, .mul 96 97,
     .mul 92 87, .inv 99, .mul 100 87]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXyyx_YYXXXXyxxx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (0, true)], [(1, false), (1, false), (0, false), (0, false), (0, false), (0, false), (1, true), (0, true), (0, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXyyx_YYXXXXyxxx) (ix := 101) (iy := 98)
    (of_decide_eq_true rfl)

private def dag_YYxyXX_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false), (1, false), (0, true)] true true, .inv 4, .conj [(1, false), (1, false), (0, true), (1, true)] true true, .conj [(1, false), (1, false), (0, true), (1, true), (0, false)] true true, .mul 7 1,
     .mul 6 8, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 9 10, .inv 11, .mul 5 11, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .inv 13, .mul 15 14, .inv 16, .mul 17 12, .mul 9 18, .inv 19,
     .mul 20 9, .mul 19 19, .mul 19 22, .mul 19 23, .mul 19 24, .mul 19 25,
     .mul 19 26, .mul 27 6, .mul 19 28, .inv 29, .mul 30 21, .mul 3 31,
     .inv 32, .mul 32 17, .mul 2 34, .inv 35, .mul 36 2, .mul 32 36,
     .mul 38 33, .mul 34 39, .inv 40, .mul 33 40, .inv 42, .mul 43 41,
     .mul 44 37]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxyXX_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (1, true), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxyXX_YYYYYYYYYXyyyyyyyyx) (ix := 45) (iy := 40)
    (of_decide_eq_true rfl)

private def dag_YYxYXX_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false)] true true, .conj [(1, false), (1, false)] false true, .conj [(1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (0, true), (1, false)] true true, .conj [(1, false), (1, false), (0, true), (1, false), (0, false)] true true,
     .mul 8 1, .mul 7 9, .conj [(1, false), (1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 10 12, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 6 14, .inv 15, .mul 10 16, .inv 17, .mul 17 17, .inv 19,
     .mul 20 13, .mul 16 21, .mul 20 18, .inv 23, .mul 24 17, .mul 22 11,
     .inv 26, .mul 17 25, .mul 17 28, .mul 17 29, .mul 30 7, .mul 17 31,
     .inv 32, .mul 33 15, .mul 3 34, .inv 35, .mul 35 22, .mul 2 37,
     .inv 38, .mul 39 2, .mul 4 35, .mul 35 39, .inv 41, .mul 27 43,
     .inv 44, .mul 45 5, .mul 42 36, .mul 37 47, .mul 42 43, .inv 49,
     .mul 36 48, .mul 50 51, .inv 52, .mul 53 46, .mul 40 54, .inv 51,
     .mul 56 55, .mul 36 57, .mul 56 58, .inv 59, .mul 55 60, .inv 61,
     .mul 62 40]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYxYXX_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, true), (1, false), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYxYXX_YYYYYYYYYXyyyyyyyyx) (ix := 63) (iy := 48)
    (of_decide_eq_true rfl)

private def dag_YYYxyXX_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .conj [(1, false)] false true, .conj [(1, false), (1, false), (1, false), (0, true)] true true, .inv 5, .conj [(1, false), (1, false), (1, false), (0, true), (1, true)] true true, .conj [(1, false), (1, false), (1, false), (0, true), (1, true), (0, false)] true true,
     .mul 8 1, .mul 7 9, .conj [(1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 10 11, .inv 12, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .mul 6 12, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 15, .mul 17 16, .inv 18, .mul 19 13,
     .mul 10 20, .inv 21, .mul 22 10, .mul 21 21, .mul 21 24, .mul 21 25,
     .mul 21 26, .mul 21 27, .mul 21 28, .mul 29 7, .mul 21 30, .inv 31,
     .mul 32 23, .mul 3 33, .inv 34, .mul 32 30, .mul 34 19, .mul 2 37,
     .inv 36, .inv 38, .mul 4 34, .mul 34 40, .mul 42 35, .mul 37 43,
     .inv 44, .mul 35 44, .inv 46, .mul 44 41, .mul 39 48, .mul 47 45,
     .mul 49 14, .mul 3 51, .inv 52, .mul 50 53]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxyXX_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (1, true), (0, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxyXX_YYYYYYYYYXyyyyyyyyx) (ix := 54) (iy := 44)
    (of_decide_eq_true rfl)

private def dag_YYYxxYX_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.conj [(1, false)] false true, .conj [(1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false)] false true, .conj [(1, false), (1, false), (1, false)] true true, .conj [(1, false), (1, false), (1, false), (0, true)] true true, .conj [(1, false), (1, false), (1, false), (0, true), (0, true)] true true,
     .inv 8, .conj [(1, false), (1, false), (1, false), (0, true), (0, true), (1, false)] true true, .mul 10 1, .inv 11, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 13,
     .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 15 12, .mul 7 16, .inv 17, .mul 9 18, .mul 19 7,
     .mul 19 20, .mul 19 21, .mul 19 22, .mul 19 23, .mul 19 24, .mul 19 25,
     .mul 19 26, .mul 19 27, .inv 28, .mul 5 19, .mul 6 28, .inv 30,
     .inv 31, .mul 4 28, .mul 29 32, .mul 32 14, .inv 34, .mul 3 28,
     .inv 38, .inv 35, .mul 40 33, .mul 36 39, .mul 29 42, .mul 28 41,
     .inv 43, .mul 45 29, .mul 45 37, .inv 47, .mul 29 40, .mul 49 48,
     .mul 50 46, .mul 32 51, .mul 50 3, .mul 44 29, .mul 32 54, .mul 55 55,
     .inv 56, .mul 55 32, .mul 57 52, .inv 59, .mul 55 60, .inv 61,
     .mul 53 56, .mul 58 63, .mul 55 64, .mul 29 65, .mul 62 52, .inv 67,
     .mul 68 63, .mul 55 69, .inv 70, .mul 66 71, .mul 29 52, .inv 72,
     .mul 74 73]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYxxYX_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, true), (0, true), (1, false), (0, false)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYxxYX_YYYYYYYYYXyyyyyyyyx) (ix := 75) (iy := 55)
    (of_decide_eq_true rfl)

private def dag_YYXXyx_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false)] false true, .conj [(1, false), (1, false)] false true, .inv 7,
     .conj [(1, false), (1, false)] true true, .mul 9 8, .conj [(1, false), (1, false), (0, false)] false true, .mul 11 5, .mul 9 12, .inv 13,
     .conj [(1, false), (1, false), (0, false)] true true, .mul 15 5, .mul 9 16, .inv 17, .mul 5 18, .inv 19,
     .conj [(1, false), (1, false), (0, false), (0, false), (1, true)] false true, .mul 4 21, .inv 22, .conj [(1, false), (1, false), (0, false), (0, false), (1, true)] true true, .mul 24 23, .mul 20 25,
     .conj [(1, false), (1, false), (1, false), (1, false)] false true, .inv 27, .conj [(1, false), (1, false), (1, false), (1, false)] true true, .mul 29 28, .inv 30, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true,
     .inv 32, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 34 18, .inv 35, .mul 36 36, .mul 36 37,
     .mul 36 38, .mul 36 39, .mul 36 40, .mul 36 41, .mul 41 10, .mul 36 43,
     .mul 36 44, .inv 42, .mul 46 45, .inv 47, .mul 14 46, .mul 46 17,
     .inv 44, .mul 51 43, .mul 8 52, .inv 53, .mul 5 49, .inv 55,
     .mul 27 51, .mul 53 48, .inv 57, .mul 27 54, .mul 59 60, .inv 61,
     .inv 60, .mul 63 31, .mul 58 50, .mul 6 62, .inv 66, .mul 56 65,
     .mul 63 33, .inv 69, .mul 53 62, .inv 71, .inv 68, .mul 64 72,
     .inv 74, .mul 1 75, .mul 61 75, .mul 75 77, .inv 78, .mul 73 26,
     .inv 80, .mul 22 76, .inv 82, .inv 77, .mul 79 84, .mul 83 81,
     .inv 86, .mul 87 70, .mul 5 88, .inv 89, .mul 67 77, .mul 75 91,
     .inv 92, .inv 85, .mul 60 90, .mul 94 95, .inv 96, .mul 93 97,
     .inv 98, .mul 99 1]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYXXyx_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (0, false), (0, false), (1, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYXXyx_YYYYYYYYYXyyyyyyyyx) (ix := 100) (iy := 84)
    (of_decide_eq_true rfl)

private def dag_YYYXXyx_YYYYYYYYYXyyyyyyyyx : List NCStep :=
    [.inv 1, .mul 2 3, .inv 4, .conj [(1, false), (1, false), (1, false)] false true, .inv 6, .conj [(1, false), (1, false), (1, false)] true true,
     .mul 8 7, .conj [(1, false), (1, false), (1, false), (0, false)] false true, .mul 10 5, .mul 8 11, .inv 12, .conj [(1, false), (1, false), (1, false), (0, false)] true true,
     .mul 14 5, .mul 8 15, .inv 16, .conj [(1, false), (1, false), (1, false), (0, false), (0, false)] false true, .mul 4 18, .mul 5 17,
     .inv 20, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] false true, .mul 4 22, .inv 23, .conj [(1, false), (1, false), (1, false), (0, false), (0, false), (1, true)] true true, .mul 25 24,
     .mul 21 26, .inv 27, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .inv 29, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] true true, .mul 31 30,
     .inv 32, .conj [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false)] false true, .mul 34 17, .inv 35, .mul 36 36, .mul 36 37,
     .mul 36 38, .mul 36 39, .mul 36 40, .inv 41, .mul 13 42, .mul 42 16,
     .mul 41 9, .mul 36 45, .mul 5 43, .inv 47, .inv 46, .mul 49 40,
     .mul 49 45, .mul 7 51, .inv 52, .mul 29 49, .mul 52 50, .mul 52 6,
     .inv 54, .mul 29 53, .mul 57 58, .inv 59, .inv 58, .mul 61 33,
     .mul 55 12, .mul 19 63, .mul 55 44, .inv 65, .inv 56, .mul 57 66,
     .mul 60 68, .mul 48 65, .inv 69, .mul 23 71, .inv 70, .inv 72,
     .mul 52 60, .mul 74 28, .inv 76, .mul 60 62, .inv 78, .mul 73 77,
     .mul 75 79, .inv 80, .mul 52 82, .inv 81, .mul 64 80, .mul 83 85,
     .inv 86, .mul 80 87, .mul 74 88, .mul 86 89, .inv 90, .mul 67 86,
     .mul 56 86, .inv 93, .mul 67 92, .mul 94 95, .mul 91 96, .mul 95 96,
     .inv 97, .mul 99 98]

set_option maxRecDepth 4000 in
theorem presentsTrivialGroup_YYYXXyx_YYYYYYYYYXyyyyyyyyx :
    PresentsTrivialGroup (toRel ([(1, false), (1, false), (1, false), (0, false), (0, false), (1, true), (0, true)], [(1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (1, false), (0, false), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (1, true), (0, true)])) :=
  presentsTrivialGroup_of_checkNCDagT (steps := dag_YYYXXyx_YYYYYYYYYXyyyyyyyyx) (ix := 100) (iy := 84)
    (of_decide_eq_true rfl)

end TrivialGroupCertificates
