import Bluepug.FastWords
import Bluepug.Invariant

/-! Every reduced word of length at most four with coprime exponent sums is the image of a generator under an automorphism. -/
namespace PrimitiveShort

open AC Bluepug Function Matrix

def allLetters4 : List (Fin 2 × Bool) :=
  [(0, false), (0, true), (1, false), (1, true)]

theorem mem_allLetters4 (x : Fin 2 × Bool) : x ∈ allLetters4 := by
  rcases x with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

def wordsUpTo : ℕ → List LW
  | 0 => [[]]
  | n + 1 => [[]] ++ allLetters4.flatMap (fun a => (wordsUpTo n).map (a :: ·))

theorem mem_wordsUpTo {L : LW} : ∀ {n : ℕ}, L.length ≤ n → L ∈ wordsUpTo n := by
  induction L with
  | nil =>
    intro n _
    cases n <;> simp [wordsUpTo]
  | cons a rest ih =>
    intro n hlen
    cases n with
    | zero => simp at hlen
    | succ n =>
      have hrest : rest ∈ wordsUpTo n := ih (by simp at hlen; omega)
      simp only [wordsUpTo, List.singleton_append, List.mem_cons, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨a, mem_allLetters4 a, rest, hrest, rfl⟩

def isReducedLW : LW → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => !cancels a b && isReducedLW (b :: rest)

def expSumLW (i : Fin 2) : LW → ℤ
  | [] => 0
  | (j, s) :: rest => (if j = i then (if s then 1 else -1) else 0) + expSumLW i rest

theorem expSumLW_eq_expSum (i : Fin 2) (L : LW) :
    expSumLW i L = expSum i (FreeGroup.mk L) := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
    rcases x with ⟨j, s⟩
    change (if j = i then (if s then (1 : ℤ) else -1) else 0) + expSumLW i rest =
      expSum i (FreeGroup.mk ([ (j, s) ] ++ rest))
    rw [← FreeGroup.mul_mk, expSum_mul, ← ih]
    congr 1
    cases s
    · change (if j = i then (-1 : ℤ) else 0) = expSum i (FreeGroup.of j)⁻¹
      rw [expSum_inv, expSum_of]; split_ifs <;> simp
    · change (if j = i then (1 : ℤ) else 0) = expSum i (FreeGroup.of j)
      rw [expSum_of]

theorem isReducedLW_toWord (w : Word 2) : isReducedLW w.toWord = true := by
  have hred : FreeGroup.IsReduced w.toWord := FreeGroup.isReduced_toWord
  generalize w.toWord = L at hred
  induction L with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      have hch := List.isChain_cons_cons.mp hred
      cases ha : (a.1 == b.1)
      · simp [isReducedLW, cancels, ha, ih hch.2]
      · have heq2 : a.2 = b.2 := hch.1 (beq_iff_eq.mp ha)
        simp [isReducedLW, cancels, ha, heq2, ih hch.2]

private abbrev F := Word 2
private def x : F := FreeGroup.of 0
private def y : F := FreeGroup.of 1

private def images (w : LW) : (Fin 2 → F) × (Fin 2 → F) := Id.run do
  let i : Fin 2 := if w.countP (fun a => a.1 == 0) = 1 then 0 else 1
  let j : Fin 2 := if i = 0 then 1 else 0
  let before := w.takeWhile (fun a => a.1 != i)
  let rest := w.dropWhile (fun a => a.1 != i)
  let after := rest.drop 1
  let rename (l : LW) : LW := l.map (fun a => (1, a.2))
  let t : F := (FreeGroup.mk (rename before))⁻¹ * x * (FreeGroup.mk (rename after))⁻¹
  let inverseLetter : F := if (rest.head?.map Prod.snd).getD true then t else t⁻¹
  return (![FreeGroup.mk w, FreeGroup.of j], fun k => if k = i then inverseLetter else y)

private def leftMap (w : LW) : F →* F := FreeGroup.lift (images w).1
private def rightMap (w : LW) : F →* F := FreeGroup.lift (images w).2

private def twoSided (w : LW) : Bool :=
  let f := leftMap w
  let g := rightMap w
  decide (g (f x) = x ∧ g (f y) = y ∧ f (g x) = x ∧ f (g y) = y)

private def eligible (w : LW) : Bool :=
  isReducedLW w && decide (Nat.gcd (expSumLW 0 w).natAbs (expSumLW 1 w).natAbs = 1)

private theorem all_short :
    ((wordsUpTo 4).filter eligible).all twoSided = true := by decide +kernel

private theorem comp_id_of_generators (f g : F →* F)
    (hx : g (f x) = x) (hy : g (f y) = y) : g.comp f = MonoidHom.id F := by
  apply FreeGroup.ext_hom
  intro i
  fin_cases i
  · exact hx
  · exact hy

theorem primitive_of_length_le_four (w : F) (hlen : w.toWord.length ≤ 4)
    (hcop : Nat.gcd (expSum 0 w).natAbs (expSum 1 w).natAbs = 1) :
    ∃ φ : F ≃* F, φ (FreeGroup.of 0) = w := by
  have helig : eligible w.toWord = true := by
    simp only [eligible, isReducedLW_toWord w, Bool.true_and, decide_eq_true_eq,
      expSumLW_eq_expSum, FreeGroup.mk_toWord]
    exact hcop
  have h := List.all_eq_true.mp all_short w.toWord (List.mem_filter.mpr ⟨mem_wordsUpTo hlen, helig⟩)
  simp only [twoSided, decide_eq_true_eq] at h
  rcases h with ⟨hx, hy, hx', hy'⟩
  let f := leftMap w.toWord
  let g := rightMap w.toWord
  let e : F ≃* F := {
    toFun := f
    invFun := g
    left_inv := fun z => DFunLike.congr_fun (comp_id_of_generators f g hx hy) z
    right_inv := fun z => DFunLike.congr_fun (comp_id_of_generators g f hx' hy') z
    map_mul' := f.map_mul' }
  refine ⟨e, ?_⟩
  change (FreeGroup.lift (images w.toWord).1) (FreeGroup.of 0) = w
  rw [FreeGroup.lift_apply_of]
  exact FreeGroup.mk_toWord

end PrimitiveShort
