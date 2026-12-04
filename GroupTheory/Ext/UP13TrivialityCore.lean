import Ext.BSCollinsFL17

/-!
# `Ext.UP13TrivialityCore` — Kernel-Verified `UP-13` Normal-Closure DAG Checker (`PosMap α`)

Provides an unbounded (`depth = 30`, supporting up to `2^30` nodes in `O(log n)` time) binary-tree
word dictionary `PosMap` over `List Let2` together with fast normal-closure DAG verification
supporting:
- `inv i`: `(node i)⁻¹`
- `mul i j`: `node i * node j`
- `conjWord w i`: `w * node i * w⁻¹` in one DAG step

Soundness theorem `presentsTrivialGroup_of_checkNCDagFast` lifts `checkNCDagFast` directly to
`AC.PresentsTrivialGroup`, and `checkUP13Batch_sound` certifies batches via `by decide`.
-/

namespace Ext.UP13TrivialityCore

open AC Ext.BSCollinsFL17

/-- Sparse binary-tree dictionary storing freely reduced `List Let2` words indexed by `ℕ`. -/
inductive PosMap (α : Type) where
  | empty : PosMap α
  | node : α → PosMap α → PosMap α → PosMap α
  deriving DecidableEq, Repr

abbrev WordMap := PosMap (List Let2)

def posGet : ℕ → WordMap → ℕ → List Let2
  | 0, _, _ => []
  | _ + 1, .empty, _ => []
  | _ + 1, .node v _ _, 0 => v
  | fuel + 1, .node _ l r, n + 1 =>
      if n % 2 == 0 then posGet fuel l (n / 2) else posGet fuel r (n / 2)

def posSet : ℕ → WordMap → ℕ → List Let2 → WordMap
  | 0, t, _, _ => t
  | _ + 1, .empty, 0, v => .node v .empty .empty
  | fuel + 1, .empty, n + 1, v =>
      if n % 2 == 0 then .node [] (posSet fuel .empty (n / 2) v) .empty
      else .node [] .empty (posSet fuel .empty (n / 2) v)
  | _ + 1, .node _ l r, 0, v => .node v l r
  | fuel + 1, .node u l r, n + 1, v =>
      if n % 2 == 0 then .node u (posSet fuel l (n / 2) v) r
      else .node u l (posSet fuel r (n / 2) v)

def MapMem (N : Subgroup (Word 2)) : WordMap → Prop
  | .empty => True
  | .node v l r => toWord2 v ∈ N ∧ MapMem N l ∧ MapMem N r

theorem posGet_mem {N : Subgroup (Word 2)} :
    ∀ (fuel : ℕ) (t : WordMap) (idx : ℕ), MapMem N t → toWord2 (posGet fuel t idx) ∈ N
  | 0, _, _, _ => N.one_mem
  | _ + 1, .empty, _, _ => N.one_mem
  | _ + 1, .node _ _ _, 0, ⟨hv, _, _⟩ => hv
  | fuel + 1, .node _ l r, n + 1, ⟨_, hl, hr⟩ => by
      simp only [posGet]
      split_ifs
      · exact posGet_mem fuel l (n / 2) hl
      · exact posGet_mem fuel r (n / 2) hr

theorem posSet_mem {N : Subgroup (Word 2)} :
    ∀ (fuel : ℕ) (t : WordMap) (idx : ℕ) (v : List Let2),
      MapMem N t → toWord2 v ∈ N → MapMem N (posSet fuel t idx v)
  | 0, _, _, _, ht, _ => ht
  | _ + 1, .empty, 0, _, _, hv => ⟨hv, trivial, trivial⟩
  | fuel + 1, .empty, n + 1, v, _, hv => by
      simp only [posSet]
      have h1 : toWord2 ([] : List Let2) ∈ N := N.one_mem
      split_ifs
      · exact ⟨h1, posSet_mem fuel .empty (n / 2) v trivial hv, trivial⟩
      · exact ⟨h1, trivial, posSet_mem fuel .empty (n / 2) v trivial hv⟩
  | _ + 1, .node _ l r, 0, _, ⟨_, hl, hr⟩, hv => ⟨hv, hl, hr⟩
  | fuel + 1, .node u l r, n + 1, v, ⟨hu, hl, hr⟩, hv => by
      simp only [posSet]
      split_ifs
      · exact ⟨hu, posSet_mem fuel l (n / 2) v hl hv, hr⟩
      · exact ⟨hu, hl, posSet_mem fuel r (n / 2) v hr hv⟩

/-- Depth `30` supports up to `2^30 - 1` nodes (`O(log₂ idx)` traversal per access). -/
abbrev mapDepth : ℕ := 30

inductive NCStepFast where
  | inv : ℕ → NCStepFast
  | mul : ℕ → ℕ → NCStepFast
  | conjWord : List Let2 → ℕ → NCStepFast
  deriving DecidableEq, Repr

def evalNCStepFast (t : WordMap) : NCStepFast → List Let2
  | .inv i => invL (posGet mapDepth t i)
  | .mul i j => mulL (posGet mapDepth t i) (posGet mapDepth t j)
  | .conjWord w i => mulL (mulL w (posGet mapDepth t i)) (invL w)

def ncRelators (r0 r1 : List Let2) : Relators 2 :=
  fun i => if i = 0 then toWord2 r0 else toWord2 r1

theorem evalNCStepFast_mem (r0 r1 : List Let2) (t : WordMap)
    (ht : MapMem (Subgroup.normalClosure (Set.range (ncRelators r0 r1))) t)
    (st : NCStepFast) :
    toWord2 (evalNCStepFast t st) ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
  let N := Subgroup.normalClosure (Set.range (ncRelators r0 r1))
  cases st with
  | inv i =>
      simp only [evalNCStepFast, toWord2_invL]
      exact N.inv_mem (posGet_mem mapDepth t i ht)
  | mul i j =>
      simp only [evalNCStepFast, toWord2_mulL]
      exact N.mul_mem (posGet_mem mapDepth t i ht) (posGet_mem mapDepth t j ht)
  | conjWord w i =>
      simp only [evalNCStepFast, toWord2_mulL, toWord2_invL]
      exact Subgroup.normalClosure_normal.conj_mem _ (posGet_mem mapDepth t i ht) (toWord2 w)

def runNCDagFastAux : WordMap → ℕ → List NCStepFast → WordMap
  | t, _, [] => t
  | t, cur, st :: rest =>
      runNCDagFastAux (posSet mapDepth t cur (evalNCStepFast t st)) (cur + 1) rest

theorem runNCDagFastAux_mem (r0 r1 : List Let2) (steps : List NCStepFast) :
    ∀ (t : WordMap) (cur : ℕ),
      MapMem (Subgroup.normalClosure (Set.range (ncRelators r0 r1))) t →
      MapMem (Subgroup.normalClosure (Set.range (ncRelators r0 r1))) (runNCDagFastAux t cur steps) := by
  induction steps with
  | nil => intro _ _ ht; exact ht
  | cons st rest ih =>
      intro t cur ht
      exact ih (posSet mapDepth t cur (evalNCStepFast t st)) (cur + 1)
        (posSet_mem mapDepth t cur (evalNCStepFast t st) ht (evalNCStepFast_mem r0 r1 t ht st))

def initNCMap (r0 r1 : List Let2) : WordMap :=
  posSet mapDepth (posSet mapDepth .empty 0 (reduceL r0)) 1 (reduceL r1)

theorem initNCMap_mem (r0 r1 : List Let2) :
    MapMem (Subgroup.normalClosure (Set.range (ncRelators r0 r1))) (initNCMap r0 r1) := by
  let N := Subgroup.normalClosure (Set.range (ncRelators r0 r1))
  have h0 : toWord2 (reduceL r0) ∈ N := by
    rw [toWord2_reduceL]
    exact Subgroup.subset_normalClosure ⟨0, rfl⟩
  have h1 : toWord2 (reduceL r1) ∈ N := by
    rw [toWord2_reduceL]
    exact Subgroup.subset_normalClosure ⟨1, rfl⟩
  exact posSet_mem mapDepth _ 1 (reduceL r1)
    (posSet_mem mapDepth .empty 0 (reduceL r0) trivial h0) h1

def checkNCDagFast (r0 r1 : List Let2) (steps : List NCStepFast) (ix iy : ℕ) : Bool :=
  let finalMap := runNCDagFastAux (initNCMap r0 r1) 2 steps
  (posGet mapDepth finalMap ix == [.x]) && (posGet mapDepth finalMap iy == [.y])

theorem word_mem_of_gens_mem {N : Subgroup (Word 2)}
    (hx : FreeGroup.of 0 ∈ N) (hy : FreeGroup.of 1 ∈ N) (w : Word 2) : w ∈ N := by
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
      · change (FreeGroup.of 0 : Word 2)⁻¹ ∈ N
        exact N.inv_mem hx
      · exact hx
      · change (FreeGroup.of 1 : Word 2)⁻¹ ∈ N
        exact N.inv_mem hy
      · exact hy

theorem presentsTrivialGroup_of_gens {r0 r1 : List Let2}
    (hx : FreeGroup.of 0 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)))
    (hy : FreeGroup.of 1 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1))) :
    PresentsTrivialGroup (ncRelators r0 r1) := by
  have hall := word_mem_of_gens_mem hx hy
  rw [PresentsTrivialGroup]
  refine ⟨fun a b => ?_⟩
  refine QuotientGroup.induction_on a (fun x => QuotientGroup.induction_on b (fun y => ?_))
  change (x : Word 2 ⧸ Subgroup.normalClosure (Set.range (ncRelators r0 r1))) =
    (y : Word 2 ⧸ Subgroup.normalClosure (Set.range (ncRelators r0 r1)))
  rw [QuotientGroup.eq]
  exact hall (x⁻¹ * y)

theorem presentsTrivialGroup_of_checkNCDagFast {r0 r1 : List Let2} {steps : List NCStepFast}
    {ix iy : ℕ} (h : checkNCDagFast r0 r1 steps ix iy = true) :
    PresentsTrivialGroup (ncRelators r0 r1) := by
  simp only [checkNCDagFast, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hx_eq, hy_eq⟩ := h
  let finalMap := runNCDagFastAux (initNCMap r0 r1) 2 steps
  have hmem := runNCDagFastAux_mem r0 r1 steps (initNCMap r0 r1) 2 (initNCMap_mem r0 r1)
  have hx : FreeGroup.of 0 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
    change toWord2 [.x] ∈ _
    rw [← hx_eq]
    exact posGet_mem mapDepth finalMap ix hmem
  have hy : FreeGroup.of 1 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
    change toWord2 [.y] ∈ _
    rw [← hy_eq]
    exact posGet_mem mapDepth finalMap iy hmem
  exact presentsTrivialGroup_of_gens hx hy

structure UP13Item where
  r0 : List Let2
  r1 : List Let2
  steps : List NCStepFast
  ix : ℕ
  iy : ℕ
  deriving DecidableEq, Repr

def checkUP13Item (it : UP13Item) : Bool :=
  checkNCDagFast it.r0 it.r1 it.steps it.ix it.iy

def checkUP13Batch (items : List UP13Item) : Bool :=
  items.all checkUP13Item

theorem checkUP13Batch_sound {items : List UP13Item} (h : checkUP13Batch items = true) :
    ∀ it ∈ items, PresentsTrivialGroup (ncRelators it.r0 it.r1) := by
  intro it hit
  exact presentsTrivialGroup_of_checkNCDagFast ((List.all_eq_true.mp h) it hit)

/-! ## Section 2: Balanced `CertMap` Binary-Tree Checker for Large UP-13 DAGs (`O(log N)` Stack) -/

inductive DAGOp where
  | rel0 : DAGOp
  | rel1 : DAGOp
  | inv : ℕ → DAGOp
  | mul : ℕ → ℕ → DAGOp
  | conj : List Let2 → ℕ → DAGOp
  deriving DecidableEq, Repr

abbrev CertMap := PosMap (Option (DAGOp × List Let2))

def certGet : CertMap → ℕ → Option (DAGOp × List Let2)
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, n + 1 =>
    if n % 2 == 0 then certGet l (n / 2) else certGet r (n / 2)

def certWord (m : CertMap) (i : ℕ) : List Let2 :=
  match certGet m i with
  | some (_, w) => w
  | none => []

def verifyCell (r0 r1 : List Let2) (root : CertMap) (k : ℕ) : Option (DAGOp × List Let2) → Bool
  | none => true
  | some (.rel0, w) => (k == 0) && (w == reduceL r0)
  | some (.rel1, w) => (k == 1) && (w == reduceL r1)
  | some (.inv i, w) => (i < k) && (w == invL (certWord root i))
  | some (.mul i j, w) => (i < k) && (j < k) && (w == mulL (certWord root i) (certWord root j))
  | some (.conj cw i, w) => (i < k) && (w == mulL (mulL cw (certWord root i)) (invL cw))

def verifyTree (r0 r1 : List Let2) (root : CertMap) : CertMap → ℕ → ℕ → Bool
  | .empty, _, _ => true
  | .node cell l r, base, step =>
    verifyCell r0 r1 root base cell &&
    verifyTree r0 r1 root l (base + step) (2 * step) &&
    verifyTree r0 r1 root r (base + 2 * step) (2 * step)

theorem verifyTree_node {r0 r1 : List Let2} {root : CertMap}
    {cell : Option (DAGOp × List Let2)} {l r : CertMap} {base step : ℕ}
    (hc : verifyCell r0 r1 root base cell = true)
    (hl : verifyTree r0 r1 root l (base + step) (2 * step) = true)
    (hr : verifyTree r0 r1 root r (base + 2 * step) (2 * step) = true) :
    verifyTree r0 r1 root (.node cell l r) base step = true := by
  simp only [verifyTree, hc, hl, hr, Bool.and_self]

theorem verifyTree_sound (r0 r1 : List Let2) (root : CertMap) :
    ∀ (sub : CertMap) (base step : ℕ),
      verifyTree r0 r1 root sub base step = true →
      ∀ (j : ℕ) (cell : DAGOp × List Let2),
        certGet sub j = some cell →
        verifyCell r0 r1 root (base + step * j) (some cell) = true := by
  intro sub
  induction sub with
  | empty =>
    intro base step _ j cell hget
    simp [certGet] at hget
  | node v l r ihl ihr =>
    intro base step hver j cell hget
    simp only [verifyTree, Bool.and_eq_true] at hver
    obtain ⟨⟨hv, hl⟩, hr⟩ := hver
    cases j with
    | zero =>
      simp only [certGet] at hget
      rw [← hget, Nat.mul_zero, Nat.add_zero]
      exact hv
    | succ n =>
      simp only [certGet] at hget
      by_cases he : n % 2 = 0
      · have heq : (n % 2 == 0) = true := beq_iff_eq.mpr he
        simp only [heq, ↓reduceIte] at hget
        have hidx : base + step + (2 * step) * (n / 2) = base + step * (n + 1) := by
          have hm : 2 * (n / 2) = n := by omega
          calc base + step + (2 * step) * (n / 2)
              = base + step * (2 * (n / 2) + 1) := by ring
            _ = base + step * (n + 1) := by rw [hm]
        rw [← hidx]
        exact ihl (base + step) (2 * step) hl (n / 2) cell hget
      · have hne : (n % 2 == 0) = false := Bool.eq_false_iff.mpr (by simpa [beq_iff_eq] using he)
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
        have hidx : base + 2 * step + (2 * step) * (n / 2) = base + step * (n + 1) := by
          have hm : 2 * (n / 2) + 1 = n := by omega
          calc base + 2 * step + (2 * step) * (n / 2)
              = base + step * (2 * (n / 2) + 1 + 1) := by ring
            _ = base + step * (n + 1) := by rw [hm]
        rw [← hidx]
        exact ihr (base + 2 * step) (2 * step) hr (n / 2) cell hget

theorem certWord_mem_of_verifyTree (r0 r1 : List Let2) (m : CertMap)
    (hver : verifyTree r0 r1 m m 0 1 = true) :
    ∀ k : ℕ, toWord2 (certWord m k) ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
  let N := Subgroup.normalClosure (Set.range (ncRelators r0 r1))
  have hcell : ∀ k cell, certGet m k = some cell →
      verifyCell r0 r1 m k (some cell) = true := by
    intro k cell hget
    simpa using verifyTree_sound r0 r1 m m 0 1 hver k cell hget
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases hget : certGet m k with
    | none =>
      simp only [certWord, hget]
      exact N.one_mem
    | some cell =>
      rcases cell with ⟨op, w⟩
      have hcw : certWord m k = w := by simp [certWord, hget]
      rw [hcw]
      have hvc := hcell k (op, w) hget
      cases op with
      | rel0 =>
        simp only [verifyCell, Bool.and_eq_true, beq_iff_eq] at hvc
        rw [hvc.2, toWord2_reduceL]
        exact Subgroup.subset_normalClosure ⟨0, rfl⟩
      | rel1 =>
        simp only [verifyCell, Bool.and_eq_true, beq_iff_eq] at hvc
        rw [hvc.2, toWord2_reduceL]
        exact Subgroup.subset_normalClosure ⟨1, rfl⟩
      | inv i =>
        simp only [verifyCell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvc
        rw [hvc.2, toWord2_invL]
        exact N.inv_mem (ih i hvc.1)
      | mul i j =>
        simp only [verifyCell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvc
        rw [hvc.2, toWord2_mulL]
        exact N.mul_mem (ih i hvc.1.1) (ih j hvc.1.2)
      | conj cw i =>
        simp only [verifyCell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvc
        rw [hvc.2, toWord2_mulL, toWord2_mulL, toWord2_invL]
        exact Subgroup.normalClosure_normal.conj_mem _ (ih i hvc.1) (toWord2 cw)

theorem presentsTrivialGroup_of_verifyTree {r0 r1 : List Let2} {m : CertMap} {ix iy : ℕ}
    (hver : verifyTree r0 r1 m m 0 1 = true)
    (hx_eq : certWord m ix = [.x])
    (hy_eq : certWord m iy = [.y]) :
    PresentsTrivialGroup (ncRelators r0 r1) := by
  have hmem := certWord_mem_of_verifyTree r0 r1 m hver
  have hx : FreeGroup.of 0 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
    change toWord2 [.x] ∈ _
    rw [← hx_eq]
    exact hmem ix
  have hy : FreeGroup.of 1 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
    change toWord2 [.y] ∈ _
    rw [← hy_eq]
    exact hmem iy
  exact presentsTrivialGroup_of_gens hx hy

/-! ## Section 3: Bit-Packed `Nat`-Word `PackedCertMap` (`O(1)` AST & `O(log N)` Kernel Verify) -/

def letCode : Let2 → ℕ
  | .x => 0
  | .X => 1
  | .y => 2
  | .Y => 3

def letOf2 (d : ℕ) : Word 2 :=
  if d = 0 then FreeGroup.of 0
  else if d = 1 then (FreeGroup.of 0)⁻¹
  else if d = 2 then FreeGroup.of 1
  else (FreeGroup.of 1)⁻¹

theorem letOf2_toWord2 (l : Let2) : letOf2 (letCode l) = toWord2Let l := by
  cases l <;> rfl

private theorem xor1_lt4 (n : ℕ) : (n % 4) ^^^ 1 < 4 := by
  have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [h]

theorem letOf2_xor_one (d : ℕ) : letOf2 ((d % 4) ^^^ 1) = (letOf2 (d % 4))⁻¹ := by
  have hm : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hm with h | h | h | h <;> simp [h, letOf2]

def decodeBits : ℕ → ℕ → Word 2
  | 0, _ => 1
  | k + 1, b => decodeBits k (b / 4) * letOf2 (b % 4)

theorem decodeBits_concat :
    ∀ (k2 k1 b1 b2 : ℕ),
      decodeBits (k1 + k2) (b1 * 4 ^ k2 + b2 % 4 ^ k2) =
        decodeBits k1 b1 * decodeBits k2 b2
  | 0, k1, b1, b2 => by
      simp [decodeBits, Nat.mod_one]
  | k2 + 1, k1, b1, b2 => by
      have hp : 4 ^ (k2 + 1) = 4 ^ k2 * 4 := pow_succ 4 k2
      have hdiv : (b1 * 4 ^ (k2 + 1) + b2 % 4 ^ (k2 + 1)) / 4 =
          b1 * 4 ^ k2 + (b2 / 4) % 4 ^ k2 := by
        rw [hp, ← Nat.mul_assoc, Nat.mul_comm (b1 * 4 ^ k2) 4, Nat.mul_add_div (by decide : 0 < 4)]
        have hmoddiv : (b2 % (4 ^ k2 * 4)) / 4 = (b2 / 4) % 4 ^ k2 :=
          Nat.mod_mul_left_div_self b2 4 (4 ^ k2)
        rw [hmoddiv]
      have hmod : (b1 * 4 ^ (k2 + 1) + b2 % 4 ^ (k2 + 1)) % 4 = b2 % 4 := by
        have hp4 : 4 ∣ 4 ^ (k2 + 1) := by rw [hp]; exact dvd_mul_left 4 (4 ^ k2)
        rw [Nat.add_mod, hp, ← Nat.mul_assoc, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
          ← hp, Nat.mod_mod_of_dvd b2 hp4]
      rw [← Nat.add_assoc, decodeBits, hdiv, hmod,
        decodeBits_concat k2 k1 b1 (b2 / 4), decodeBits, mul_assoc]

theorem decodeBits_split (k1 k2 b : ℕ) :
    decodeBits (k1 + k2) b = decodeBits k1 (b / 4 ^ k2) * decodeBits k2 b := by
  have hdm := (Nat.div_add_mod b (4 ^ k2)).symm
  rw [Nat.mul_comm] at hdm
  conv_lhs => rw [hdm]
  exact decodeBits_concat k2 k1 (b / 4 ^ k2) b

def encodeLet2 (w : List Let2) : ℕ :=
  w.foldl (fun acc l => acc * 4 + letCode l) 0

theorem encodeLet2_lt (w : List Let2) : encodeLet2 w < 4 ^ w.length := by
  have hfold : ∀ (u : List Let2) (acc p : ℕ), acc < p →
      u.foldl (fun a l => a * 4 + letCode l) acc < p * 4 ^ u.length := by
    intro u
    induction u with
    | nil => intro acc p h; simpa using h
    | cons h t ih =>
      intro acc p hacc
      have hc : letCode h < 4 := by cases h <;> decide
      have h1 : acc * 4 + letCode h < p * 4 := by omega
      have ih1 := ih (acc * 4 + letCode h) (p * 4) h1
      simpa [List.foldl_cons, List.length_cons, pow_succ', mul_assoc] using ih1
  simpa [encodeLet2] using hfold w 0 1 (by decide)

theorem decodeBits_encodeLet2 (w : List Let2) :
    decodeBits w.length (encodeLet2 w) = toWord2 w := by
  have hfold : ∀ (u : List Let2) (j acc : ℕ),
      decodeBits (j + u.length) (u.foldl (fun a l => a * 4 + letCode l) acc) =
        decodeBits j acc * toWord2 u := by
    intro u
    induction u with
    | nil =>
      intro j acc
      simp [toWord2_nil]
    | cons h t ih =>
      intro j acc
      have hlt : letCode h < 4 := by cases h <;> decide
      have hcat : decodeBits (j + 1) (acc * 4 + letCode h) =
          decodeBits j acc * toWord2Let h := by
        simpa [decodeBits, letOf2_toWord2, Nat.mod_eq_of_lt hlt] using
          decodeBits_concat 1 j acc (letCode h)
      have hlen : j + (h :: t).length = (j + 1) + t.length := by simp; omega
      rw [List.foldl_cons, hlen, ih (j + 1) (acc * 4 + letCode h), hcat, toWord2_cons, mul_assoc]
  simpa [encodeLet2, decodeBits] using hfold w 0 0

def invBitsLin : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, b, acc => invBitsLin k (b / 4) (acc * 4 + ((b % 4) ^^^ 1))

theorem decodeBits_invBitsLin :
    ∀ (k j b acc : ℕ),
      decodeBits (j + k) (invBitsLin k b acc) =
        decodeBits j acc * (decodeBits k b)⁻¹
  | 0, j, b, acc => by simp [invBitsLin, decodeBits]
  | k + 1, j, b, acc => by
      have hlt : ((b % 4) ^^^ 1) < 4 := xor1_lt4 b
      have hcat : decodeBits (j + 1) (acc * 4 + ((b % 4) ^^^ 1)) =
          decodeBits j acc * (letOf2 (b % 4))⁻¹ := by
        have hc := decodeBits_concat 1 j acc ((b % 4) ^^^ 1)
        simpa [decodeBits, Nat.mod_eq_of_lt hlt, letOf2_xor_one] using hc
      have hlen : j + (k + 1) = (j + 1) + k := by omega
      rw [invBitsLin, hlen, decodeBits_invBitsLin k (j + 1) (b / 4) (acc * 4 + ((b % 4) ^^^ 1)),
        hcat, decodeBits, mul_inv_rev, mul_assoc]

theorem invBitsLin_lt : ∀ (k b acc p : ℕ), acc < p → invBitsLin k b acc < p * 4 ^ k := by
  intro k
  induction k with
  | zero => intro b acc p h; simpa [invBitsLin] using h
  | succ k ih =>
    intro b acc p hacc
    have hd : ((b % 4) ^^^ 1) < 4 := xor1_lt4 b
    have h1 : acc * 4 + ((b % 4) ^^^ 1) < p * 4 := by omega
    simpa [invBitsLin, pow_succ', mul_assoc] using ih (b / 4) (acc * 4 + ((b % 4) ^^^ 1)) (p * 4) h1

def invBitsD : ℕ → ℕ → ℕ → ℕ
  | 0, k, b => invBitsLin k b 0
  | d + 1, k, b =>
    if k ≤ 1 then
      if k = 0 then 0 else (b % 4) ^^^ 1
    else
      let h := k / 2
      let m := k - h
      invBitsD d h (b % 4 ^ h) * 4 ^ m + invBitsD d m (b / 4 ^ h)

theorem invBitsD_lt : ∀ (d k b : ℕ), invBitsD d k b < 4 ^ k
  | 0, k, b => by
      simpa [invBitsD] using invBitsLin_lt k b 0 1 (by decide)
  | d + 1, k, b => by
      simp only [invBitsD]
      split_ifs with h1 h0
      · subst h0; simp
      · have hk1 : k = 1 := by omega
        have hx := xor1_lt4 b
        subst hk1; simpa using hx
      · let h := k / 2
        let m := k - h
        have ha : invBitsD d h (b % 4 ^ h) < 4 ^ h := invBitsD_lt d h (b % 4 ^ h)
        have hb : invBitsD d m (b / 4 ^ h) < 4 ^ m := invBitsD_lt d m (b / 4 ^ h)
        have hhm : h + m = k := by omega
        have hpow : 4 ^ h * 4 ^ m = 4 ^ k := by rw [← pow_add, hhm]
        have hbound : invBitsD d h (b % 4 ^ h) * 4 ^ m + invBitsD d m (b / 4 ^ h) < 4 ^ h * 4 ^ m := by
          have hp4m : 0 < 4 ^ m := pow_pos (by decide) m
          nlinarith
        rwa [hpow] at hbound

theorem decodeBits_invBitsD :
    ∀ (d k b : ℕ), decodeBits k (invBitsD d k b) = (decodeBits k b)⁻¹
  | 0, k, b => by
      simpa [invBitsD, decodeBits] using decodeBits_invBitsLin k 0 b 0
  | d + 1, k, b => by
      simp only [invBitsD]
      split_ifs with h1 h0
      · subst h0; simp [decodeBits]
      · have hk1 : k = 1 := by omega
        subst hk1
        have hx : ((b % 4) ^^^ 1) < 4 := xor1_lt4 b
        simp [decodeBits, Nat.mod_eq_of_lt hx, letOf2_xor_one]
      · let h := k / 2
        let m := k - h
        have hhm : h + m = k := by omega
        have hrev : m + h = k := by omega
        have hsplit := decodeBits_split m h b
        rw [hrev] at hsplit
        have hlt : invBitsD d m (b / 4 ^ h) < 4 ^ m := invBitsD_lt d m (b / 4 ^ h)
        have hc := decodeBits_concat m h (invBitsD d h (b % 4 ^ h)) (invBitsD d m (b / 4 ^ h))
        rw [Nat.mod_eq_of_lt hlt, hhm] at hc
        rw [hc, decodeBits_invBitsD d h (b % 4 ^ h), decodeBits_invBitsD d m (b / 4 ^ h)]
        have hhm_mod : decodeBits h (b % 4 ^ h) = decodeBits h b := by
          have := decodeBits_split 0 h b
          rw [Nat.zero_add] at this
          have hc0 := decodeBits_concat h 0 0 b
          simpa [decodeBits] using hc0
        rw [hsplit, mul_inv_rev, hhm_mod]

def checkMulPacked (la ba lb bb lc bc : ℕ) : Bool :=
  (lc ≤ la + lb) && ((la + lb - lc) % 2 == 0) &&
  (let k := (la + lb - lc) / 2
   (k ≤ la) && (k ≤ lb) &&
   (let ls := lb - k
    let p4k := 4 ^ k
    let p4s := 4 ^ ls
    let prefA := ba / p4k
    let sufA := ba % p4k
    let prefB := bb / p4s
    let sufB := bb % p4s
    (prefB == invBitsD 10 k sufA) && (bc == prefA * p4s + sufB)))

theorem checkMulPacked_sound {la ba lb bb lc bc : ℕ}
    (h : checkMulPacked la ba lb bb lc bc = true) :
    decodeBits la ba * decodeBits lb bb = decodeBits lc bc := by
  simp only [checkMulPacked, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨hle, heven⟩, ⟨⟨hk1, hk2⟩, ⟨hpref, hbc⟩⟩⟩
  set k := (la + lb - lc) / 2
  set ls := lb - k
  have hla : (la - k) + k = la := by omega
  have hlb : k + ls = lb := by omega
  have hlc : (la - k) + ls = lc := by omega
  have hsa := decodeBits_split (la - k) k ba
  rw [hla] at hsa
  have hsb := decodeBits_split k ls bb
  rw [hlb] at hsb
  have hsufA : decodeBits k (ba % 4 ^ k) = decodeBits k ba := by
    simpa [decodeBits] using decodeBits_concat k 0 0 ba
  have hsufB : decodeBits ls (bb % 4 ^ ls) = decodeBits ls bb := by
    simpa [decodeBits] using decodeBits_concat ls 0 0 bb
  have hcancel : decodeBits k (ba % 4 ^ k) * decodeBits k (bb / 4 ^ ls) = 1 := by
    rw [hpref, decodeBits_invBitsD, mul_inv_cancel]
  have hc := decodeBits_concat ls (la - k) (ba / 4 ^ k) bb
  rw [hlc, ← hbc] at hc
  calc decodeBits la ba * decodeBits lb bb
      = (decodeBits (la - k) (ba / 4 ^ k) * decodeBits k ba) *
          (decodeBits k (bb / 4 ^ ls) * decodeBits ls bb) := by rw [hsa, hsb]
    _ = decodeBits (la - k) (ba / 4 ^ k) *
          ((decodeBits k (ba % 4 ^ k) * decodeBits k (bb / 4 ^ ls)) * decodeBits ls bb) := by
        rw [hsufA]; group
    _ = decodeBits (la - k) (ba / 4 ^ k) * decodeBits ls bb := by
        rw [hcancel, one_mul]
    _ = decodeBits lc bc := hc.symm

inductive PackedOp where
  | rel0 : PackedOp
  | rel1 : PackedOp
  | inv : ℕ → PackedOp
  | mul : ℕ → ℕ → PackedOp
  | conj : ℕ → ℕ → ℕ → ℕ → ℕ → PackedOp
  deriving DecidableEq, Repr

abbrev PackedCertMap := PosMap (Option (PackedOp × ℕ × ℕ))

def pcertGet : PackedCertMap → ℕ → Option (PackedOp × ℕ × ℕ)
  | .empty, _ => none
  | .node v _ _, 0 => v
  | .node _ l r, n + 1 =>
    if n % 2 == 0 then pcertGet l (n / 2) else pcertGet r (n / 2)

def pcertPair (m : PackedCertMap) (i : ℕ) : ℕ × ℕ :=
  match pcertGet m i with
  | some (_, l, b) => (l, b)
  | none => (0, 0)

def verifyPCell (r0 r1 : List Let2) (root : PackedCertMap) (k : ℕ) :
    Option (PackedOp × ℕ × ℕ) → Bool
  | none => true
  | some (.rel0, l, b) =>
    let rw0 := reduceL r0
    (k == 0) && (l == rw0.length) && (b == encodeLet2 rw0)
  | some (.rel1, l, b) =>
    let rw1 := reduceL r1
    (k == 1) && (l == rw1.length) && (b == encodeLet2 rw1)
  | some (.inv i, l, b) =>
    (i < k) && (let (li, bi) := pcertPair root i; (l == li) && (b == invBitsD 10 li bi))
  | some (.mul i j, l, b) =>
    (i < k) && (j < k) &&
      (let (li, bi) := pcertPair root i; let (lj, bj) := pcertPair root j
       checkMulPacked li bi lj bj l b)
  | some (.conj lcw bcw lt bt i, l, b) =>
    (i < k) &&
      (let (li, bi) := pcertPair root i
       checkMulPacked lcw bcw li bi lt bt &&
       checkMulPacked lt bt lcw (invBitsD 10 lcw bcw) l b)

def verifyPTree (r0 r1 : List Let2) (root : PackedCertMap) :
    PackedCertMap → ℕ → ℕ → Bool
  | .empty, _, _ => true
  | .node cell l r, base, step =>
    verifyPCell r0 r1 root base cell &&
    verifyPTree r0 r1 root l (base + step) (2 * step) &&
    verifyPTree r0 r1 root r (base + 2 * step) (2 * step)

theorem verifyPTree_node {r0 r1 : List Let2} {root : PackedCertMap}
    {cell : Option (PackedOp × ℕ × ℕ)} {l r : PackedCertMap} {base step : ℕ}
    (hc : verifyPCell r0 r1 root base cell = true)
    (hl : verifyPTree r0 r1 root l (base + step) (2 * step) = true)
    (hr : verifyPTree r0 r1 root r (base + 2 * step) (2 * step) = true) :
    verifyPTree r0 r1 root (.node cell l r) base step = true := by
  simp only [verifyPTree, hc, hl, hr, Bool.and_self]

theorem verifyPTree_sound (r0 r1 : List Let2) (root : PackedCertMap) :
    ∀ (sub : PackedCertMap) (base step : ℕ),
      verifyPTree r0 r1 root sub base step = true →
      ∀ (j : ℕ) (cell : PackedOp × ℕ × ℕ),
        pcertGet sub j = some cell →
        verifyPCell r0 r1 root (base + step * j) (some cell) = true := by
  intro sub
  induction sub with
  | empty =>
    intro base step _ j cell hget
    simp [pcertGet] at hget
  | node v l r ihl ihr =>
    intro base step hver j cell hget
    simp only [verifyPTree, Bool.and_eq_true] at hver
    obtain ⟨⟨hv, hl⟩, hr⟩ := hver
    cases j with
    | zero =>
      simp only [pcertGet] at hget
      rw [← hget, Nat.mul_zero, Nat.add_zero]
      exact hv
    | succ n =>
      simp only [pcertGet] at hget
      by_cases he : n % 2 = 0
      · have heq : (n % 2 == 0) = true := beq_iff_eq.mpr he
        simp only [heq, ↓reduceIte] at hget
        have hidx : base + step + (2 * step) * (n / 2) = base + step * (n + 1) := by
          have hm : 2 * (n / 2) = n := by omega
          calc base + step + (2 * step) * (n / 2)
              = base + step * (2 * (n / 2) + 1) := by ring
            _ = base + step * (n + 1) := by rw [hm]
        rw [← hidx]
        exact ihl (base + step) (2 * step) hl (n / 2) cell hget
      · have hne : (n % 2 == 0) = false := Bool.eq_false_iff.mpr (by simpa [beq_iff_eq] using he)
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hget
        have hidx : base + 2 * step + (2 * step) * (n / 2) = base + step * (n + 1) := by
          have hm : 2 * (n / 2) + 1 = n := by omega
          calc base + 2 * step + (2 * step) * (n / 2)
              = base + step * (2 * (n / 2) + 1 + 1) := by ring
            _ = base + step * (n + 1) := by rw [hm]
        rw [← hidx]
        exact ihr (base + 2 * step) (2 * step) hr (n / 2) cell hget

theorem pcertPair_mem_of_verifyPTree (r0 r1 : List Let2) (m : PackedCertMap)
    (hver : verifyPTree r0 r1 m m 0 1 = true) :
    ∀ k : ℕ, decodeBits (pcertPair m k).1 (pcertPair m k).2 ∈
      Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
  let N := Subgroup.normalClosure (Set.range (ncRelators r0 r1))
  have hcell : ∀ k cell, pcertGet m k = some cell →
      verifyPCell r0 r1 m k (some cell) = true := by
    intro k cell hget
    simpa using verifyPTree_sound r0 r1 m m 0 1 hver k cell hget
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases hget : pcertGet m k with
    | none =>
      simp [pcertPair, hget, decodeBits]
    | some cell =>
      rcases cell with ⟨op, l, b⟩
      have hpr : pcertPair m k = (l, b) := by simp [pcertPair, hget]
      rw [hpr]
      have hvc := hcell k (op, l, b) hget
      cases op with
      | rel0 =>
        simp only [verifyPCell, Bool.and_eq_true, beq_iff_eq] at hvc
        rcases hvc with ⟨⟨_, hl⟩, hb⟩
        rw [hl, hb, decodeBits_encodeLet2, toWord2_reduceL]
        exact Subgroup.subset_normalClosure ⟨0, rfl⟩
      | rel1 =>
        simp only [verifyPCell, Bool.and_eq_true, beq_iff_eq] at hvc
        rcases hvc with ⟨⟨_, hl⟩, hb⟩
        rw [hl, hb, decodeBits_encodeLet2, toWord2_reduceL]
        exact Subgroup.subset_normalClosure ⟨1, rfl⟩
      | inv i =>
        simp only [verifyPCell, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvc
        rcases hvc with ⟨hik, hl, hb⟩
        rw [hl, hb, decodeBits_invBitsD]
        exact N.inv_mem (ih i hik)
      | mul i j =>
        simp only [verifyPCell, Bool.and_eq_true, decide_eq_true_eq] at hvc
        rcases hvc with ⟨⟨hik, hjk⟩, hmul⟩
        rw [← checkMulPacked_sound hmul]
        exact N.mul_mem (ih i hik) (ih j hjk)
      | conj lcw bcw lt bt i =>
        simp only [verifyPCell, Bool.and_eq_true, decide_eq_true_eq] at hvc
        rcases hvc with ⟨hik, hm1, hm2⟩
        have h1 := checkMulPacked_sound hm1
        have h2 := checkMulPacked_sound hm2
        have heq : decodeBits l b =
            decodeBits lcw bcw * decodeBits (pcertPair m i).1 (pcertPair m i).2 *
              (decodeBits lcw bcw)⁻¹ := by
          rw [← h2, ← h1, decodeBits_invBitsD]
        rw [heq]
        exact Subgroup.normalClosure_normal.conj_mem _ (ih i hik) (decodeBits lcw bcw)

theorem presentsTrivialGroup_of_verifyPTree {r0 r1 : List Let2} {m : PackedCertMap} {ix iy : ℕ}
    (hver : verifyPTree r0 r1 m m 0 1 = true)
    (hx_eq : pcertPair m ix = (1, 0))
    (hy_eq : pcertPair m iy = (1, 2)) :
    PresentsTrivialGroup (ncRelators r0 r1) := by
  have hmem := pcertPair_mem_of_verifyPTree r0 r1 m hver
  have hx : FreeGroup.of 0 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
    have h0 := hmem ix
    rw [hx_eq] at h0
    simpa [decodeBits, letOf2] using h0
  have hy : FreeGroup.of 1 ∈ Subgroup.normalClosure (Set.range (ncRelators r0 r1)) := by
    have h1 := hmem iy
    rw [hy_eq] at h1
    simpa [decodeBits, letOf2] using h1
  exact presentsTrivialGroup_of_gens hx hy

end Ext.UP13TrivialityCore
