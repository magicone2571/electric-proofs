/-!
Formally verified graph (k-coloring) -> DIMACS CNF -> LRAT UNSAT checker in pure Lean 4.
Zero `sorry`, zero `native_decide`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
Supports RUP, RAT, and clause deletion steps using a Nat-indexed binary trie for O(log N) kernel reduction.
-/

namespace HNCert

-- =========================================================================
-- Binary Trie indexed by Nat (O(log N) lookup/insert/erase in Lean kernel)
-- =========================================================================

inductive NatTrie (α : Type) : Type where
  | empty : NatTrie α
  | node : Option α → NatTrie α → NatTrie α → NatTrie α
  deriving Inhabited

namespace NatTrie

def rootVal {α : Type} : NatTrie α → Option α
  | .empty => none
  | .node v _ _ => v

def leftChild {α : Type} : NatTrie α → NatTrie α
  | .empty => .empty
  | .node _ l _ => l

def rightChild {α : Type} : NatTrie α → NatTrie α
  | .empty => .empty
  | .node _ _ r => r

def getAux {α : Type} : Nat → NatTrie α → Nat → Option α
  | 0, _, _ => none
  | fuel + 1, .empty, _ => none
  | fuel + 1, .node v l r, n =>
    if n == 0 then v
    else if n % 2 == 1 then getAux fuel l ((n - 1) / 2)
    else getAux fuel r ((n - 1) / 2)

def get {α : Type} (t : NatTrie α) (n : Nat) : Option α :=
  getAux 32 t n

def setAux {α : Type} : Nat → NatTrie α → Nat → α → NatTrie α
  | 0, t, _, _ => t
  | fuel + 1, t, n, x =>
    if n == 0 then .node (some x) t.leftChild t.rightChild
    else if n % 2 == 1 then .node t.rootVal (setAux fuel t.leftChild ((n - 1) / 2) x) t.rightChild
    else .node t.rootVal t.leftChild (setAux fuel t.rightChild ((n - 1) / 2) x)

def set {α : Type} (t : NatTrie α) (n : Nat) (x : α) : NatTrie α :=
  setAux 32 t n x

def erase {α : Type} (t : NatTrie α) (n : Nat) : NatTrie α :=
  match t with
  | .empty => .empty
  | .node v l r =>
    if n == 0 then .node none l r
    else if n % 2 == 1 then .node v (erase l ((n - 1) / 2)) r
    else .node v l (erase r ((n - 1) / 2))

def allAux {α : Type} (p : Nat → α → Bool) (t : NatTrie α) (base step : Nat) : Bool :=
  match t with
  | .empty => true
  | .node v l r =>
    let okV := match v with
      | none => true
      | some x => p base x
    okV && allAux p l (base + step) (step * 2) && allAux p r (base + step * 2) (step * 2)

def all {α : Type} (p : Nat → α → Bool) (t : NatTrie α) : Bool :=
  allAux p t 0 1

@[simp] theorem getAux_empty {α : Type} (fuel n : Nat) :
    getAux fuel (NatTrie.empty : NatTrie α) n = none := by
  cases fuel <;> rfl

private theorem getAux_leftChild {α : Type} (fuel : Nat) (t : NatTrie α) (m : Nat)
    (hm0 : m ≠ 0) (hm1 : m % 2 = 1) :
    getAux (fuel + 1) t m = getAux fuel t.leftChild ((m - 1) / 2) := by
  cases t with
  | empty => simp [getAux_empty, leftChild]
  | node v l r =>
    have h0 : (m == 0) = false := beq_false_of_ne hm0
    have h1 : (m % 2 == 1) = true := beq_iff_eq.mpr hm1
    simp [getAux, leftChild, h0, h1]

private theorem getAux_rightChild {α : Type} (fuel : Nat) (t : NatTrie α) (m : Nat)
    (hm0 : m ≠ 0) (hm1 : m % 2 ≠ 1) :
    getAux (fuel + 1) t m = getAux fuel t.rightChild ((m - 1) / 2) := by
  cases t with
  | empty => simp [getAux_empty, rightChild]
  | node v l r =>
    have h0 : (m == 0) = false := beq_false_of_ne hm0
    have h1 : (m % 2 == 1) = false := beq_false_of_ne hm1
    simp [getAux, rightChild, h0, h1]

private theorem getAux_zero_rootVal {α : Type} (fuel : Nat) (t : NatTrie α) :
    getAux (fuel + 1) t 0 = t.rootVal := by
  cases t <;> simp [getAux, rootVal]

theorem getAux_setAux_same {α : Type} (fuel : Nat) (n : Nat) (t : NatTrie α) (x : α)
    (hbound : n < 2 ^ fuel - 1) :
    getAux fuel (setAux fuel t n x) n = some x := by
  induction fuel generalizing n t with
  | zero => omega
  | succ f ih =>
    simp only [setAux]
    by_cases hn0 : n = 0
    · subst hn0; simp [getAux]
    · have h0 : (n == 0) = false := beq_false_of_ne hn0
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ, Nat.mul_comm]
      by_cases hn1 : n % 2 = 1
      · have h1 : (n % 2 == 1) = true := beq_iff_eq.mpr hn1
        simp [h0, h1, getAux]
        exact ih ((n - 1) / 2) t.leftChild (by omega)
      · have h1 : (n % 2 == 1) = false := beq_false_of_ne hn1
        simp [h0, h1, getAux]
        exact ih ((n - 1) / 2) t.rightChild (by omega)

theorem get_set_same {α : Type} (n : Nat) (t : NatTrie α) (x : α)
    (hbound : n < 4294967295) :
    (t.set n x).get n = some x :=
  getAux_setAux_same 32 n t x (by omega)

theorem getAux_setAux_ne {α : Type} (fuel : Nat) (n m : Nat) (t : NatTrie α) (x : α) (hne : n ≠ m) :
    getAux fuel (setAux fuel t n x) m = getAux fuel t m := by
  induction fuel generalizing n m t with
  | zero => rfl
  | succ f ih =>
    simp only [setAux]
    by_cases hn0 : n = 0
    · subst hn0
      have hm0 : m ≠ 0 := Ne.symm hne
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hm1 : m % 2 = 1
      · simp [getAux, beq_false_of_ne hm0, beq_iff_eq.mpr hm1, getAux_leftChild f t m hm0 hm1]
      · simp [getAux, beq_false_of_ne hm0, beq_false_of_ne hm1, getAux_rightChild f t m hm0 hm1]
    · have h0 : (n == 0) = false := beq_false_of_ne hn0
      by_cases hn1 : n % 2 = 1
      · have h1 : (n % 2 == 1) = true := beq_iff_eq.mpr hn1
        simp [h0, h1]
        by_cases hm0 : m = 0
        · subst hm0; simp [getAux_zero_rootVal, rootVal]
        · by_cases hm1 : m % 2 = 1
          · simp [getAux, beq_false_of_ne hm0, beq_iff_eq.mpr hm1, getAux_leftChild f t m hm0 hm1]
            exact ih ((n - 1) / 2) ((m - 1) / 2) t.leftChild (by omega)
          · simp [getAux, beq_false_of_ne hm0, beq_false_of_ne hm1, rightChild, getAux_rightChild f t m hm0 hm1]
      · have h1 : (n % 2 == 1) = false := beq_false_of_ne hn1
        simp [h0, h1]
        by_cases hm0 : m = 0
        · subst hm0; simp [getAux_zero_rootVal, rootVal]
        · by_cases hm1 : m % 2 = 1
          · simp [getAux, beq_false_of_ne hm0, beq_iff_eq.mpr hm1, leftChild, getAux_leftChild f t m hm0 hm1]
          · simp [getAux, beq_false_of_ne hm0, beq_false_of_ne hm1, getAux_rightChild f t m hm0 hm1]
            exact ih ((n - 1) / 2) ((m - 1) / 2) t.rightChild (by omega)

theorem get_set_ne {α : Type} (n m : Nat) (t : NatTrie α) (x : α) (hne : n ≠ m) :
    (t.set n x).get m = t.get m :=
  getAux_setAux_ne 32 n m t x hne

theorem getAux_erase_ne {α : Type} (fuel : Nat) (t : NatTrie α) (n m : Nat) (x : α)
    (hget : getAux fuel (t.erase n) m = some x) :
    getAux fuel t m = some x := by
  induction fuel generalizing t n m with
  | zero => simp [getAux] at hget
  | succ f ih =>
    cases t with
    | empty => simp [erase, getAux] at hget
    | node v l r =>
      simp only [erase] at hget
      by_cases hn0 : n = 0
      · simp only [beq_iff_eq.mpr hn0, ↓reduceIte] at hget
        by_cases hm0 : m = 0
        · subst hm0; simp [getAux] at hget
        · by_cases hm1 : m % 2 = 1
          · simp [getAux, beq_false_of_ne hm0, beq_iff_eq.mpr hm1] at hget ⊢; exact hget
          · simp [getAux, beq_false_of_ne hm0, beq_false_of_ne hm1] at hget ⊢; exact hget
      · by_cases hn1 : n % 2 = 1
        · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hn1] at hget
          by_cases hm0 : m = 0
          · subst hm0; simp [getAux] at hget ⊢; exact hget
          · by_cases hm1 : m % 2 = 1
            · simp only [getAux, beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr hm1] at hget ⊢
              exact ih l ((n - 1) / 2) ((m - 1) / 2) hget
            · simp [getAux, beq_false_of_ne hm0, beq_false_of_ne hm1] at hget ⊢; exact hget
        · simp only [beq_false_of_ne hn0, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hn1] at hget
          by_cases hm0 : m = 0
          · subst hm0; simp [getAux] at hget ⊢; exact hget
          · by_cases hm1 : m % 2 = 1
            · simp [getAux, beq_false_of_ne hm0, beq_iff_eq.mpr hm1] at hget ⊢; exact hget
            · simp only [getAux, beq_false_of_ne hm0, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hm1] at hget ⊢
              exact ih r ((n - 1) / 2) ((m - 1) / 2) hget

theorem get_erase_ne {α : Type} (t : NatTrie α) (n m : Nat) (x : α)
    (hget : (t.erase n).get m = some x) :
    t.get m = some x :=
  getAux_erase_ne 32 t n m x hget

theorem allAux_sound {α : Type} (p : Nat → α → Bool) (fuel : Nat) (t : NatTrie α) (base step : Nat)
    (h : allAux p t base step = true)
    (hstep : step > 0) :
    ∀ k x, getAux fuel t k = some x → p (base + k * step) x = true := by
  induction fuel generalizing t base step with
  | zero => intro k x hk; simp [getAux] at hk
  | succ f ih =>
    cases t with
    | empty => intro k x hk; simp [getAux] at hk
    | node v l r =>
      simp only [allAux, Bool.and_eq_true] at h
      obtain ⟨⟨hv, hl⟩, hr⟩ := h
      intro k x hk
      simp only [getAux] at hk
      split at hk
      · rename_i hk0
        have hk' : k = 0 := beq_iff_eq.mp hk0
        subst hk'
        simp only [Nat.zero_mul, Nat.add_zero]
        cases v with
        | none => simp at hk
        | some w => injection hk with heq; rw [← heq]; exact hv
      · rename_i hk0
        have hk_ne : k ≠ 0 := by intro h'; subst h'; contradiction
        split at hk
        · rename_i hk1
          have hk1' : k % 2 = 1 := beq_iff_eq.mp hk1
          have ihl := ih l (base + step) (step * 2) hl (by omega) ((k - 1) / 2) x hk
          have hq : k = 1 + 2 * ((k - 1) / 2) := by omega
          have hidx : base + step + (k - 1) / 2 * (step * 2) = base + k * step := by
            have hmul : k * step = step + (k - 1) / 2 * (step * 2) := by
              calc k * step = (1 + 2 * ((k - 1) / 2)) * step := congrArg (· * step) hq
                _ = 1 * step + (2 * ((k - 1) / 2)) * step := Nat.add_mul _ _ _
                _ = step + (k - 1) / 2 * (step * 2) := by
                  rw [Nat.one_mul, Nat.mul_comm 2 ((k - 1) / 2), Nat.mul_assoc ((k - 1) / 2) 2 step, Nat.mul_comm 2 step]
            rw [hmul, ← Nat.add_assoc]
          rwa [hidx] at ihl
        · rename_i hk1
          have hk1' : k % 2 ≠ 1 := by intro h'; apply hk1; exact beq_iff_eq.mpr h'
          have ihr := ih r (base + step * 2) (step * 2) hr (by omega) ((k - 1) / 2) x hk
          have hq : k = 2 + 2 * ((k - 1) / 2) := by omega
          have hidx : base + step * 2 + (k - 1) / 2 * (step * 2) = base + k * step := by
            have hmul : k * step = step * 2 + (k - 1) / 2 * (step * 2) := by
              calc k * step = (2 + 2 * ((k - 1) / 2)) * step := congrArg (· * step) hq
                _ = 2 * step + (2 * ((k - 1) / 2)) * step := Nat.add_mul _ _ _
                _ = step * 2 + (k - 1) / 2 * (step * 2) := by
                  rw [Nat.mul_comm 2 step, Nat.mul_comm 2 ((k - 1) / 2), Nat.mul_assoc ((k - 1) / 2) 2 step, Nat.mul_comm 2 step]
            rw [hmul, ← Nat.add_assoc]
          rwa [hidx] at ihr

theorem all_sound {α : Type} (p : Nat → α → Bool) (t : NatTrie α) (h : all p t = true) :
    ∀ k x, t.get k = some x → p k x = true := by
  intro k x hk
  have := allAux_sound p 32 t 0 1 h (by omega) k x hk
  simpa using this

end NatTrie

-- =========================================================================
-- Propositional CNF, Graph Coloring, and LRAT Soundness
-- =========================================================================

abbrev Lit := Int
abbrev Clause := List Lit
abbrev CNF := List Clause
abbrev Assign := Nat → Bool

def litSign (l : Lit) : Bool := decide (l > 0)

def evalLit (a : Assign) (l : Lit) : Bool :=
  if litSign l then a l.natAbs else !(a l.natAbs)

def evalClause (a : Assign) (c : Clause) : Bool :=
  c.any (evalLit a)

def Satisfies (a : Assign) (cnf : CNF) : Prop :=
  ∀ c ∈ cnf, evalClause a c = true

def Satisfiable (cnf : CNF) : Prop :=
  ∃ a, Satisfies a cnf

def ValidColoring (n k : Nat) (edges : List (Nat × Nat)) (c : Nat → Nat) : Prop :=
  (∀ v, v < n → c v < k) ∧ (∀ e ∈ edges, c e.1 ≠ c e.2)

def Colorable (n k : Nat) (edges : List (Nat × Nat)) : Prop :=
  ∃ c, ValidColoring n k edges c

def colorVar (k v col : Nat) : Int :=
  Int.ofNat (v * k + col + 1)

def atLeastOneClauses (n k : Nat) : CNF :=
  (List.range n).map fun v =>
    (List.range k).map fun col => colorVar k v col

def edgeConflictClauses (k : Nat) (edges : List (Nat × Nat)) : CNF :=
  edges.flatMap fun (u, v) =>
    (List.range k).map fun col => [-colorVar k u col, -colorVar k v col]

def coloringCNF (n k : Nat) (edges : List (Nat × Nat)) : CNF :=
  atLeastOneClauses n k ++ edgeConflictClauses k edges

theorem litSign_pos {l : Lit} (h : l > 0) : litSign l = true :=
  decide_eq_true h

theorem litSign_neg {l : Lit} (h : ¬ (l > 0)) : litSign l = false :=
  decide_eq_false h

theorem litSign_neg_lit {l : Lit} (hl : l ≠ 0) : litSign (-l) = !(litSign l) := by
  rcases Int.lt_trichotomy l 0 with hlt | rfl | hgt
  · have hn : ¬ (0 < l) := Int.not_lt.mpr (Int.le_of_lt hlt)
    have hp : 0 < -l := Int.neg_pos_of_neg hlt
    rw [litSign_neg hn, litSign_pos hp]
    rfl
  · exact absurd rfl hl
  · have hn : ¬ (0 < -l) := Int.not_lt.mpr (Int.le_of_lt (Int.neg_neg_of_pos hgt))
    rw [litSign_pos hgt, litSign_neg hn]
    rfl

theorem evalLit_neg_eq (a : Assign) {l : Lit} (hl : l ≠ 0) :
    evalLit a (-l) = !(evalLit a l) := by
  simp only [evalLit, litSign_neg_lit hl, Int.natAbs_neg]
  cases litSign l <;> simp

theorem colorVar_pos (k v col : Nat) : colorVar k v col > 0 :=
  Int.ofNat_lt.mpr (Nat.succ_pos _)

theorem colorVar_natAbs (k v col : Nat) : (colorVar k v col).natAbs = v * k + col + 1 := by
  dsimp [colorVar]; rfl

theorem not_colorable_of_unsat {n k : Nat} {edges : List (Nat × Nat)}
    (hunsat : ¬ Satisfiable (coloringCNF n k edges)) :
    ¬ Colorable n k edges := by
  intro ⟨c, hbound, hproper⟩
  apply hunsat
  let a : Assign := fun var =>
    if var == 0 then false
    else
      let idx := var - 1
      decide (c (idx / k) = idx % k)
  refine ⟨a, ?_⟩
  intro cl hcl
  simp only [coloringCNF, List.mem_append] at hcl
  rcases hcl with h1 | h2
  · simp only [atLeastOneClauses, List.mem_map, List.mem_range] at h1
    obtain ⟨v, hv, rfl⟩ := h1
    have hcv := hbound v hv
    have hk : k > 0 := by omega
    simp only [evalClause, List.any_eq_true, List.mem_map, List.mem_range]
    refine ⟨colorVar k v (c v), ⟨c v, hcv, rfl⟩, ?_⟩
    simp only [evalLit, litSign_pos (colorVar_pos k v (c v)), ↓reduceIte, colorVar_natAbs]
    have hne0 : v * k + c v + 1 ≠ 0 := by omega
    simp only [a, beq_false_of_ne hne0, ↓reduceIte, Nat.add_sub_cancel]
    have hdiv : (v * k + c v) / k = v := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hcv]; omega
    have hmod : (v * k + c v) % k = c v := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcv]
    simp [hdiv, hmod]
  · simp only [edgeConflictClauses, List.mem_flatMap, List.mem_map, List.mem_range] at h2
    obtain ⟨⟨u, v⟩, huv, col, hcol, rfl⟩ := h2
    have hne := hproper (u, v) huv
    have hk : k > 0 := by omega
    simp only [evalClause, List.any_eq_true, List.mem_cons, List.not_mem_nil, or_false]
    by_cases hcu : c u = col
    · refine ⟨-colorVar k v col, Or.inr rfl, ?_⟩
      have hpos := colorVar_pos k v col
      have hneg : ¬ (-colorVar k v col > 0) := by omega
      simp only [evalLit, litSign_neg hneg, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, colorVar_natAbs]
      have hne0 : v * k + col + 1 ≠ 0 := by omega
      have ha0 : a (v * k + col + 1) = decide (c v = col) := by
        have hdiv : (v * k + col) / k = v := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hcol]; omega
        have hmod : (v * k + col) % k = col := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcol]
        simp [a, hne0, hdiv, hmod]
      rw [ha0]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro hcv; apply hne; rw [hcu, hcv]
    · refine ⟨-colorVar k u col, Or.inl rfl, ?_⟩
      have hpos := colorVar_pos k u col
      have hneg : ¬ (-colorVar k u col > 0) := by omega
      simp only [evalLit, litSign_neg hneg, Bool.false_eq_true, ↓reduceIte, Int.natAbs_neg, colorVar_natAbs]
      have hne0 : u * k + col + 1 ≠ 0 := by omega
      have ha0 : a (u * k + col + 1) = decide (c u = col) := by
        have hdiv : (u * k + col) / k = u := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hcol]; omega
        have hmod : (u * k + col) % k = col := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcol]
        simp [a, hne0, hdiv, hmod]
      rw [ha0]
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact hcu

-- =========================================================================
-- LRAT Proof Representation and Checker
-- =========================================================================

inductive LratStep where
  | del (ids : List Nat)
  | add (cid : Nat) (clause : Clause) (hints : List Int)

abbrev ClauseDB := NatTrie Clause
abbrev PartAssign := NatTrie Bool

def DBSatisfied (a : Assign) (db : ClauseDB) : Prop :=
  ∀ cid cl, db.get cid = some cl → evalClause a cl = true

def DBSatisfiable (db : ClauseDB) : Prop :=
  ∃ a, DBSatisfied a db

def Agrees (a : Assign) (pa : PartAssign) : Prop :=
  ∀ v b, pa.get v = some b → a v = b

/-- Assign literal `l` to false in `pa`. Returns `none` if `l` is already forced true. -/
def falsifyLit (pa : PartAssign) (l : Lit) : Option PartAssign :=
  let v := l.natAbs
  if v < 4294967295 then
    let req := !(litSign l)
    match pa.get v with
    | some b => if b == req then some pa else none
    | none => some (pa.set v req)
  else none

/-- Assign literal `l` to true in `pa`. Returns `none` if `l` is already forced false. -/
def assertLit (pa : PartAssign) (l : Lit) : Option PartAssign :=
  let v := l.natAbs
  if v < 4294967295 then
    let req := litSign l
    match pa.get v with
    | some b => if b == req then some pa else none
    | none => some (pa.set v req)
  else none

def assumeNegClause (pa : PartAssign) : Clause → Option PartAssign
  | [] => some pa
  | l :: ls =>
    match falsifyLit pa l with
    | none => none
    | some pa' => assumeNegClause pa' ls

theorem evalLit_false_iff {a : Assign} {l : Lit} :
    evalLit a l = false ↔ a l.natAbs = !(litSign l) := by
  simp only [evalLit]
  cases litSign l <;> simp

theorem evalLit_true_iff {a : Assign} {l : Lit} :
    evalLit a l = true ↔ a l.natAbs = litSign l := by
  simp only [evalLit]
  cases litSign l <;> simp

theorem falsifyLit_sound {a : Assign} {pa pa' : PartAssign} {l : Lit}
    (hagr : Agrees a pa) (hf : falsifyLit pa l = some pa') (hl : evalLit a l = false) :
    Agrees a pa' := by
  simp only [falsifyLit] at hf
  split at hf
  · rename_i hvb
    have hval : a l.natAbs = !(litSign l) := evalLit_false_iff.mp hl
    cases hget : pa.get l.natAbs with
    | none =>
      rw [hget] at hf
      injection hf with hpa
      subst hpa
      intro v b hv
      by_cases heq : l.natAbs = v
      · subst heq
        rw [NatTrie.get_set_same _ _ _ hvb] at hv
        injection hv with hb
        rw [← hb, hval]
      · rw [NatTrie.get_set_ne l.natAbs v pa _ heq] at hv
        exact hagr v b hv
    | some b0 =>
      rw [hget] at hf
      by_cases hbeq : (b0 == !(litSign l)) = true
      · simp only [hbeq, ↓reduceIte] at hf
        injection hf with hpa
        subst hpa
        exact hagr
      · simp only [hbeq, ↓reduceIte] at hf
        contradiction
  · contradiction

theorem falsifyLit_ne_none {a : Assign} {pa : PartAssign} {l : Lit}
    (hagr : Agrees a pa) (hl : evalLit a l = false) (hvb : l.natAbs < 4294967295) :
    falsifyLit pa l ≠ none := by
  simp only [falsifyLit, hvb, ↓reduceIte]
  have hval : a l.natAbs = !(litSign l) := evalLit_false_iff.mp hl
  cases hget : pa.get l.natAbs with
  | none => simp
  | some b0 =>
    have hb0 : b0 = !(litSign l) := (hagr l.natAbs b0 hget).symm.trans hval
    simp [hb0]

theorem assertLit_sound {a : Assign} {pa pa' : PartAssign} {l : Lit}
    (hagr : Agrees a pa) (ha : assertLit pa l = some pa') (hl : evalLit a l = true) :
    Agrees a pa' := by
  simp only [assertLit] at ha
  split at ha
  · rename_i hvb
    have hval : a l.natAbs = litSign l := evalLit_true_iff.mp hl
    cases hget : pa.get l.natAbs with
    | none =>
      rw [hget] at ha
      injection ha with hpa
      subst hpa
      intro v b hv
      by_cases heq : l.natAbs = v
      · subst heq
        rw [NatTrie.get_set_same _ _ _ hvb] at hv
        injection hv with hb
        rw [← hb, hval]
      · rw [NatTrie.get_set_ne l.natAbs v pa _ heq] at hv
        exact hagr v b hv
    | some b0 =>
      rw [hget] at ha
      by_cases hbeq : (b0 == litSign l) = true
      · simp only [hbeq, ↓reduceIte] at ha
        injection ha with hpa
        subst hpa
        exact hagr
      · simp only [hbeq, ↓reduceIte] at ha
        contradiction
  · contradiction

theorem assertLit_ne_none {a : Assign} {pa : PartAssign} {l : Lit}
    (hagr : Agrees a pa) (hl : evalLit a l = true) (hvb : l.natAbs < 4294967295) :
    assertLit pa l ≠ none := by
  simp only [assertLit, hvb, ↓reduceIte]
  have hval : a l.natAbs = litSign l := evalLit_true_iff.mp hl
  cases hget : pa.get l.natAbs with
  | none => simp
  | some b0 =>
    have hb0 : b0 = litSign l := (hagr l.natAbs b0 hget).symm.trans hval
    simp [hb0]

theorem assumeNegClause_sound {a : Assign} {pa pa' : PartAssign} {cl : Clause}
    (hagr : Agrees a pa) (h : assumeNegClause pa cl = some pa') (hcl : evalClause a cl = false) :
    Agrees a pa' := by
  induction cl generalizing pa with
  | nil =>
    simp [assumeNegClause] at h; subst h; exact hagr
  | cons l ls ih =>
    simp only [assumeNegClause] at h
    simp only [evalClause, List.any_cons, Bool.or_eq_false_iff] at hcl
    cases hf : falsifyLit pa l with
    | none => rw [hf] at h; contradiction
    | some pa1 => rw [hf] at h; exact ih (falsifyLit_sound hagr hf hcl.1) h hcl.2

theorem assumeNegClause_ne_none {a : Assign} {pa : PartAssign} {cl : Clause}
    (hagr : Agrees a pa) (hcl : evalClause a cl = false)
    (hvb : ∀ l ∈ cl, l.natAbs < 4294967295) :
    assumeNegClause pa cl ≠ none := by
  induction cl generalizing pa with
  | nil => simp [assumeNegClause]
  | cons l ls ih =>
    simp only [evalClause, List.any_cons, Bool.or_eq_false_iff] at hcl
    simp only [assumeNegClause]
    cases hf : falsifyLit pa l with
    | none => exact absurd hf (falsifyLit_ne_none hagr hcl.1 (hvb l (List.Mem.head _)))
    | some pa1 => exact ih (falsifyLit_sound hagr hf hcl.1) hcl.2 (fun x hx => hvb x (List.Mem.tail _ hx))

inductive ClauseStatus where
  | conflict
  | unit (l : Lit)
  | nonUnit

def inspectClause (pa : PartAssign) : Clause → Option Lit → ClauseStatus
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
    let v := l.natAbs
    let reqTrue := litSign l
    match pa.get v with
    | some b =>
      if b == reqTrue then .nonUnit
      else inspectClause pa ls acc
    | none =>
      match acc with
      | none => inspectClause pa ls (some l)
      | some u =>
        if u == l then inspectClause pa ls (some u)
        else .nonUnit

private theorem inspectClause_some_ne_conflict (pa : PartAssign) (cl : Clause) (u : Lit) :
    inspectClause pa cl (some u) ≠ .conflict := by
  induction cl with
  | nil => simp [inspectClause]
  | cons x xs ih =>
    simp only [inspectClause]
    cases pa.get x.natAbs with
    | none =>
      by_cases hux : (u == x) = true
      · simp [hux, ih]
      · simp [hux]
    | some b =>
      by_cases hbx : (b == litSign x) = true
      · simp [hbx]
      · simp [hbx, ih]

private theorem inspectClause_some_unit (pa : PartAssign) (cl : Clause) (u w : Lit)
    (h : inspectClause pa cl (some u) = .unit w) : w = u := by
  induction cl with
  | nil => simp [inspectClause] at h; exact h.symm
  | cons x xs ih =>
    simp only [inspectClause] at h
    cases hget : pa.get x.natAbs with
    | none =>
      simp only [hget] at h
      by_cases hux : (u == x) = true
      · simp only [hux, ↓reduceIte] at h; exact ih h
      · simp only [hux, ↓reduceIte] at h; contradiction
    | some b =>
      simp only [hget] at h
      by_cases hbx : (b == litSign x) = true
      · simp only [hbx, ↓reduceIte] at h; contradiction
      · simp only [hbx, ↓reduceIte] at h; exact ih h

theorem inspectClause_sound_aux {a : Assign} {pa : PartAssign} {cl : Clause} {acc : Option Lit}
    (hagr : Agrees a pa)
    (hacc : ∀ u, acc = some u → evalLit a u = false) :
    (inspectClause pa cl acc = .conflict → evalClause a cl = false) ∧
    (∀ w, inspectClause pa cl acc = .unit w → evalClause a cl = true → evalLit a w = true) := by
  induction cl generalizing acc with
  | nil =>
    cases acc with
    | none => exact ⟨fun _ => rfl, fun w hw => by simp [inspectClause] at hw⟩
    | some u => exact ⟨fun hc => by simp [inspectClause] at hc, fun w hw hce => by simp [evalClause] at hce⟩
  | cons l ls ih =>
    constructor
    · intro hconf
      simp only [inspectClause] at hconf
      cases hget : pa.get l.natAbs with
      | none =>
        rw [hget] at hconf
        cases acc with
        | none => exact absurd hconf (inspectClause_some_ne_conflict pa ls l)
        | some u =>
          by_cases hul : (u == l) = true
          · simp only [hul, ↓reduceIte] at hconf
            exact absurd hconf (inspectClause_some_ne_conflict pa ls u)
          · simp only [hul, ↓reduceIte] at hconf; contradiction
      | some b =>
        rw [hget] at hconf
        by_cases hbl : (b == litSign l) = true
        · simp only [hbl, ↓reduceIte] at hconf; contradiction
        · simp only [hbl, ↓reduceIte] at hconf
          have hval := hagr l.natAbs b hget
          have hlf : evalLit a l = false := evalLit_false_iff.mpr (by
            rw [hval]
            cases b <;> cases hls : litSign l <;> simp_all)
          simp only [evalClause, List.any_cons, hlf, Bool.false_or]
          exact (ih hacc).1 hconf
    · intro w hw hcl
      simp only [inspectClause] at hw
      simp only [evalClause, List.any_cons, Bool.or_eq_true] at hcl
      cases hget : pa.get l.natAbs with
      | none =>
        rw [hget] at hw
        cases acc with
        | none =>
          have hweql : w = l := inspectClause_some_unit pa ls l w hw
          subst hweql
          by_cases hlt : evalLit a w = true
          · exact hlt
          · have hlf : evalLit a w = false := Bool.eq_false_iff.mpr hlt
            have hls : evalClause a ls = true := by
              rcases hcl with hl | hls
              · rw [hl] at hlf; contradiction
              · exact hls
            exact (ih (fun u hu => by injection hu with heq; rw [← heq]; exact hlf)).2 w hw hls
        | some u =>
          by_cases hul : (u == l) = true
          · simp only [hul, ↓reduceIte] at hw
            have hu_eq : u = l := beq_iff_eq.mp hul
            have hlf : evalLit a l = false := by rw [← hu_eq]; exact hacc u rfl
            have hls : evalClause a ls = true := by
              rcases hcl with hl | hls
              · rw [hl] at hlf; contradiction
              · exact hls
            exact (ih hacc).2 w hw hls
          · simp only [hul, ↓reduceIte] at hw; contradiction
      | some b =>
        rw [hget] at hw
        by_cases hbl : (b == litSign l) = true
        · simp only [hbl, ↓reduceIte] at hw; contradiction
        · simp only [hbl, ↓reduceIte] at hw
          have hval := hagr l.natAbs b hget
          have hlf : evalLit a l = false := evalLit_false_iff.mpr (by
            rw [hval]
            cases b <;> cases hls : litSign l <;> simp_all)
          have hls : evalClause a ls = true := by
            rcases hcl with hl | hls
            · rw [hl] at hlf; contradiction
            · exact hls
          exact (ih hacc).2 w hw hls

theorem inspectClause_sound {a : Assign} {pa : PartAssign} {cl : Clause}
    (hagr : Agrees a pa) (htrue : evalClause a cl = true) :
    (inspectClause pa cl none = .conflict → False) ∧
    (∀ u, inspectClause pa cl none = .unit u → evalLit a u = true) := by
  have h := @inspectClause_sound_aux a pa cl none hagr (fun _ hc => by contradiction)
  exact ⟨fun hc => by have := h.1 hc; rw [htrue] at this; contradiction, fun u hu => h.2 u hu htrue⟩

def rupLoop (db : ClauseDB) (pa : PartAssign) : List Int → Bool
  | [] => false
  | h :: hs =>
    if h <= 0 then false
    else
      match db.get h.natAbs with
      | none => false
      | some cl =>
        match inspectClause pa cl none with
        | .conflict => true
        | .unit u =>
          if u.natAbs < 4294967295 then
            match assertLit pa u with
            | none => true
            | some pa' => rupLoop db pa' hs
          else false
        | .nonUnit => false

theorem rupLoop_sound {a : Assign} {db : ClauseDB} {pa : PartAssign} {hints : List Int}
    (hdb : DBSatisfied a db) (hagr : Agrees a pa) (hrup : rupLoop db pa hints = true) : False := by
  induction hints generalizing pa with
  | nil => simp [rupLoop] at hrup
  | cons h hs ih =>
    simp only [rupLoop] at hrup
    split at hrup
    · contradiction
    · cases hget : db.get h.natAbs with
      | none => rw [hget] at hrup; contradiction
      | some cl =>
        simp only [hget] at hrup
        have hcl : evalClause a cl = true := hdb h.natAbs cl hget
        have hinsp := inspectClause_sound hagr hcl
        cases hst : inspectClause pa cl none with
        | conflict => exact hinsp.1 hst
        | unit u =>
          simp only [hst] at hrup
          split at hrup
          · rename_i hub
            have hu : evalLit a u = true := hinsp.2 u hst
            cases ha : assertLit pa u with
            | none => exact absurd ha (assertLit_ne_none hagr hu hub)
            | some pa' =>
              simp only [ha] at hrup
              exact ih (assertLit_sound hagr ha hu) hrup
          · contradiction
        | nonUnit => simp only [hst] at hrup; contradiction

def checkRup (db : ClauseDB) (cl : Clause) (hints : List Int) : Bool :=
  if cl.all (fun l => decide (l.natAbs < 4294967295)) then
    match assumeNegClause NatTrie.empty cl with
    | none => true
    | some pa => rupLoop db pa hints
  else false

theorem checkRup_sound {a : Assign} {db : ClauseDB} {cl : Clause} {hints : List Int}
    (hdb : DBSatisfied a db) (h : checkRup db cl hints = true) :
    evalClause a cl = true := by
  by_cases hcl : evalClause a cl = true
  · exact hcl
  · have hclf : evalClause a cl = false := Bool.eq_false_iff.mpr hcl
    have hagr0 : Agrees a NatTrie.empty := fun v b hg => by simp [NatTrie.get] at hg
    simp only [checkRup] at h
    split at h
    · rename_i hvb
      simp only [List.all_eq_true, decide_eq_true_eq] at hvb
      cases ha : assumeNegClause NatTrie.empty cl with
      | none => exact absurd ha (assumeNegClause_ne_none hagr0 hclf hvb)
      | some pa =>
        rw [ha] at h
        exact False.elim (rupLoop_sound hdb (assumeNegClause_sound hagr0 ha hclf) h)
    · contradiction

-- =========================================================================
-- RAT support (negative hints in LRAT)
-- =========================================================================

def splitRatHintsRest : List Int → List Int × List (Nat × List Int)
  | [] => ([], [])
  | h :: hs =>
    if h < 0 then
      let (pos, rest) := splitRatHintsRest hs
      ([], (h.natAbs, pos) :: rest)
    else
      let (pos, rest) := splitRatHintsRest hs
      (h :: pos, rest)

def splitRatHints : List Int → List Int × List (Nat × List Int)
  | [] => ([], [])
  | h :: hs =>
    if h < 0 then
      let (pos, rest) := splitRatHintsRest hs
      ([], (h.natAbs, pos) :: rest)
    else
      let (pos, rest) := splitRatHints hs
      (h :: pos, rest)

def findRatBlock (cid : Nat) : List (Nat × List Int) → Option (List Int)
  | [] => none
  | (c, hs) :: rest => if c == cid then some hs else findRatBlock cid rest

def checkRat (db : ClauseDB) (cl : Clause) (hints : List Int) : Bool :=
  match cl with
  | [] => checkRup db [] hints
  | p :: _ =>
    if hints.all (· > 0) then checkRup db cl hints
    else if p == 0 then false
    else if !cl.all (fun l => decide (l.natAbs < 4294967295)) then false
    else
      match assumeNegClause NatTrie.empty cl with
      | none => true
      | some pa0 =>
        let (posInit, blocks) := splitRatHints hints
        if !posInit.isEmpty && rupLoop db pa0 posInit then true
        else
          db.all fun cid c =>
            if c.contains (-p) then
              match findRatBlock cid blocks with
              | none => false
              | some subHints =>
                let rem := c.filter (· != -p)
                if !rem.all (fun l => decide (l.natAbs < 4294967295)) then false
                else
                  match assumeNegClause pa0 rem with
                  | none => true
                  | some pa1 => rupLoop db pa1 subHints
            else true

private theorem evalLit_flip_ne (a : Assign) (v : Nat) (l : Lit) (hne : l.natAbs ≠ v) :
    evalLit (fun u => if u == v then !(a v) else a u) l = evalLit a l := by
  simp only [evalLit]
  have hf : (l.natAbs == v) = false := beq_false_of_ne hne
  split <;> simp [hf]

theorem checkStep_sound {db : ClauseDB} {cid : Nat} {cl : Clause} {hints : List Int}
    (hcb : cid < 4294967295)
    (hsat : DBSatisfiable db) (hstep : checkRat db cl hints = true) :
    DBSatisfiable (db.set cid cl) := by
  obtain ⟨a, ha⟩ := hsat
  by_cases hcl : evalClause a cl = true
  · refine ⟨a, fun id' c' hget => ?_⟩
    by_cases hid : cid = id'
    · subst hid; rw [NatTrie.get_set_same _ _ _ hcb] at hget; injection hget with hc; rw [← hc]; exact hcl
    · rw [NatTrie.get_set_ne cid id' db cl hid] at hget; exact ha id' c' hget
  · have hclf : evalClause a cl = false := Bool.eq_false_iff.mpr hcl
    cases cl with
    | nil =>
      simp only [checkRat] at hstep
      exact False.elim (by have := checkRup_sound ha hstep; rw [this] at hclf; contradiction)
    | cons p ps =>
      simp only [checkRat] at hstep
      by_cases hallpos : (hints.all (· > 0)) = true
      · simp only [hallpos, ↓reduceIte] at hstep
        exact False.elim (by have := checkRup_sound ha hstep; rw [this] at hclf; contradiction)
      · simp only [hallpos, ↓reduceIte] at hstep
        by_cases hpz : (p == 0) = true
        · simp only [hpz, ↓reduceIte] at hstep; contradiction
        · simp only [hpz, ↓reduceIte] at hstep
          by_cases hclb : (!(p :: ps).all (fun l => decide (l.natAbs < 4294967295))) = true
          · simp only [hclb, ↓reduceIte] at hstep; contradiction
          · simp only [hclb, ↓reduceIte] at hstep
            have hvb : ∀ l ∈ (p :: ps), l.natAbs < 4294967295 := by
              have : (p :: ps).all (fun l => decide (l.natAbs < 4294967295)) = true := by
                cases h : (p :: ps).all (fun l => decide (l.natAbs < 4294967295)) <;> simp_all
              simpa [List.all_eq_true, decide_eq_true_eq] using this
            have hp0 : p ≠ 0 := by intro h; apply hpz; exact beq_iff_eq.mpr h
            have hagr0 : Agrees a NatTrie.empty := fun v b hg => by simp [NatTrie.get] at hg
            cases ha0 : assumeNegClause NatTrie.empty (p :: ps) with
            | none => exact absurd ha0 (assumeNegClause_ne_none hagr0 hclf hvb)
            | some pa0 =>
              rw [ha0] at hstep
              have hagr : Agrees a pa0 := assumeNegClause_sound hagr0 ha0 hclf
              by_cases hrup : (!(splitRatHints hints).1.isEmpty && rupLoop db pa0 (splitRatHints hints).1) = true
              · simp only [Bool.and_eq_true] at hrup
                exact False.elim (rupLoop_sound ha hagr hrup.2)
              · simp only [hrup, ↓reduceIte] at hstep
                let a' : Assign := fun v => if v == p.natAbs then !(a p.natAbs) else a v
                have hp_false : evalLit a p = false := by
                  simp only [evalClause, List.any_cons, Bool.or_eq_false_iff] at hclf; exact hclf.1
                have hp_true' : evalLit a' p = true := by
                  have hfp : a' p.natAbs = !(a p.natAbs) := by simp [a']
                  have hfa : a p.natAbs = !(litSign p) := evalLit_false_iff.mp hp_false
                  apply evalLit_true_iff.mpr
                  rw [hfp, hfa, Bool.not_not]
                have hcl' : evalClause a' (p :: ps) = true := by simp [evalClause, hp_true']
                refine ⟨a', fun id' c' hget => ?_⟩
                by_cases hid : cid = id'
                · subst hid; rw [NatTrie.get_set_same _ _ _ hcb] at hget; injection hget with hc; rw [← hc]; exact hcl'
                · rw [NatTrie.get_set_ne cid id' db (p :: ps) hid] at hget
                  have hc_true : evalClause a c' = true := ha id' c' hget
                  by_cases hcp : c'.contains (-p) = true
                  · have hall := NatTrie.all_sound _ db hstep id' c' hget
                    simp only [hcp, ↓reduceIte] at hall
                    cases hfb : findRatBlock id' (splitRatHints hints).2 with
                    | none => rw [hfb] at hall; contradiction
                    | some subHints =>
                      rw [hfb] at hall
                      by_cases hremb : (!(c'.filter (· != -p)).all (fun l => decide (l.natAbs < 4294967295))) = true
                      · simp only [hremb, ↓reduceIte] at hall; contradiction
                      · simp only [hremb, ↓reduceIte] at hall
                        have hremvb : ∀ l ∈ c'.filter (· != -p), l.natAbs < 4294967295 := by
                          have hball : (c'.filter (· != -p)).all (fun l => decide (l.natAbs < 4294967295)) = true := by
                            cases h : (c'.filter (· != -p)).all (fun l => decide (l.natAbs < 4294967295)) <;> simp_all
                          intro l hl
                          exact decide_eq_true_eq.mp (List.all_eq_true.mp hball l hl)
                        by_cases hc'_true' : evalClause a' c' = true
                        · exact hc'_true'
                        · have hc'_false' : evalClause a' c' = false := Bool.eq_false_iff.mpr hc'_true'
                          have hrem_false : evalClause a (c'.filter (· != -p)) = false := by
                            simp only [evalClause, List.any_eq_false, List.mem_filter, bne_iff_ne]
                            intro l ⟨hlmem, hlne⟩
                            have hla' : evalLit a' l = false := by
                              simp only [evalClause, List.any_eq_false] at hc'_false'
                              exact Bool.eq_false_iff.mpr (hc'_false' l hlmem)
                            by_cases hvar : l.natAbs = p.natAbs
                            · have hlor : l = p ∨ l = -p := Int.natAbs_eq_natAbs_iff.mp hvar
                              rcases hlor with rfl | rfl
                              · rw [hp_true'] at hla'; contradiction
                              · exact absurd rfl hlne
                            · have hfl := evalLit_flip_ne a p.natAbs l hvar
                              change evalLit a' l = evalLit a l at hfl
                              rw [← hfl]
                              simp [hla']
                          cases ha1 : assumeNegClause pa0 (c'.filter (· != -p)) with
                          | none => exact absurd ha1 (assumeNegClause_ne_none hagr hrem_false hremvb)
                          | some pa1 =>
                            simp only [ha1] at hall
                            exact False.elim (rupLoop_sound ha (assumeNegClause_sound hagr ha1 hrem_false) hall)
                  · simp only [evalClause, List.any_eq_true] at hc_true ⊢
                    obtain ⟨l, hlmem, hlt⟩ := hc_true
                    refine ⟨l, hlmem, ?_⟩
                    by_cases hvar : l.natAbs = p.natAbs
                    · have hlor : l = p ∨ l = -p := Int.natAbs_eq_natAbs_iff.mp hvar
                      rcases hlor with rfl | rfl
                      · rw [hp_false] at hlt; contradiction
                      · exact absurd (List.elem_eq_true_of_mem hlmem) hcp
                    · have hfl := evalLit_flip_ne a p.natAbs l hvar
                      change evalLit a' l = evalLit a l at hfl
                      rw [hfl]
                      exact hlt

-- =========================================================================
-- Top-level LRAT execution and theorem
-- =========================================================================

def loadCNF (cnf : CNF) : ClauseDB :=
  (cnf.zip (List.range cnf.length)).foldl (fun db (cl, idx) => db.set (idx + 1) cl) NatTrie.empty

theorem loadCNF_sound {a : Assign} {cnf : CNF} (h : Satisfies a cnf)
    (hlen : cnf.length < 4294967294) :
    DBSatisfied a (loadCNF cnf) := by
  suffices ∀ (pairs : List (Clause × Nat)) (db : ClauseDB),
      DBSatisfied a db →
      (∀ cl idx, (cl, idx) ∈ pairs → cl ∈ cnf ∧ idx + 1 < 4294967295) →
      DBSatisfied a (pairs.foldl (fun d (cl, idx) => d.set (idx + 1) cl) db) by
    apply this (cnf.zip (List.range cnf.length)) NatTrie.empty
    · intro cid cl hget; simp [NatTrie.get] at hget
    · intro cl idx hmem
      have hz := List.of_mem_zip hmem
      have hidx : idx < cnf.length := List.mem_range.mp hz.2
      exact ⟨hz.1, by omega⟩
  intro pairs db hdb hpairs
  induction pairs generalizing db with
  | nil => exact hdb
  | cons p ps ih =>
    rcases p with ⟨cl, idx⟩
    have hmem := hpairs cl idx (List.Mem.head _)
    apply ih
    · intro id' c' hget
      by_cases hid : idx + 1 = id'
      · subst hid; rw [NatTrie.get_set_same _ _ _ hmem.2] at hget; injection hget with hc; rw [← hc]
        exact h cl hmem.1
      · rw [NatTrie.get_set_ne (idx + 1) id' db cl hid] at hget
        exact hdb id' c' hget
    · intro cl' idx' hmem'
      exact hpairs cl' idx' (List.Mem.tail _ hmem')

def runLratSteps (db : ClauseDB) : List LratStep → Bool
  | [] => false
  | .del ids :: rest =>
    let db' := ids.foldl (fun d id => d.erase id) db
    runLratSteps db' rest
  | .add cid cl hints :: rest =>
    if cid < 4294967295 then
      if checkRat db cl hints then
        if cl.isEmpty then true
        else runLratSteps (db.set cid cl) rest
      else false
    else false

theorem delList_sound {a : Assign} {db : ClauseDB} {ids : List Nat} (h : DBSatisfied a db) :
    DBSatisfied a (ids.foldl (fun d id => d.erase id) db) := by
  induction ids generalizing db with
  | nil => exact h
  | cons id rest ih =>
    apply ih
    intro cid cl hget
    exact h cid cl (NatTrie.get_erase_ne db id cid cl hget)

theorem runLratSteps_sound {db : ClauseDB} {steps : List LratStep}
    (hsat : DBSatisfiable db) (hrun : runLratSteps db steps = true) : False := by
  induction steps generalizing db with
  | nil => simp [runLratSteps] at hrun
  | cons st rest ih =>
    cases st with
    | del ids =>
      simp only [runLratSteps] at hrun
      obtain ⟨a, ha⟩ := hsat
      exact ih ⟨a, delList_sound ha⟩ hrun
    | add cid cl hints =>
      simp only [runLratSteps] at hrun
      split at hrun
      · rename_i hcb
        split at hrun
        · rename_i hok
          split at hrun
          · rename_i hemp
            have hemp' : cl = [] := List.isEmpty_iff.mp hemp
            subst hemp'
            obtain ⟨a, ha⟩ := hsat
            have hfalse := checkStep_sound (cid := cid) hcb ⟨a, ha⟩ hok
            obtain ⟨a', ha'⟩ := hfalse
            have hc := ha' cid [] (NatTrie.get_set_same cid db [] hcb)
            simp [evalClause] at hc
          · exact ih (checkStep_sound hcb hsat hok) hrun
        · contradiction
      · contradiction

def checkLratProof (cnf : CNF) (steps : List LratStep) : Bool :=
  if cnf.length < 4294967294 then runLratSteps (loadCNF cnf) steps else false

theorem checkLratProof_sound {cnf : CNF} {steps : List LratStep}
    (h : checkLratProof cnf steps = true) : ¬ Satisfiable cnf := by
  intro ⟨a, ha⟩
  simp only [checkLratProof] at h
  split at h
  · rename_i hlen
    exact runLratSteps_sound ⟨a, loadCNF_sound ha hlen⟩ h
  · contradiction

theorem not_colorable_of_lrat {n k : Nat} {edges : List (Nat × Nat)} {steps : List LratStep}
    (h : checkLratProof (coloringCNF n k edges) steps = true) :
    ¬ Colorable n k edges :=
  not_colorable_of_unsat (checkLratProof_sound h)

-- 3. Explicit k-coloring witness checker

def checkColoring (n k : Nat) (edges : List (Nat × Nat)) (colors : Array Nat) : Bool :=
  (colors.size == n) &&
  (List.range n).all (fun v => decide (colors[v]! < k)) &&
  edges.all (fun p => p.1 < n && p.2 < n && (colors[p.1]! != colors[p.2]!))

theorem checkColoring_sound {n k : Nat} {edges : List (Nat × Nat)} {colors : Array Nat}
    (h : checkColoring n k edges colors = true) :
    Colorable n k edges := by
  simp only [checkColoring, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  obtain ⟨⟨hsz, hbd⟩, hed⟩ := h
  refine ⟨fun v => if v < n then colors[v]! else 0, ?_, ?_⟩
  · intro v hv
    simp [hv, hbd v hv]
  · intro e he
    have hhe := hed e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hhe
    simp [hhe.1.1, hhe.1.2, hhe.2]

-- 4. Exact S_5 color symmetry equivalence (K3 + 4th common neighbor) & CubeTree partition coverage

def hasUndirEdge (edges : List (Nat × Nat)) (u v : Nat) : Bool :=
  edges.contains (u, v) || edges.contains (v, u)

def swapColors (a b x : Nat) : Nat :=
  if x == a then b else if x == b then a else x

theorem swapColors_lt {k a b x : Nat} (ha : a < k) (hb : b < k) (hx : x < k) :
    swapColors a b x < k := by
  by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all [swapColors]

theorem swapColors_inj {a b x y : Nat} (h : swapColors a b x = swapColors a b y) : x = y := by
  simp only [swapColors] at h
  by_cases hxa : x = a <;> by_cases hya : y = a <;>
    by_cases hxb : x = b <;> by_cases hyb : y = b <;>
    simp_all

theorem validColoring_swap {n k : Nat} {edges : List (Nat × Nat)} {c : Nat → Nat}
    (hc : ValidColoring n k edges c) {a b : Nat} (ha : a < k) (hb : b < k) :
    ValidColoring n k edges (fun v => swapColors a b (c v)) := by
  refine ⟨fun v hv => swapColors_lt ha hb (hc.1 v hv), ?_⟩
  intro e he
  intro heq
  exact hc.2 e he (swapColors_inj heq)

theorem validColoring_undir_ne {n k : Nat} {edges : List (Nat × Nat)} {c : Nat → Nat}
    (hc : ValidColoring n k edges c) {u v : Nat} (h : hasUndirEdge edges u v = true) :
    c u ≠ c v := by
  simp only [hasUndirEdge, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h1 | h2
  · exact hc.2 (u, v) h1
  · exact Ne.symm (hc.2 (v, u) h2)

theorem canonical_k3_v4_coloring {n : Nat} {edges : List (Nat × Nat)} {c : Nat → Nat}
    (hc : ValidColoring n 5 edges c)
    {t0 t1 t2 v3 : Nat}
    (ht0 : t0 < n) (ht1 : t1 < n) (ht2 : t2 < n) (hv3 : v3 < n)
    (he01 : hasUndirEdge edges t0 t1 = true)
    (he02 : hasUndirEdge edges t0 t2 = true)
    (he12 : hasUndirEdge edges t1 t2 = true)
    (hev0 : hasUndirEdge edges t0 v3 = true)
    (hev1 : hasUndirEdge edges t1 v3 = true) :
    ∃ c' : Nat → Nat, ValidColoring n 5 edges c' ∧
      c' t0 = 0 ∧ c' t1 = 1 ∧ c' t2 = 2 ∧ c' v3 < 4 := by
  let c1 := fun v => swapColors 0 (c t0) (c v)
  have hc1 : ValidColoring n 5 edges c1 := validColoring_swap hc (by omega) (hc.1 t0 ht0)
  have ht0_1 : c1 t0 = 0 := by simp [c1, swapColors]
  have ht1_ne0 : c1 t1 ≠ 0 := ht0_1 ▸ Ne.symm (validColoring_undir_ne hc1 he01)
  let c2 := fun v => swapColors 1 (c1 t1) (c1 v)
  have hc2 : ValidColoring n 5 edges c2 := validColoring_swap hc1 (by omega) (hc1.1 t1 ht1)
  have ht0_2 : c2 t0 = 0 := by
    simp only [c2, swapColors, ht0_1]
    have h01 : (0 : Nat) ≠ 1 := by omega
    have h0c : 0 ≠ c1 t1 := Ne.symm ht1_ne0
    simp [h01, h0c]
  have ht1_2 : c2 t1 = 1 := by simp [c2, swapColors]
  have ht2_ne0 : c2 t2 ≠ 0 := ht0_2 ▸ Ne.symm (validColoring_undir_ne hc2 he02)
  have ht2_ne1 : c2 t2 ≠ 1 := ht1_2 ▸ Ne.symm (validColoring_undir_ne hc2 he12)
  let c3 := fun v => swapColors 2 (c2 t2) (c2 v)
  have hc3 : ValidColoring n 5 edges c3 := validColoring_swap hc2 (by omega) (hc2.1 t2 ht2)
  have ht0_3 : c3 t0 = 0 := by
    simp only [c3, swapColors, ht0_2]
    have h02 : (0 : Nat) ≠ 2 := by omega
    have h0c : 0 ≠ c2 t2 := Ne.symm ht2_ne0
    simp [h02, h0c]
  have ht1_3 : c3 t1 = 1 := by
    simp only [c3, swapColors, ht1_2]
    have h12 : (1 : Nat) ≠ 2 := by omega
    have h1c : 1 ≠ c2 t2 := Ne.symm ht2_ne1
    simp [h12, h1c]
  have ht2_3 : c3 t2 = 2 := by simp [c3, swapColors]
  by_cases hv4 : c3 v3 = 4
  · let c4 := fun v => swapColors 3 4 (c3 v)
    have hc4 : ValidColoring n 5 edges c4 := validColoring_swap hc3 (by omega) (by omega)
    refine ⟨c4, hc4, ?_, ?_, ?_, ?_⟩
    · simp [c4, swapColors, ht0_3]
    · simp [c4, swapColors, ht1_3]
    · simp [c4, swapColors, ht2_3]
    · simp [c4, swapColors, hv4]
  · refine ⟨c3, hc3, ht0_3, ht1_3, ht2_3, ?_⟩
    have hlt := hc3.1 v3 hv3
    omega

inductive CubeTree where
  | leaf (assign : List (Nat × Nat)) : CubeTree
  | conflict (u : Nat) : CubeTree
  | sym4 (v : Nat) : CubeTree
  | branch (v : Nat) (children : List CubeTree) : CubeTree

def CubeTree.leaves : CubeTree → List (List (Nat × Nat))
  | .leaf a => [a]
  | .conflict _ => []
  | .sym4 _ => []
  | .branch _ cs => cs.flatMap CubeTree.leaves

def checkTreeChildren (n k : Nat) (edges : List (Nat × Nat)) (v3 : Nat) (pinned : List (Nat × Nat))
    (v : Nat) (go : List (Nat × Nat) → CubeTree → Bool) : Nat → List CubeTree → Bool
  | _, [] => true
  | col, ch :: rest =>
    let okCh := match ch with
      | .conflict u => hasUndirEdge edges u v && pinned.contains (u, col)
      | .sym4 sv => (sv == v) && (sv == v3) && (col == 4)
      | _ => go ((v, col) :: pinned) ch
    okCh && checkTreeChildren n k edges v3 pinned v go (col + 1) rest

def CubeTree.coversAux (n k : Nat) (edges : List (Nat × Nat)) (v3 : Nat) :
    Nat → List (Nat × Nat) → CubeTree → Bool
  | 0, _, _ => false
  | _ + 1, pinned, .leaf assign => pinned.all (fun p => assign.contains p) && assign.all (fun p => pinned.contains p)
  | _ + 1, _, .conflict _ => false
  | _ + 1, _, .sym4 _ => false
  | fuel + 1, pinned, .branch v cs =>
    (v < n) && (cs.length == k) && checkTreeChildren n k edges v3 pinned v (CubeTree.coversAux n k edges v3 fuel) 0 cs

def CubeTree.covers (n k : Nat) (edges : List (Nat × Nat)) (v3 : Nat) (pinned : List (Nat × Nat)) (t : CubeTree) : Bool :=
  CubeTree.coversAux n k edges v3 (n + 2) pinned t

theorem checkTreeChildren_sound (n k : Nat) (edges : List (Nat × Nat)) (v3 : Nat)
    (go : List (Nat × Nat) → CubeTree → Bool)
    (pinned : List (Nat × Nat)) (v : Nat) (c : Nat → Nat)
    (hc : ValidColoring n k edges c) (hv3 : c v3 < 4)
    (hpinned : ∀ p ∈ pinned, c p.1 = p.2) :
    ∀ (col0 : Nat) (cs : List CubeTree),
      (∀ t' ∈ cs, ∀ p, (∀ q ∈ p, c q.1 = q.2) → go p t' = true → ∃ a ∈ t'.leaves, ∀ q ∈ a, c q.1 = q.2) →
      checkTreeChildren n k edges v3 pinned v go col0 cs = true →
      col0 ≤ c v → c v < col0 + cs.length →
      ∃ a ∈ cs.flatMap CubeTree.leaves, ∀ p ∈ a, c p.1 = p.2 := by
  intro col0 cs hgo hchk hlo hhi
  induction cs generalizing col0 with
  | nil => simp at hhi; omega
  | cons ch rest ih =>
    simp only [checkTreeChildren, Bool.and_eq_true] at hchk
    obtain ⟨hok, hrest⟩ := hchk
    by_cases heq : c v = col0
    · cases ch with
      | conflict u =>
        simp only [Bool.and_eq_true, List.contains_iff_mem] at hok
        have hne := validColoring_undir_ne hc hok.1
        have hcu := hpinned (u, col0) hok.2
        exact absurd (hcu.trans heq.symm) hne
      | sym4 sv =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨⟨rfl, rfl⟩, rfl⟩
        omega
      | leaf a =>
        have hr := hgo (.leaf a) (List.Mem.head _) ((v, col0) :: pinned) (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hm
          · exact heq
          · exact hpinned p hm) hok
        obtain ⟨a', ha', hsat⟩ := hr
        exact ⟨a', List.mem_flatMap.mpr ⟨.leaf a, List.Mem.head _, ha'⟩, hsat⟩
      | branch vb csb =>
        have hr := hgo (.branch vb csb) (List.Mem.head _) ((v, col0) :: pinned) (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hm
          · exact heq
          · exact hpinned p hm) hok
        obtain ⟨a', ha', hsat⟩ := hr
        exact ⟨a', List.mem_flatMap.mpr ⟨.branch vb csb, List.Mem.head _, ha'⟩, hsat⟩
    · have ih_r := ih (col0 + 1) (fun t' ht' => hgo t' (List.Mem.tail _ ht')) hrest (by omega) (by simp at hhi; omega)
      obtain ⟨a', ha', hsat⟩ := ih_r
      exact ⟨a', List.mem_flatMap.mpr (by
        obtain ⟨t', ht', ha''⟩ := List.mem_flatMap.mp ha'
        exact ⟨t', List.Mem.tail _ ht', ha''⟩), hsat⟩

theorem CubeTree.coversAux_sound {n k : Nat} {edges : List (Nat × Nat)} {v3 : Nat}
    {fuel : Nat} {pinned : List (Nat × Nat)} {t : CubeTree}
    (h : CubeTree.coversAux n k edges v3 fuel pinned t = true)
    {c : Nat → Nat} (hc : ValidColoring n k edges c) (hv3 : c v3 < 4)
    (hpinned : ∀ p ∈ pinned, c p.1 = p.2) :
    ∃ a ∈ t.leaves, ∀ p ∈ a, c p.1 = p.2 := by
  induction fuel generalizing pinned t with
  | zero => simp [CubeTree.coversAux] at h
  | succ f ih =>
    cases t with
    | leaf assign =>
      simp only [CubeTree.coversAux, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      refine ⟨assign, by simp [CubeTree.leaves], fun p hp => hpinned p (h.2 p hp)⟩
    | conflict _ => simp [CubeTree.coversAux] at h
    | sym4 _ => simp [CubeTree.coversAux] at h
    | branch v cs =>
      simp only [CubeTree.coversAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨hv, hlen⟩, hch⟩ := h
      have hcv : c v < 0 + cs.length := by rw [Nat.zero_add, hlen]; exact hc.1 v hv
      simpa [CubeTree.leaves] using checkTreeChildren_sound n k edges v3 (CubeTree.coversAux n k edges v3 f) pinned v c hc hv3 hpinned 0 cs
        (fun t' _ p hp hcov => ih hcov hp) hch (Nat.zero_le _) hcv

theorem CubeTree.covers_sound {n k : Nat} {edges : List (Nat × Nat)} {v3 : Nat}
    {pinned : List (Nat × Nat)} {t : CubeTree}
    (h : CubeTree.covers n k edges v3 pinned t = true)
    {c : Nat → Nat} (hc : ValidColoring n k edges c) (hv3 : c v3 < 4)
    (hpinned : ∀ p ∈ pinned, c p.1 = p.2) :
    ∃ a ∈ t.leaves, ∀ p ∈ a, c p.1 = p.2 :=
  CubeTree.coversAux_sound h hc hv3 hpinned

end HNCert
