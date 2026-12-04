/-!
# Zero-Import Finite Core Tables for `AK(3)` (`ac-00399`) Three-`R` (`ℤ₃ * ℤ₄`) and Three-`T_3` (`C₂ * C₃`) (`Dec01.AK3FourMulFiniteChecks`)

Self-contained core-Lean (`Init`-only) monomorphic evaluators (`SylZ`, `SylC`), balanced `O(N)`
two-list deque cyclic-reduction combinators, and direct reduced-pair B-tree tables for the `AK(3)`
(`n = 3`) bounded-coat core of the `(Ψ, Φ₂)`-minimal coat-reduction theorems:

1. **`ℤ₃ * ℤ₄` (`n = 3`, `|G₁| ≤ 1, |G₂| ≤ 1, |H₃| ≤ 2`)**: deduplicated reduced pairs
   `P = redZFast 3 (F₁ ++ F₂)` × `72` reduced third-factor conjugates `F₃` (`okFinalZn3`).
2. **`C₂ * C₃` (`n = 3`, `(C₁, C₂)` minimal, `C₃ = []`)**: deduplicated reduced pairs
   `P = redCFast (F₁ ++ F₂)` × `28` reduced third-factor cyclically reduced words `F₃` (`okFinalC2C3_3`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

namespace Dec01.AK3FourMulFiniteChecks

-- ============================================================================
-- Section 1: Generic Binary Search Tree & Cyclic Rotation Combinators
-- ============================================================================

inductive HoldTrue : Bool → Prop
  | mk {b : Bool} : b = true → HoldTrue b

theorem holdTrue_elim {b : Bool} (h : HoldTrue b) : b = true :=
  match h with | .mk heq => heq

theorem and2_true {a b : Bool} (ha : a = true) (hb : b = true) :
    (a && b) = true := by
  rw [ha, hb]; rfl

theorem and3_true {a b c : Bool} (ha : a = true) (hb : b = true) (hc : c = true) :
    (a && b && c) = true := by
  rw [ha, hb, hc]; rfl

def div2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | Nat.succ (Nat.succ k) => Nat.succ (div2 k)

theorem div2_bounds : ∀ n : Nat, div2 n ≤ n - div2 n ∧ n - div2 n ≤ Nat.succ (div2 n)
  | 0 => ⟨Nat.le_refl 0, Nat.zero_le 1⟩
  | 1 => ⟨Nat.zero_le 1, Nat.le_refl 1⟩
  | Nat.succ (Nat.succ k) => by
      have ih := div2_bounds k
      simp only [div2]
      omega

theorem and_left_true {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a <;> cases b <;> first | rfl | cases h

theorem and_right_true {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a <;> cases b <;> first | rfl | cases h

inductive BTree (α : Type)
  | leaf
  | node (val : α) (left right : BTree α)

def andBool : Bool → Bool → Bool
  | false, _ => false
  | true, b => b

theorem andBool_eq_and (a b : Bool) : andBool a b = (a && b) := by
  cases a <;> rfl

def orBool : Bool → Bool → Bool
  | true, _ => true
  | false, b => b

theorem orBool_eq_or (a b : Bool) : orBool a b = (a || b) := by
  cases a <;> rfl

def memBTree {α : Type} (lt eq : α → α → Bool) (x : α) : BTree α → Bool
  | .leaf => false
  | .node v l r =>
      match eq x v with
      | true => true
      | false =>
          match lt x v with
          | true => memBTree lt eq x l
          | false => memBTree lt eq x r

def allBTree {α : Type} (p : α → Bool) : BTree α → Bool
  | .leaf => true
  | .node v l r => andBool (p v) (andBool (allBTree p l) (allBTree p r))

theorem allBTree_node_mk {α : Type} {p : α → Bool} {v : α} {l r : BTree α}
    (hv : p v = true) (hl : allBTree p l = true) (hr : allBTree p r = true) :
    allBTree p (.node v l r) = true := by
  unfold allBTree
  rw [hv, hl, hr]
  rfl

theorem allBTree_node_hold {α : Type} {p : α → Bool} {v : α} {l r : BTree α}
    (hv : HoldTrue (p v)) (hl : HoldTrue (allBTree p l)) (hr : HoldTrue (allBTree p r)) :
    HoldTrue (allBTree p (.node v l r)) :=
  .mk (allBTree_node_mk (holdTrue_elim hv) (holdTrue_elim hl) (holdTrue_elim hr))

theorem allBTree_node_true {α : Type} {p : α → Bool} {v : α} {l r : BTree α}
    (h : allBTree p (.node v l r) = true) :
    p v = true ∧ allBTree p l = true ∧ allBTree p r = true := by
  unfold allBTree at h
  cases hp : p v <;> rw [hp] at h
  · cases h
  · cases hl : allBTree p l <;> rw [hl] at h
    · cases h
    · exact ⟨rfl, rfl, h⟩

theorem memBTree_sound {α : Type} {lt eq : α → α → Bool}
    (heq : ∀ x y, eq x y = true → x = y)
    {p : α → Bool} {t : BTree α} {x : α}
    (hm : memBTree lt eq x t = true) (hall : allBTree p t = true) :
    p x = true := by
  induction t with
  | leaf => cases hm
  | node v l r ihl ihr =>
      have ⟨hpv, hpl, hpr⟩ := allBTree_node_true hall
      simp only [memBTree] at hm
      cases hxv : eq x v with
      | true =>
          have hx : x = v := heq x v hxv
          subst hx
          exact hpv
      | false =>
          rw [hxv] at hm
          dsimp only at hm
          cases hlt : lt x v with
          | true => rw [hlt] at hm; exact ihl hm hpl
          | false => rw [hlt] at hm; exact ihr hm hpr

def allList {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => andBool (p x) (allList p xs)

theorem allList_mem {α : Type} (p : α → Bool) :
    ∀ {L : List α} {x : α}, allList p L = true → x ∈ L → p x = true
  | [], _, _, hx => by cases hx
  | y :: ys, _, hall, hx => by
      unfold allList at hall
      cases hpy : p y <;> rw [hpy] at hall
      · cases hall
      · cases hx with
        | head _ => exact hpy
        | tail _ hmem => exact allList_mem p hall hmem

def memList {α : Type} (eq : α → α → Bool) (x : α) : List α → Bool
  | [] => false
  | y :: ys =>
      match eq x y with
      | true => true
      | false => memList eq x ys

theorem memList_sound {α : Type} {eq : α → α → Bool}
    (heq : ∀ x y, eq x y = true → x = y)
    {p : α → Bool} {L : List α} {x : α}
    (hm : memList eq x L = true) (hall : allList p L = true) :
    p x = true := by
  induction L with
  | nil => cases hm
  | cons y ys ih =>
      unfold allList at hall
      cases hpy : p y <;> rw [hpy] at hall
      · cases hall
      · simp only [memList] at hm
        cases hxy : eq x y with
        | true =>
            have hx : x = y := heq x y hxy
            subst hx
            exact hpy
        | false =>
            rw [hxy] at hm
            dsimp only at hm
            exact ih hm hall

theorem memList_mem {α : Type} {eq : α → α → Bool}
    (heq : ∀ x y, eq x y = true → x = y)
    {L : List α} {x : α} (hm : memList eq x L = true) : x ∈ L := by
  induction L with
  | nil => cases hm
  | cons y ys ih =>
      simp only [memList] at hm
      cases hxy : eq x y with
      | true =>
          have hx : x = y := heq x y hxy
          subst hx
          exact List.Mem.head ys
      | false =>
          rw [hxy] at hm
          dsimp only at hm
          exact List.Mem.tail y (ih hm)

def forceList {α : Type} (L : List α) : List α :=
  L.reverse.reverse

theorem forceList_eq {α : Type} (L : List α) : forceList L = L :=
  List.reverse_reverse L

def rotOne {α : Type} : List α → List α
  | [] => []
  | x :: xs => xs ++ [x]

theorem rotOne_length {α : Type} (w : List α) : (rotOne w).length = w.length := by
  cases w with
  | nil => rfl
  | cons x xs => simp [rotOne]

def iterRot {α : Type} : Nat → List α → List α
  | 0, w => w
  | Nat.succ k, w => iterRot k (rotOne w)

theorem iterRot_length {α : Type} :
    ∀ (k : Nat) (w : List α), (iterRot k w).length = w.length
  | 0, _ => rfl
  | Nat.succ k, w => (iterRot_length k (rotOne w)).trans (rotOne_length w)

theorem iterRot_succ_right {α : Type} :
    ∀ (k : Nat) (w : List α), rotOne (iterRot k w) = iterRot k (rotOne w)
  | 0, _ => rfl
  | Nat.succ k, w => iterRot_succ_right k (rotOne w)

theorem iterRot_nil {α : Type} : ∀ k : Nat, iterRot k ([] : List α) = []
  | 0 => rfl
  | Nat.succ k => iterRot_nil k

theorem iterRot_add {α : Type} :
    ∀ (a b : Nat) (w : List α), iterRot (a + b) w = iterRot a (iterRot b w)
  | _, 0, _ => rfl
  | a, Nat.succ b, w => by
      rw [Nat.add_succ]
      exact iterRot_add a b (rotOne w)

theorem iterRot_prefix_len {α : Type} :
    ∀ (p s : List α), iterRot p.length (p ++ s) = s ++ p
  | [], s => (List.append_nil s).symm
  | x :: xs, s => by
      have hlen : (x :: xs).length = Nat.succ xs.length := rfl
      rw [hlen, List.cons_append]
      change iterRot xs.length ((xs ++ s) ++ [x]) = s ++ (x :: xs)
      rw [List.append_assoc xs s [x], iterRot_prefix_len xs (s ++ [x]), List.append_assoc]
      rfl

theorem iterRot_self_len {α : Type} (w : List α) : iterRot w.length w = w := by
  have h := iterRot_prefix_len w []
  rw [List.append_nil, List.nil_append] at h
  exact h

theorem iterRot_mul_len {α : Type} (w : List α) :
    ∀ q : Nat, iterRot (w.length * q) w = w
  | 0 => rfl
  | Nat.succ q => by
      rw [Nat.mul_succ, Nat.add_comm, iterRot_add, iterRot_mul_len w q, iterRot_self_len]

theorem iterRot_mod_len {α : Type} {w : List α} (_hw : 0 < w.length) (k : Nat) :
    iterRot k w = iterRot (k % w.length) w := by
  have h1 : iterRot (k % w.length + w.length * (k / w.length)) w = iterRot (k % w.length) w := by
    rw [iterRot_add, iterRot_mul_len]
  rwa [Nat.mod_add_div] at h1

theorem iterRot_transfer {α : Type} {w : List α} {s : Nat} (hs : s ≤ w.length) (r : Nat) :
    ∃ t, t ≤ (iterRot s w).length ∧ iterRot r w = iterRot t (iterRot s w) := by
  have hlen : (iterRot s w).length = w.length := iterRot_length s w
  rcases hw0 : w.length with _ | m
  · have hnil : w = [] := List.eq_nil_of_length_eq_zero hw0
    subst hnil
    exact ⟨0, Nat.zero_le _, by simp [iterRot_nil]⟩
  · have hpos : 0 < (iterRot s w).length := by rw [hlen, hw0]; exact Nat.zero_lt_succ m
    let d := w.length - s
    have hd : d + s = w.length := by omega
    have hback : iterRot d (iterRot s w) = w := by
      rw [← iterRot_add, hd, iterRot_self_len]
    refine ⟨(r + d) % (iterRot s w).length, Nat.le_of_lt (Nat.mod_lt _ hpos), ?_⟩
    have hstep : iterRot r (iterRot d (iterRot s w)) =
        iterRot ((r + d) % (iterRot s w).length) (iterRot s w) := by
      rw [← iterRot_add, iterRot_mod_len hpos]
    rwa [hback] at hstep

def lastElem {α : Type} : α → List α → α
  | x, [] => x
  | _, y :: ys => lastElem y ys

def initList {α : Type} : α → List α → List α
  | _, [] => []
  | x, y :: ys => x :: initList y ys

theorem initList_append_lastElem {α : Type} (x : α) (xs : List α) :
    initList x xs ++ [lastElem x xs] = x :: xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => exact congrArg (x :: ·) (ih y)

theorem initList_length {α : Type} : ∀ (x : α) (xs : List α), (initList x xs).length = xs.length
  | _, [] => rfl
  | _, y :: ys => congrArg Nat.succ (initList_length y ys)

theorem cons_snoc_init_last {α : Type} (b : α) :
    ∀ (rest : List α), ∃ y tl, rest ++ [b] = y :: tl ∧ initList y tl = rest ∧ lastElem y tl = b
  | [] => ⟨b, [], rfl, rfl, rfl⟩
  | y :: rs => by
      obtain ⟨y', tl', h1, h2, h3⟩ := cons_snoc_init_last b rs
      refine ⟨y, y' :: tl', congrArg (y :: ·) h1, ?_, ?_⟩
      · simp only [initList]; exact congrArg (y :: ·) h2
      · simp only [lastElem]; exact h3

def bEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

theorem bEq_eq_true (a b : Bool) : bEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem bEq_eq_false (a b : Bool) : bEq a b = false ↔ a ≠ b := by
  cases a <;> cases b <;> decide

-- ============================================================================
-- Section 2: Monomorphic `SylZ` Evaluator for `ℤ₃ * ℤ₄` and `ℤ₄ * ℤ₅`
-- ============================================================================

inductive ZX | x1 | x2 | x3
inductive ZY | y1 | y2 | y3 | y4
inductive SylZ | x (v : ZX) | y (v : ZY)

def sylZCode : SylZ → Nat
  | .x .x1 => 0 | .x .x2 => 1 | .x .x3 => 2
  | .y .y1 => 3 | .y .y2 => 4 | .y .y3 => 5 | .y .y4 => 6

def isYSylZ : SylZ → Bool
  | .x _ => false
  | .y _ => true

def eqSylZ (a b : SylZ) : Bool :=
  Nat.beq (sylZCode a) (sylZCode b)

theorem eqSylZ_sound (a b : SylZ) (h : eqSylZ a b = true) : a = b := by
  cases a with
  | x va =>
      cases b with
      | x vb => cases va <;> cases vb <;> first | rfl | cases h
      | y vb => cases va <;> cases vb <;> cases h
  | y va =>
      cases b with
      | x vb => cases va <;> cases vb <;> cases h
      | y vb => cases va <;> cases vb <;> first | rfl | cases h

def eqWordZ : List SylZ → List SylZ → Bool
  | [], [] => true
  | x :: xs, y :: ys => andBool (eqSylZ x y) (eqWordZ xs ys)
  | _, _ => false

theorem eqWordZ_sound : ∀ (u v : List SylZ), eqWordZ u v = true → u = v
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
      simp only [eqWordZ, andBool_eq_and, Bool.and_eq_true] at h
      rw [eqSylZ_sound x y h.1, eqWordZ_sound xs ys h.2]

def lenZ : List SylZ → Nat
  | [] => 0
  | _ :: xs => Nat.succ (lenZ xs)

theorem lenZ_eq : ∀ L : List SylZ, lenZ L = L.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (lenZ_eq xs)

def ltLexZ : List SylZ → List SylZ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      match eqSylZ x y with
      | true => ltLexZ xs ys
      | false => Nat.blt (sylZCode x) (sylZCode y)

def ltWordZ (u v : List SylZ) : Bool :=
  match Nat.beq (lenZ u) (lenZ v) with
  | true => ltLexZ u v
  | false => Nat.blt (lenZ u) (lenZ v)

inductive FuseZ | diff | zero | merged (s : SylZ)

def fuseX3 : ZX → ZX → FuseZ
  | .x1, .x1 => .merged (.x .x2) | .x1, .x2 => .zero            | .x1, .x3 => .zero
  | .x2, .x1 => .zero            | .x2, .x2 => .merged (.x .x1) | .x2, .x3 => .zero
  | .x3, .x1 => .zero            | .x3, .x2 => .zero            | .x3, .x3 => .zero

def fuseY3 : ZY → ZY → FuseZ
  | .y1, .y1 => .merged (.y .y2) | .y1, .y2 => .merged (.y .y3) | .y1, .y3 => .zero            | .y1, .y4 => .zero
  | .y2, .y1 => .merged (.y .y3) | .y2, .y2 => .zero            | .y2, .y3 => .merged (.y .y1) | .y2, .y4 => .zero
  | .y3, .y1 => .zero            | .y3, .y2 => .merged (.y .y1) | .y3, .y3 => .merged (.y .y2) | .y3, .y4 => .zero
  | .y4, .y1 => .zero            | .y4, .y2 => .zero            | .y4, .y3 => .zero            | .y4, .y4 => .zero

def fuseX4 : ZX → ZX → FuseZ
  | .x1, .x1 => .merged (.x .x2) | .x1, .x2 => .merged (.x .x3) | .x1, .x3 => .zero
  | .x2, .x1 => .merged (.x .x3) | .x2, .x2 => .zero            | .x2, .x3 => .merged (.x .x1)
  | .x3, .x1 => .zero            | .x3, .x2 => .merged (.x .x1) | .x3, .x3 => .merged (.x .x2)

def fuseY4 : ZY → ZY → FuseZ
  | .y1, .y1 => .merged (.y .y2) | .y1, .y2 => .merged (.y .y3) | .y1, .y3 => .merged (.y .y4) | .y1, .y4 => .zero
  | .y2, .y1 => .merged (.y .y3) | .y2, .y2 => .merged (.y .y4) | .y2, .y3 => .zero            | .y2, .y4 => .merged (.y .y1)
  | .y3, .y1 => .merged (.y .y4) | .y3, .y2 => .zero            | .y3, .y3 => .merged (.y .y1) | .y3, .y4 => .merged (.y .y2)
  | .y4, .y1 => .zero            | .y4, .y2 => .merged (.y .y1) | .y4, .y3 => .merged (.y .y2) | .y4, .y4 => .merged (.y .y3)

def fuseZ3 : SylZ → SylZ → FuseZ
  | .x a, .x b => fuseX3 a b
  | .y a, .y b => fuseY3 a b
  | .x _, .y _ => .diff
  | .y _, .x _ => .diff

def fuseZ4 : SylZ → SylZ → FuseZ
  | .x a, .x b => fuseX4 a b
  | .y a, .y b => fuseY4 a b
  | .x _, .y _ => .diff
  | .y _, .x _ => .diff

def fuseZn (n : Nat) : SylZ → SylZ → FuseZ :=
  match n with | 3 => fuseZ3 | _ => fuseZ4

def invSylZ3 : SylZ → SylZ
  | .x .x1 => .x .x2 | .x .x2 => .x .x1 | .x .x3 => .x .x3
  | .y .y1 => .y .y3 | .y .y2 => .y .y2 | .y .y3 => .y .y1 | .y .y4 => .y .y4

def invSylZ4 : SylZ → SylZ
  | .x .x1 => .x .x3 | .x .x2 => .x .x2 | .x .x3 => .x .x1
  | .y .y1 => .y .y4 | .y .y2 => .y .y3 | .y .y3 => .y .y2 | .y .y4 => .y .y1

def revInvZ (n : Nat) (L : List SylZ) : List SylZ :=
  (L.map (match n with | 3 => invSylZ3 | _ => invSylZ4)).reverse

def actSylZ (n : Nat) (s : SylZ) : List SylZ → List SylZ
  | [] => [s]
  | h :: t =>
      match fuseZn n s h with
      | .diff => s :: h :: t
      | .zero => t
      | .merged m => m :: t

def redZFast (n : Nat) : List SylZ → List SylZ
  | [] => []
  | s :: tl => actSylZ n s (redZFast n tl)

def pushRevZ (n : Nat) : List SylZ → List SylZ → List SylZ
  | [], acc => acc
  | s :: ks, acc => pushRevZ n ks (actSylZ n s acc)

theorem pushRevZ_append (n : Nat) :
    ∀ (A B : List SylZ) (acc : List SylZ),
      pushRevZ n (A ++ B) acc = pushRevZ n B (pushRevZ n A acc)
  | [], _, _ => rfl
  | s :: as, B, acc => pushRevZ_append n as B (actSylZ n s acc)

theorem redZFast_append (n : Nat) :
    ∀ (K M : List SylZ), redZFast n (K ++ M) = pushRevZ n K.reverse (redZFast n M)
  | [], _ => rfl
  | s :: ks, M => by
      simp only [List.cons_append, redZFast, List.reverse_cons, pushRevZ_append, pushRevZ,
        redZFast_append n ks M]

theorem actSylZ_len_le (n : Nat) (s : SylZ) (L : List SylZ) :
    (actSylZ n s L).length ≤ Nat.succ L.length := by
  rcases L with _ | ⟨h, t⟩
  · exact Nat.le_refl 1
  · simp only [actSylZ]
    cases fuseZn n s h <;> simp only [List.length_cons] <;> omega

theorem pushRevZ_len_le (n : Nat) :
    ∀ (ks acc : List SylZ), (pushRevZ n ks acc).length ≤ ks.length + acc.length
  | [], acc => by simp [pushRevZ]
  | s :: ks, acc => by
      have ih := pushRevZ_len_le n ks (actSylZ n s acc)
      have ha := actSylZ_len_le n s acc
      simp only [pushRevZ, List.length_cons]
      omega

def cycStepZ (n : Nat) : List SylZ → Option (List SylZ)
  | [] => none
  | [_] => none
  | s₁ :: s₂ :: tl =>
      match fuseZn n (lastElem s₂ tl) s₁ with
      | .diff => none
      | .zero => some (initList s₂ tl)
      | .merged m => some (m :: initList s₂ tl)

theorem cycStepZ_lt (n : Nat) {L L' : List SylZ} (h : cycStepZ n L = some L') :
    L'.length < L.length := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · cases h
  · cases h
  · simp only [cycStepZ] at h
    cases hf : fuseZn n (lastElem s₂ tl) s₁ <;> rw [hf] at h
    · cases h
    · injection h with h'; subst h'
      simp only [List.length_cons, initList_length]; omega
    · injection h with h'; subst h'
      simp only [List.length_cons, initList_length]; omega

def cycRedZAux (n : Nat) : Nat → List SylZ → List SylZ
  | 0, L => L
  | Nat.succ fuel, L =>
      match cycStepZ n L with
      | none => L
      | some Lnext => cycRedZAux n fuel Lnext

def cycRedZFast (n : Nat) (L : List SylZ) : List SylZ :=
  cycRedZAux n L.length L

theorem cycRedZAux_eq_cycRedZFast (n : Nat) :
    ∀ (fuel : Nat) (L : List SylZ), L.length ≤ fuel → cycRedZAux n fuel L = cycRedZFast n L
  | 0, L, hle => by
      have h0 : L.length = 0 := by omega
      unfold cycRedZFast; rw [h0]
  | Nat.succ fuel, L, hle => by
      unfold cycRedZFast
      rcases hlen : L.length with _ | m
      · rcases L with _ | _
        · rfl
        · cases hlen
      · simp only [cycRedZAux]
        cases hst : cycStepZ n L with
        | none => rfl
        | some Lnext =>
            have hlt := cycStepZ_lt n hst
            rw [hlen] at hlt
            exact (cycRedZAux_eq_cycRedZFast n fuel Lnext (by omega)).trans
              (cycRedZAux_eq_cycRedZFast n m Lnext (by omega)).symm

def badSylZ3 : SylZ → Bool
  | .x .x1 => false | .x .x2 => true | .x .x3 => true
  | .y .y1 => true  | .y .y2 => false | .y .y3 => false | .y .y4 => true

def badSylZ4 : SylZ → Bool
  | .x .x1 => false | .x .x2 => true | .x .x3 => true
  | .y .y1 => true  | .y .y2 => true | .y .y3 => false | .y .y4 => false

def countSylZ (target : SylZ) : List SylZ → Nat
  | [] => 0
  | x :: xs =>
      match eqSylZ x target with
      | true => Nat.succ (countSylZ target xs)
      | false => countSylZ target xs

def okFinalZn3 : List SylZ → Bool
  | [] => false
  | [s] =>
      match s with
      | .y .y3 => true
      | _ => badSylZ3 s
  | s₁ :: s₂ :: rest =>
      (s₁ :: s₂ :: rest).any badSylZ3 ||
      (Nat.beq (s₁ :: s₂ :: rest).length 8 &&
       Nat.beq (countSylZ (.x .x1) (s₁ :: s₂ :: rest)) 4 &&
       Nat.beq (countSylZ (.y .y2) (s₁ :: s₂ :: rest)) 1 &&
       Nat.beq (countSylZ (.y .y3) (s₁ :: s₂ :: rest)) 3)

def okFinalZn4 : List SylZ → Bool
  | [] => false
  | s :: rest => (s :: rest).any badSylZ4

def hasBadZ3Fast : List SylZ → Bool
  | [] => false
  | .x .x1 :: xs => hasBadZ3Fast xs
  | .x .x2 :: _ => true
  | .x .x3 :: _ => true
  | .y .y1 :: _ => true
  | .y .y2 :: xs => hasBadZ3Fast xs
  | .y .y3 :: xs => hasBadZ3Fast xs
  | .y .y4 :: _ => true

theorem hasBadZ3Fast_eq : ∀ L : List SylZ, hasBadZ3Fast L = L.any badSylZ3
  | [] => rfl
  | .x v :: xs => by cases v <;> simp [hasBadZ3Fast, badSylZ3, hasBadZ3Fast_eq xs]
  | .y v :: xs => by cases v <;> simp [hasBadZ3Fast, badSylZ3, hasBadZ3Fast_eq xs]

def hasBadZ4Fast : List SylZ → Bool
  | [] => false
  | .x .x1 :: xs => hasBadZ4Fast xs
  | .x .x2 :: _ => true
  | .x .x3 :: _ => true
  | .y .y1 :: _ => true
  | .y .y2 :: _ => true
  | .y .y3 :: xs => hasBadZ4Fast xs
  | .y .y4 :: xs => hasBadZ4Fast xs

theorem hasBadZ4Fast_eq : ∀ L : List SylZ, hasBadZ4Fast L = L.any badSylZ4
  | [] => rfl
  | .x v :: xs => by cases v <;> simp [hasBadZ4Fast, badSylZ4, hasBadZ4Fast_eq xs]
  | .y v :: xs => by cases v <;> simp [hasBadZ4Fast, badSylZ4, hasBadZ4Fast_eq xs]

def okFinalZn3Tail (L : List SylZ) : Bool :=
  match Nat.beq (lenZ L) 8 with
  | false => false
  | true =>
      andBool (Nat.beq (countSylZ (.x .x1) L) 4)
        (andBool (Nat.beq (countSylZ (.y .y2) L) 1)
          (Nat.beq (countSylZ (.y .y3) L) 3))

def okFinalZn3Fast : List SylZ → Bool
  | [] => false
  | [s] =>
      match s with
      | .y .y3 => true
      | _ => badSylZ3 s
  | s₁ :: s₂ :: rest =>
      match hasBadZ3Fast (s₁ :: s₂ :: rest) with
      | true => true
      | false => okFinalZn3Tail (s₁ :: s₂ :: rest)

theorem okFinalZn3Fast_eq (L : List SylZ) : okFinalZn3Fast L = okFinalZn3 L := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, rest⟩⟩
  · rfl
  · rfl
  · simp only [okFinalZn3Fast, okFinalZn3, hasBadZ3Fast_eq]
    cases (s₁ :: s₂ :: rest).any badSylZ3
    · simp only [Bool.false_or, okFinalZn3Tail, lenZ_eq, andBool_eq_and]
      cases Nat.beq (s₁ :: s₂ :: rest).length 8 <;> simp [Bool.and_assoc]
    · rfl

def okFinalZn4Fast : List SylZ → Bool
  | [] => false
  | s :: rest => hasBadZ4Fast (s :: rest)

theorem okFinalZn4Fast_eq (L : List SylZ) : okFinalZn4Fast L = okFinalZn4 L := by
  rcases L with _ | ⟨s, rest⟩
  · rfl
  · exact hasBadZ4Fast_eq (s :: rest)

def rotRZ3 : Nat → List SylZ
  | 0  => [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
  | 1  => [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
  | 2  => [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
  | 3  => [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
  | 4  => [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
  | 5  => [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
  | 6  => [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
  | 7  => [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
  | 8  => [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
  | 9  => [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
  | 10 => [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
  | 11 => [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
  | _  => []

def rotRZ4 : Nat → List SylZ
  | 0  => [.y .y4,.x .x3,.y .y4,.x .x1,.y .y1,.x .x1]
  | 1  => [.x .x3,.y .y4,.x .x1,.y .y1,.x .x1,.y .y4]
  | 2  => [.y .y4,.x .x1,.y .y1,.x .x1,.y .y4,.x .x3]
  | 3  => [.x .x1,.y .y1,.x .x1,.y .y4,.x .x3,.y .y4]
  | 4  => [.y .y1,.x .x1,.y .y4,.x .x3,.y .y4,.x .x1]
  | 5  => [.x .x1,.y .y4,.x .x3,.y .y4,.x .x1,.y .y1]
  | 6  => [.x .x3,.y .y4,.x .x3,.y .y1,.x .x1,.y .y1]
  | 7  => [.y .y4,.x .x3,.y .y1,.x .x1,.y .y1,.x .x3]
  | 8  => [.x .x3,.y .y1,.x .x1,.y .y1,.x .x3,.y .y4]
  | 9  => [.y .y1,.x .x1,.y .y1,.x .x3,.y .y4,.x .x3]
  | 10 => [.x .x1,.y .y1,.x .x3,.y .y4,.x .x3,.y .y1]
  | 11 => [.y .y1,.x .x3,.y .y4,.x .x3,.y .y1,.x .x1]
  | _  => []

def rotRZFast (n : Nat) : Nat → List SylZ :=
  match n with | 3 => rotRZ3 | _ => rotRZ4

def all12 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 &&
  f 6 && f 7 && f 8 && f 9 && f 10 && f 11

theorem all12_true_imp {f : Nat → Bool} (h : all12 f = true) {i : Nat} (hi : i < 12) :
    f i = true := by
  unfold all12 at h
  simp only [Bool.and_eq_true] at h
  match i with
  | 0 => exact h.1.1.1.1.1.1.1.1.1.1.1
  | 1 => exact h.1.1.1.1.1.1.1.1.1.1.2
  | 2 => exact h.1.1.1.1.1.1.1.1.1.2
  | 3 => exact h.1.1.1.1.1.1.1.1.2
  | 4 => exact h.1.1.1.1.1.1.1.2
  | 5 => exact h.1.1.1.1.1.1.2
  | 6 => exact h.1.1.1.1.1.2
  | 7 => exact h.1.1.1.1.2
  | 8 => exact h.1.1.1.2
  | 9 => exact h.1.1.2
  | 10 => exact h.1.2
  | 11 => exact h.2
  | _ + 12 => omega

def validSylsZFast : Nat → List SylZ
  | 3 => [.x .x1, .x .x2, .y .y1, .y .y2, .y .y3]
  | _ => [.x .x1, .x .x2, .x .x3, .y .y1, .y .y2, .y .y3, .y .y4]

def extendCoatsZFast (n : Nat) (prev : List (List SylZ)) : List (List SylZ) :=
  (validSylsZFast n).foldr (fun s acc =>
    ((prev.filter (fun w => match w with | [] => true | h :: _ => !(bEq (isYSylZ s) (isYSylZ h)))).map (fun w => s :: w)) ++ acc) []

def coatsExactZFast (n : Nat) : Nat → List (List SylZ)
  | 0 => [[]]
  | Nat.succ k => extendCoatsZFast n (coatsExactZFast n k)

def coatsUpToZFast (n : Nat) : Nat → List (List SylZ)
  | 0 => [[]]
  | Nat.succ k => coatsExactZFast n (Nat.succ k) ++ coatsUpToZFast n k

-- Strict literal-list CPS combinators for `SylZ` (eliminates call-by-name thunk duplication):
def strictRevZ : List SylZ → List SylZ → (List SylZ → Bool) → Bool
  | [], acc, k => k acc
  | (.x .x1) :: xs, acc, k => strictRevZ xs ((.x .x1) :: acc) k
  | (.x .x2) :: xs, acc, k => strictRevZ xs ((.x .x2) :: acc) k
  | (.x .x3) :: xs, acc, k => strictRevZ xs ((.x .x3) :: acc) k
  | (.y .y1) :: xs, acc, k => strictRevZ xs ((.y .y1) :: acc) k
  | (.y .y2) :: xs, acc, k => strictRevZ xs ((.y .y2) :: acc) k
  | (.y .y3) :: xs, acc, k => strictRevZ xs ((.y .y3) :: acc) k
  | (.y .y4) :: xs, acc, k => strictRevZ xs ((.y .y4) :: acc) k

theorem strictRevZ_eq (k : List SylZ → Bool) :
    ∀ (L acc : List SylZ), strictRevZ L acc k = k (L.reverse ++ acc)
  | [], acc => rfl
  | s :: xs, acc => by
      cases s with
      | x v => cases v <;> simpa [strictRevZ, List.reverse_cons, List.append_assoc] using strictRevZ_eq k xs _
      | y v => cases v <;> simpa [strictRevZ, List.reverse_cons, List.append_assoc] using strictRevZ_eq k xs _

def withStrictZ (L : List SylZ) (k : List SylZ → Bool) : Bool :=
  strictRevZ L [] (fun rev => strictRevZ rev [] k)

theorem withStrictZ_eq (L : List SylZ) (k : List SylZ → Bool) :
    withStrictZ L k = k L := by
  unfold withStrictZ
  rw [strictRevZ_eq, List.append_nil, strictRevZ_eq, List.append_nil, List.reverse_reverse]

def rotOneZK : List SylZ → (List SylZ → Bool) → Bool
  | [], k => k []
  | (.x .x1) :: xs, k => strictRevZ xs [] (fun rev => strictRevZ rev [.x .x1] k)
  | (.x .x2) :: xs, k => strictRevZ xs [] (fun rev => strictRevZ rev [.x .x2] k)
  | (.x .x3) :: xs, k => strictRevZ xs [] (fun rev => strictRevZ rev [.x .x3] k)
  | (.y .y1) :: xs, k => strictRevZ xs [] (fun rev => strictRevZ rev [.y .y1] k)
  | (.y .y2) :: xs, k => strictRevZ xs [] (fun rev => strictRevZ rev [.y .y2] k)
  | (.y .y3) :: xs, k => strictRevZ xs [] (fun rev => strictRevZ rev [.y .y3] k)
  | (.y .y4) :: xs, k => strictRevZ xs [] (fun rev => strictRevZ rev [.y .y4] k)

theorem rotOneZK_eq (L : List SylZ) (k : List SylZ → Bool) :
    rotOneZK L k = k (rotOne L) := by
  rcases L with _ | ⟨s, xs⟩
  · rfl
  · cases s with
    | x v =>
        cases v <;>
          (simp only [rotOneZK, rotOne];
           rw [strictRevZ_eq, List.append_nil, strictRevZ_eq, List.reverse_reverse])
    | y v =>
        cases v <;>
          (simp only [rotOneZK, rotOne];
           rw [strictRevZ_eq, List.append_nil, strictRevZ_eq, List.reverse_reverse])

def checkAllRotsAuxZ (p : List SylZ → Bool) : Nat → List SylZ → Bool
  | 0, _ => true
  | Nat.succ k, cur =>
      match p cur with
      | false => false
      | true => rotOneZK cur (fun nxt => checkAllRotsAuxZ p k nxt)

def checkAllRotsZ (p : List SylZ → Bool) (w : List SylZ) : Bool :=
  checkAllRotsAuxZ p (Nat.succ (lenZ w)) w

theorem checkAllRotsAuxZ_spec (p : List SylZ → Bool) :
    ∀ (k r : Nat) (cur : List SylZ),
      checkAllRotsAuxZ p (Nat.succ k) cur = true → r ≤ k → p (iterRot r cur) = true
  | _, 0, cur, h, _ => by
      unfold checkAllRotsAuxZ at h
      cases hp : p cur <;> rw [hp] at h
      · cases h
      · exact hp
  | 0, Nat.succ _, _, _, hr => by
      cases hr
  | Nat.succ k, Nat.succ r, cur, h, hr => by
      unfold checkAllRotsAuxZ at h
      cases hp : p cur <;> rw [hp] at h
      · cases h
      · dsimp only at h
        rw [rotOneZK_eq] at h
        exact checkAllRotsAuxZ_spec p k r (rotOne cur) h (Nat.le_of_succ_le_succ hr)

theorem checkAllRotsZ_spec {p : List SylZ → Bool} {w : List SylZ}
    (h : checkAllRotsZ p w = true) {r : Nat} (hr : r ≤ w.length) :
    p (iterRot r w) = true := by
  unfold checkAllRotsZ at h
  rw [lenZ_eq] at h
  exact checkAllRotsAuxZ_spec p w.length r w h hr

def anyRotAuxZ (p : List SylZ → Bool) : Nat → List SylZ → Bool
  | 0, _ => false
  | Nat.succ k, cur =>
      match p cur with
      | true => true
      | false => rotOneZK cur (fun nxt => anyRotAuxZ p k nxt)

def anyRotZ (p : List SylZ → Bool) (w : List SylZ) : Bool :=
  anyRotAuxZ p (Nat.succ (lenZ w)) w

theorem anyRotAuxZ_spec (p : List SylZ → Bool) :
    ∀ (k : Nat) (cur : List SylZ),
      anyRotAuxZ p (Nat.succ k) cur = true → ∃ s, s ≤ k ∧ p (iterRot s cur) = true
  | 0, cur, h => by
      unfold anyRotAuxZ at h
      cases hp : p cur <;> rw [hp] at h <;> dsimp only at h
      · rw [rotOneZK_eq] at h
        cases h
      · exact ⟨0, Nat.le_refl 0, hp⟩
  | Nat.succ k, cur, h => by
      unfold anyRotAuxZ at h
      cases hp : p cur <;> rw [hp] at h <;> dsimp only at h
      · rw [rotOneZK_eq] at h
        obtain ⟨s, hs, hps⟩ := anyRotAuxZ_spec p k (rotOne cur) h
        exact ⟨Nat.succ s, Nat.succ_le_succ hs, hps⟩
      · exact ⟨0, Nat.zero_le _, hp⟩

theorem anyRotZ_spec {p : List SylZ → Bool} {w : List SylZ}
    (h : anyRotZ p w = true) :
    ∃ s, s ≤ w.length ∧ p (iterRot s w) = true := by
  unfold anyRotZ at h
  rw [lenZ_eq] at h
  exact anyRotAuxZ_spec p w.length w h

def strictInitZ : SylZ → List SylZ → List SylZ → (List SylZ → Bool) → Bool
  | _, [], revAcc, k => strictRevZ revAcc [] k
  | (.x .x1), y :: ys, revAcc, k => strictInitZ y ys ((.x .x1) :: revAcc) k
  | (.x .x2), y :: ys, revAcc, k => strictInitZ y ys ((.x .x2) :: revAcc) k
  | (.x .x3), y :: ys, revAcc, k => strictInitZ y ys ((.x .x3) :: revAcc) k
  | (.y .y1), y :: ys, revAcc, k => strictInitZ y ys ((.y .y1) :: revAcc) k
  | (.y .y2), y :: ys, revAcc, k => strictInitZ y ys ((.y .y2) :: revAcc) k
  | (.y .y3), y :: ys, revAcc, k => strictInitZ y ys ((.y .y3) :: revAcc) k
  | (.y .y4), y :: ys, revAcc, k => strictInitZ y ys ((.y .y4) :: revAcc) k

theorem strictInitZ_eq (k : List SylZ → Bool) :
    ∀ (x : SylZ) (xs revAcc : List SylZ),
      strictInitZ x xs revAcc k = k (revAcc.reverse ++ initList x xs)
  | _, [], revAcc => by
      simp only [strictInitZ, initList, strictRevZ_eq, List.append_nil]
  | s, y :: ys, revAcc => by
      cases s with
      | x v => cases v <;> (simp only [strictInitZ, initList]; rw [strictInitZ_eq]; simp [List.append_assoc])
      | y v => cases v <;> (simp only [strictInitZ, initList]; rw [strictInitZ_eq]; simp [List.append_assoc])

def cycRedZAuxK (n : Nat) : Nat → List SylZ → (List SylZ → Bool) → Bool
  | 0, L, k => k L
  | _, [], k => k []
  | _, [s], k => k [s]
  | Nat.succ fuel, s₁ :: s₂ :: tl, k =>
      match fuseZn n (lastElem s₂ tl) s₁ with
      | .diff => k (s₁ :: s₂ :: tl)
      | .zero => strictInitZ s₂ tl [] (fun mid => cycRedZAuxK n fuel mid k)
      | .merged m => strictInitZ s₂ tl [m] (fun mid => cycRedZAuxK n fuel mid k)

theorem cycRedZAuxK_eq (n : Nat) (k : List SylZ → Bool) :
    ∀ (fuel : Nat) (L : List SylZ), cycRedZAuxK n fuel L k = k (cycRedZAux n fuel L)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ _, [_] => rfl
  | Nat.succ fuel, s₁ :: s₂ :: tl => by
      simp only [cycRedZAuxK, cycRedZAux, cycStepZ]
      cases fuseZn n (lastElem s₂ tl) s₁ with
      | diff => rfl
      | zero =>
          dsimp only
          rw [strictInitZ_eq]
          exact cycRedZAuxK_eq n k fuel (initList s₂ tl)
      | merged m =>
          dsimp only
          rw [strictInitZ_eq]
          exact cycRedZAuxK_eq n k fuel (m :: initList s₂ tl)

def pushRevZ3K : List SylZ → List SylZ → (List SylZ → Bool) → Bool
  | [], acc, k => k acc
  | s :: ks, [], k => pushRevZ3K ks [s] k
  | .x a :: ks, .y b :: t, k => pushRevZ3K ks (.x a :: .y b :: t) k
  | .y a :: ks, .x b :: t, k => pushRevZ3K ks (.y a :: .x b :: t) k
  | .x .x1 :: ks, .x .x1 :: t, k => pushRevZ3K ks (.x .x2 :: t) k
  | .x .x1 :: ks, .x .x2 :: t, k => pushRevZ3K ks t k
  | .x .x1 :: ks, .x .x3 :: t, k => pushRevZ3K ks t k
  | .x .x2 :: ks, .x .x1 :: t, k => pushRevZ3K ks t k
  | .x .x2 :: ks, .x .x2 :: t, k => pushRevZ3K ks (.x .x1 :: t) k
  | .x .x2 :: ks, .x .x3 :: t, k => pushRevZ3K ks t k
  | .x .x3 :: ks, .x .x1 :: t, k => pushRevZ3K ks t k
  | .x .x3 :: ks, .x .x2 :: t, k => pushRevZ3K ks t k
  | .x .x3 :: ks, .x .x3 :: t, k => pushRevZ3K ks t k
  | .y .y1 :: ks, .y .y1 :: t, k => pushRevZ3K ks (.y .y2 :: t) k
  | .y .y1 :: ks, .y .y2 :: t, k => pushRevZ3K ks (.y .y3 :: t) k
  | .y .y1 :: ks, .y .y3 :: t, k => pushRevZ3K ks t k
  | .y .y1 :: ks, .y .y4 :: t, k => pushRevZ3K ks t k
  | .y .y2 :: ks, .y .y1 :: t, k => pushRevZ3K ks (.y .y3 :: t) k
  | .y .y2 :: ks, .y .y2 :: t, k => pushRevZ3K ks t k
  | .y .y2 :: ks, .y .y3 :: t, k => pushRevZ3K ks (.y .y1 :: t) k
  | .y .y2 :: ks, .y .y4 :: t, k => pushRevZ3K ks t k
  | .y .y3 :: ks, .y .y1 :: t, k => pushRevZ3K ks t k
  | .y .y3 :: ks, .y .y2 :: t, k => pushRevZ3K ks (.y .y1 :: t) k
  | .y .y3 :: ks, .y .y3 :: t, k => pushRevZ3K ks (.y .y2 :: t) k
  | .y .y3 :: ks, .y .y4 :: t, k => pushRevZ3K ks t k
  | .y .y4 :: ks, .y .y1 :: t, k => pushRevZ3K ks t k
  | .y .y4 :: ks, .y .y2 :: t, k => pushRevZ3K ks t k
  | .y .y4 :: ks, .y .y3 :: t, k => pushRevZ3K ks t k
  | .y .y4 :: ks, .y .y4 :: t, k => pushRevZ3K ks t k

theorem pushRevZ3K_eq (k : List SylZ → Bool) :
    ∀ (ks acc : List SylZ), pushRevZ3K ks acc k = k (pushRevZ 3 ks acc)
  | [], _ => rfl
  | s :: ks, [] => pushRevZ3K_eq k ks [s]
  | .x a :: ks, .y b :: t => pushRevZ3K_eq k ks (.x a :: .y b :: t)
  | .y a :: ks, .x b :: t => pushRevZ3K_eq k ks (.y a :: .x b :: t)
  | .x a :: ks, .x b :: t => by cases a <;> cases b <;> exact pushRevZ3K_eq k ks _
  | .y a :: ks, .y b :: t => by cases a <;> cases b <;> exact pushRevZ3K_eq k ks _

def stepCycZ3 (s₁ s₂ : SylZ) (tl : List SylZ) (k : List SylZ → Bool)
    (recFuel : List SylZ → (List SylZ → Bool) → Bool) : SylZ → SylZ → Bool
  | .x _, .y _ => k (s₁ :: s₂ :: tl)
  | .y _, .x _ => k (s₁ :: s₂ :: tl)
  | .x .x1, .x .x1 => strictInitZ s₂ tl [.x .x2] (fun mid => recFuel mid k)
  | .x .x1, .x .x2 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x1, .x .x3 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x2, .x .x1 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x2, .x .x2 => strictInitZ s₂ tl [.x .x1] (fun mid => recFuel mid k)
  | .x .x2, .x .x3 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x3, .x .x1 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x3, .x .x2 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .x .x3, .x .x3 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y1, .y .y1 => strictInitZ s₂ tl [.y .y2] (fun mid => recFuel mid k)
  | .y .y1, .y .y2 => strictInitZ s₂ tl [.y .y3] (fun mid => recFuel mid k)
  | .y .y1, .y .y3 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y1, .y .y4 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y2, .y .y1 => strictInitZ s₂ tl [.y .y3] (fun mid => recFuel mid k)
  | .y .y2, .y .y2 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y2, .y .y3 => strictInitZ s₂ tl [.y .y1] (fun mid => recFuel mid k)
  | .y .y2, .y .y4 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y3, .y .y1 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y3, .y .y2 => strictInitZ s₂ tl [.y .y1] (fun mid => recFuel mid k)
  | .y .y3, .y .y3 => strictInitZ s₂ tl [.y .y2] (fun mid => recFuel mid k)
  | .y .y3, .y .y4 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y4, .y .y1 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y4, .y .y2 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y4, .y .y3 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)
  | .y .y4, .y .y4 => strictInitZ s₂ tl [] (fun mid => recFuel mid k)

def cycRedZ3AuxK : Nat → List SylZ → (List SylZ → Bool) → Bool
  | 0, L, k => k L
  | Nat.succ _, [], k => k []
  | Nat.succ _, [s], k => k [s]
  | Nat.succ fuel, s₁ :: s₂ :: tl, k =>
      stepCycZ3 s₁ s₂ tl k (cycRedZ3AuxK fuel) (lastElem s₂ tl) s₁

theorem cycRedZ3AuxK_eq (k : List SylZ → Bool) :
    ∀ (fuel : Nat) (L : List SylZ), cycRedZ3AuxK fuel L k = k (cycRedZAux 3 fuel L)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ _, [_] => rfl
  | Nat.succ fuel, s₁ :: s₂ :: tl => by
      unfold cycRedZ3AuxK
      simp only [cycRedZAux, cycStepZ]
      cases lastElem s₂ tl with
      | x va =>
          cases s₁ with
          | y _ => rfl
          | x vb =>
              cases va <;> cases vb <;> dsimp only [stepCycZ3, fuseZn, fuseZ3, fuseX3] <;>
                (rw [strictInitZ_eq]; exact cycRedZ3AuxK_eq k fuel _)
      | y va =>
          cases s₁ with
          | x _ => rfl
          | y vb =>
              cases va <;> cases vb <;> dsimp only [stepCycZ3, fuseZn, fuseZ3, fuseY3] <;>
                (rw [strictInitZ_eq]; exact cycRedZ3AuxK_eq k fuel _)

theorem strictRedZ3K_eq (L : List SylZ) (k : List SylZ → Bool) :
    strictRevZ L [] (fun rev => pushRevZ3K rev [] k) = k (redZFast 3 L) := by
  have h := redZFast_append 3 L []
  rw [List.append_nil] at h
  dsimp only [redZFast] at h
  rw [strictRevZ_eq, List.append_nil, pushRevZ3K_eq, ← h]

def reassembleZ (front back : List SylZ) (k : List SylZ → Bool) : Bool :=
  strictRevZ front [] (fun fr => strictRevZ back [] (fun bk => strictRevZ fr bk k))

theorem reassembleZ_eq (front back : List SylZ) (k : List SylZ → Bool) :
    reassembleZ front back k = k (front ++ back.reverse) := by
  unfold reassembleZ
  rw [strictRevZ_eq, List.append_nil, strictRevZ_eq, List.append_nil,
      strictRevZ_eq, List.reverse_reverse]

def splitHalfZ : Nat → List SylZ → List SylZ → (List SylZ → List SylZ → Bool) → Bool
  | 0, rem, fRev, k =>
      strictRevZ fRev [] (fun front =>
        strictRevZ rem [] (fun back => k front back))
  | Nat.succ _, [], fRev, k =>
      strictRevZ fRev [] (fun front => k front [])
  | Nat.succ h, (.x .x1) :: xs, fRev, k => splitHalfZ h xs ((.x .x1) :: fRev) k
  | Nat.succ h, (.x .x2) :: xs, fRev, k => splitHalfZ h xs ((.x .x2) :: fRev) k
  | Nat.succ h, (.x .x3) :: xs, fRev, k => splitHalfZ h xs ((.x .x3) :: fRev) k
  | Nat.succ h, (.y .y1) :: xs, fRev, k => splitHalfZ h xs ((.y .y1) :: fRev) k
  | Nat.succ h, (.y .y2) :: xs, fRev, k => splitHalfZ h xs ((.y .y2) :: fRev) k
  | Nat.succ h, (.y .y3) :: xs, fRev, k => splitHalfZ h xs ((.y .y3) :: fRev) k
  | Nat.succ h, (.y .y4) :: xs, fRev, k => splitHalfZ h xs ((.y .y4) :: fRev) k

theorem splitHalfZ_spec (k : List SylZ → List SylZ → Bool) :
    ∀ (h : Nat) (rem fRev : List SylZ),
      h ≤ rem.length →
      ∃ front back : List SylZ,
        splitHalfZ h rem fRev k = k front back ∧
        front ++ back.reverse = fRev.reverse ++ rem ∧
        front.length = fRev.length + h ∧
        back.length = rem.length - h
  | 0, rem, fRev, _ =>
      ⟨fRev.reverse, rem.reverse,
       by simp [splitHalfZ, strictRevZ_eq],
       by simp,
       by simp,
       by simp⟩
  | Nat.succ _, [], _, hle => by cases hle
  | Nat.succ h, s :: xs, fRev, hle => by
      have hle' : h ≤ xs.length := by simp at hle; omega
      obtain ⟨front, back, heq, happ, hfl, hbl⟩ := splitHalfZ_spec k h xs (s :: fRev) hle'
      refine ⟨front, back, ?_, ?_, ?_, ?_⟩
      · cases s with | x v => cases v <;> exact heq | y v => cases v <;> exact heq
      · rw [happ]; simp [List.append_assoc]
      · rw [hfl]; simp; omega
      · rw [hbl]; simp

def stepDequeZ3 (f : SylZ) (fs : List SylZ) (b : SylZ) (bs : List SylZ)
    (k : List SylZ → Bool)
    (recDeque : List SylZ → List SylZ → (List SylZ → Bool) → Bool)
    (recFallback : List SylZ → (List SylZ → Bool) → Bool) : SylZ → SylZ → Bool
  | .x _, .y _ => reassembleZ (f :: fs) (b :: bs) k
  | .y _, .x _ => reassembleZ (f :: fs) (b :: bs) k
  | .x .x1, .x .x1 => reassembleZ (.x .x2 :: fs) bs (fun mid => recFallback mid k)
  | .x .x1, .x .x2 => recDeque fs bs k
  | .x .x1, .x .x3 => recDeque fs bs k
  | .x .x2, .x .x1 => recDeque fs bs k
  | .x .x2, .x .x2 => reassembleZ (.x .x1 :: fs) bs (fun mid => recFallback mid k)
  | .x .x2, .x .x3 => recDeque fs bs k
  | .x .x3, .x .x1 => recDeque fs bs k
  | .x .x3, .x .x2 => recDeque fs bs k
  | .x .x3, .x .x3 => recDeque fs bs k
  | .y .y1, .y .y1 => reassembleZ (.y .y2 :: fs) bs (fun mid => recFallback mid k)
  | .y .y1, .y .y2 => reassembleZ (.y .y3 :: fs) bs (fun mid => recFallback mid k)
  | .y .y1, .y .y3 => recDeque fs bs k
  | .y .y1, .y .y4 => recDeque fs bs k
  | .y .y2, .y .y1 => reassembleZ (.y .y3 :: fs) bs (fun mid => recFallback mid k)
  | .y .y2, .y .y2 => recDeque fs bs k
  | .y .y2, .y .y3 => reassembleZ (.y .y1 :: fs) bs (fun mid => recFallback mid k)
  | .y .y2, .y .y4 => recDeque fs bs k
  | .y .y3, .y .y1 => recDeque fs bs k
  | .y .y3, .y .y2 => reassembleZ (.y .y1 :: fs) bs (fun mid => recFallback mid k)
  | .y .y3, .y .y3 => reassembleZ (.y .y2 :: fs) bs (fun mid => recFallback mid k)
  | .y .y3, .y .y4 => recDeque fs bs k
  | .y .y4, .y .y1 => recDeque fs bs k
  | .y .y4, .y .y2 => recDeque fs bs k
  | .y .y4, .y .y3 => recDeque fs bs k
  | .y .y4, .y .y4 => recDeque fs bs k

def cycRedDequeZ3Aux : Nat → List SylZ → List SylZ → (List SylZ → Bool) → Bool
  | 0, front, back, k => reassembleZ front back k
  | Nat.succ _, [], back, k => k back
  | Nat.succ _, front, [], k => k front
  | Nat.succ fuel, f :: fs, b :: bs, k =>
      stepDequeZ3 f fs b bs k (cycRedDequeZ3Aux fuel) (cycRedZ3AuxK fuel) b f

theorem cycRedDequeZ3Aux_eq (k : List SylZ → Bool) :
    ∀ (fuel : Nat) (front back : List SylZ),
      front.length ≤ back.length →
      back.length ≤ Nat.succ front.length →
      cycRedDequeZ3Aux fuel front back k = k (cycRedZAux 3 fuel (front ++ back.reverse))
  | 0, front, back, _, _ => reassembleZ_eq front back k
  | Nat.succ _, [], back, _, h2 => by
      rcases back with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩
      · rfl
      · rfl
      · simp at h2
  | Nat.succ _, _ :: _, [], h1, _ => by
      simp at h1
  | Nat.succ fuel, f :: fs, b :: bs, h1, h2 => by
      have h1' : fs.length ≤ bs.length := by simp at h1; omega
      have h2' : bs.length ≤ Nat.succ fs.length := by simp at h2; omega
      obtain ⟨y, tl, hcat, hinit, hlast⟩ := cons_snoc_init_last b (fs ++ bs.reverse)
      have hword : (f :: fs) ++ (b :: bs).reverse = f :: y :: tl := by
        simp only [List.cons_append, List.reverse_cons, ← List.append_assoc, hcat]
      rw [hword]
      unfold cycRedDequeZ3Aux
      simp only [cycRedZAux, cycStepZ, hlast, hinit]
      cases b with
      | x va =>
          cases f with
          | y _ => dsimp only [stepDequeZ3, fuseZn, fuseZ3]; rw [reassembleZ_eq, hword]
          | x vb =>
              cases va <;> cases vb <;> dsimp only [stepDequeZ3, fuseZn, fuseZ3, fuseX3] <;>
                first
                | exact cycRedDequeZ3Aux_eq k fuel fs bs h1' h2'
                | (rw [reassembleZ_eq, cycRedZ3AuxK_eq]; rfl)
      | y va =>
          cases f with
          | x _ => dsimp only [stepDequeZ3, fuseZn, fuseZ3]; rw [reassembleZ_eq, hword]
          | y vb =>
              cases va <;> cases vb <;> dsimp only [stepDequeZ3, fuseZn, fuseZ3, fuseY3] <;>
                first
                | exact cycRedDequeZ3Aux_eq k fuel fs bs h1' h2'
                | (rw [reassembleZ_eq, cycRedZ3AuxK_eq]; rfl)

def cycRedDequeZ3 (fuel : Nat) (pm : List SylZ) (k : List SylZ → Bool) : Bool :=
  splitHalfZ (div2 (lenZ pm)) pm [] (fun front back => cycRedDequeZ3Aux fuel front back k)

theorem cycRedDequeZ3_eq (fuel : Nat) (pm : List SylZ) (k : List SylZ → Bool) :
    cycRedDequeZ3 fuel pm k = k (cycRedZAux 3 fuel pm) := by
  unfold cycRedDequeZ3
  rw [lenZ_eq]
  have hb := div2_bounds pm.length
  obtain ⟨front, back, hsp, happ, hfl, hbl⟩ :=
    splitHalfZ_spec (fun f b => cycRedDequeZ3Aux fuel f b k) (div2 pm.length) pm [] (by omega)
  simp only [List.length_nil, Nat.zero_add] at hfl
  rw [hsp, cycRedDequeZ3Aux_eq k fuel front back (by omega) (by omega), happ]
  rfl

def checkKRotFastZ3 (okFn : List SylZ → Bool) (ms : List (List SylZ)) (Kr : List SylZ) : Bool :=
  strictRevZ Kr [] (fun kr_rev =>
    allList (fun M => pushRevZ3K kr_rev M (fun pm => cycRedDequeZ3 32 pm okFn)) ms)

theorem checkKRotFastZ3_sound {okFn : List SylZ → Bool} {ms : List (List SylZ)}
    {Kr M : List SylZ}
    (hFast : checkKRotFastZ3 okFn ms Kr = true)
    (hMem : M ∈ ms)
    (hM_red : redZFast 3 M = M)
    (hLen : Kr.length + M.length ≤ 32) :
    okFn (cycRedZFast 3 (redZFast 3 (Kr ++ M))) = true := by
  unfold checkKRotFastZ3 at hFast
  rw [strictRevZ_eq, List.append_nil] at hFast
  have h1 : pushRevZ3K Kr.reverse M (fun pm => cycRedDequeZ3 32 pm okFn) = true :=
    allList_mem (fun X => pushRevZ3K Kr.reverse X (fun pm => cycRedDequeZ3 32 pm okFn)) hFast hMem
  rw [pushRevZ3K_eq, cycRedDequeZ3_eq] at h1
  have hpush : redZFast 3 (Kr ++ M) = pushRevZ 3 Kr.reverse M := by
    rw [redZFast_append, hM_red]
  have hplen : (pushRevZ 3 Kr.reverse M).length ≤ 32 := by
    have hp := pushRevZ_len_le 3 Kr.reverse M
    rw [List.length_reverse] at hp
    omega
  rw [hpush, ← cycRedZAux_eq_cycRedZFast 3 32 _ hplen]
  exact h1

theorem redZFast_eq_pushRevZ3 (n : Nat) (L : List SylZ) :
    redZFast n L = pushRevZ n L.reverse [] := by
  have h := redZFast_append n L []
  rw [List.append_nil] at h
  dsimp only [redZFast] at h
  exact h

def strictRedConjZ3 (G U : List SylZ) (k : List SylZ → Bool) : Bool :=
  strictRevZ G [] (fun r1 =>
    strictRevZ U r1 (fun r2 =>
      strictRevZ (revInvZ 3 G) r2 (fun r3 =>
        pushRevZ3K r3 [] k)))

theorem strictRedConjZ3_eq (G U : List SylZ) (k : List SylZ → Bool) :
    strictRedConjZ3 G U k = k (redZFast 3 (G ++ U ++ revInvZ 3 G)) := by
  unfold strictRedConjZ3
  rw [strictRevZ_eq, List.append_nil, strictRevZ_eq, strictRevZ_eq, pushRevZ3K_eq]
  have hrev : (revInvZ 3 G).reverse ++ (U.reverse ++ G.reverse) = (G ++ U ++ revInvZ 3 G).reverse := by
    simp [List.append_assoc]
  rw [hrev, ← redZFast_eq_pushRevZ3]

def zn3_pairInTree (t : BTree (List SylZ)) (xs ys : List (List SylZ)) : Bool :=
  allList (fun A => allList (fun B =>
    strictRevZ A [] (fun revA =>
      pushRevZ3K revA B (fun P =>
        memBTree ltWordZ eqWordZ P t))) ys) xs

theorem zn3_pair_sound {okFn okFnFast : List SylZ → Bool}
    (hokEq : ∀ L, okFnFast L = okFn L)
    (ms2 : List (List SylZ))
    {t : BTree (List SylZ)} {xs ys : List (List SylZ)}
    (hTree : allBTree (fun P => andBool (Nat.ble (lenZ P) 16) (checkKRotFastZ3 okFnFast ms2 P)) t = true)
    (hPair : zn3_pairInTree t xs ys = true)
    (hysProps : allList (fun Y => andBool (eqWordZ (redZFast 3 Y) Y) (Nat.ble (lenZ Y) 8)) ys = true)
    (hms2Props : allList (fun M => andBool (eqWordZ (redZFast 3 M) M) (Nat.ble (lenZ M) 10)) ms2 = true)
    {A B M : List SylZ}
    (hA : A ∈ xs) (hB : B ∈ ys) (hM : M ∈ ms2) :
    okFn (cycRedZFast 3 (redZFast 3 (redZFast 3 (A ++ B) ++ M))) = true := by
  have hPA := allList_mem _ hPair hA
  have hPB := allList_mem _ hPA hB
  rw [strictRevZ_eq, List.append_nil, pushRevZ3K_eq] at hPB
  have hBProps := allList_mem _ hysProps hB
  rw [andBool_eq_and] at hBProps
  have hBRed : redZFast 3 B = B := eqWordZ_sound _ _ (and_left_true hBProps)
  have hAB : pushRevZ 3 A.reverse B = redZFast 3 (A ++ B) := by
    rw [redZFast_append, hBRed]
  rw [hAB] at hPB
  have hChkP := memBTree_sound eqWordZ_sound hPB hTree
  rw [andBool_eq_and, lenZ_eq] at hChkP
  have hPLen : (redZFast 3 (A ++ B)).length ≤ 16 := Nat.ble_eq.mp (and_left_true hChkP)
  have hKRot : checkKRotFastZ3 okFnFast ms2 (redZFast 3 (A ++ B)) = true := and_right_true hChkP
  have hMProps := allList_mem _ hms2Props hM
  rw [andBool_eq_and, lenZ_eq] at hMProps
  have hMRed : redZFast 3 M = M := eqWordZ_sound _ _ (and_left_true hMProps)
  have hMLen : M.length ≤ 10 := Nat.ble_eq.mp (and_right_true hMProps)
  rw [← hokEq]
  exact checkKRotFastZ3_sound hKRot hM hMRed (by omega)

-- ============================================================================
-- Section 3: Monomorphic `SylC` Evaluator for `C₂ * C₃` (`n = 3, 4`)
-- ============================================================================

inductive SylC | a | c1 | c2

def sylCCode : SylC → Nat
  | .a => 0 | .c1 => 1 | .c2 => 2

def eqSylC (x y : SylC) : Bool :=
  Nat.beq (sylCCode x) (sylCCode y)

theorem eqSylC_sound (x y : SylC) (h : eqSylC x y = true) : x = y := by
  cases x <;> cases y <;> first | rfl | cases h

def eqWordC : List SylC → List SylC → Bool
  | [], [] => true
  | x :: xs, y :: ys => andBool (eqSylC x y) (eqWordC xs ys)
  | _, _ => false

theorem eqWordC_sound : ∀ (u v : List SylC), eqWordC u v = true → u = v
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | x :: xs, y :: ys, h => by
      simp only [eqWordC, andBool_eq_and, Bool.and_eq_true] at h
      rw [eqSylC_sound x y h.1, eqWordC_sound xs ys h.2]

def lenC : List SylC → Nat
  | [] => 0
  | _ :: xs => Nat.succ (lenC xs)

theorem lenC_eq : ∀ L : List SylC, lenC L = L.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (lenC_eq xs)

def ltLexC : List SylC → List SylC → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      match eqSylC x y with
      | true => ltLexC xs ys
      | false => Nat.blt (sylCCode x) (sylCCode y)

def ltWordC (u v : List SylC) : Bool :=
  match Nat.beq (lenC u) (lenC v) with
  | true => ltLexC u v
  | false => Nat.blt (lenC u) (lenC v)

def invSylCFast : SylC → SylC
  | .a => .a | .c1 => .c2 | .c2 => .c1

def revInvCFast (w : List SylC) : List SylC :=
  (w.map invSylCFast).reverse

def actACFast : List SylC → List SylC
  | [] => [.a]
  | .a :: rest => rest
  | .c1 :: rest => .a :: .c1 :: rest
  | .c2 :: rest => .a :: .c2 :: rest

def actCCFast : List SylC → List SylC
  | [] => [.c1]
  | .a :: rest => .c1 :: .a :: rest
  | .c1 :: rest => .c2 :: rest
  | .c2 :: rest => rest

def actSylCFast : SylC → List SylC → List SylC
  | .a, L => actACFast L
  | .c1, L => actCCFast L
  | .c2, L => actCCFast (actCCFast L)

def redCFast : List SylC → List SylC
  | [] => []
  | s :: xs => actSylCFast s (redCFast xs)

def pushRevC : List SylC → List SylC → List SylC
  | [], acc => acc
  | s :: ks, acc => pushRevC ks (actSylCFast s acc)

theorem pushRevC_append :
    ∀ (A B : List SylC) (acc : List SylC),
      pushRevC (A ++ B) acc = pushRevC B (pushRevC A acc)
  | [], _, _ => rfl
  | s :: as, B, acc => pushRevC_append as B (actSylCFast s acc)

theorem redCFast_append :
    ∀ (K M : List SylC), redCFast (K ++ M) = pushRevC K.reverse (redCFast M)
  | [], _ => rfl
  | s :: ks, M => by
      simp only [List.cons_append, redCFast, List.reverse_cons, pushRevC_append, pushRevC,
        redCFast_append ks M]

theorem actSylCFast_len_le (s : SylC) (L : List SylC) :
    (actSylCFast s L).length ≤ Nat.succ L.length := by
  cases s
  · rcases L with _ | ⟨_ | _ | _, _⟩ <;> simp [actSylCFast, actACFast] <;> omega
  · rcases L with _ | ⟨_ | _ | _, _⟩ <;> simp [actSylCFast, actCCFast] <;> omega
  · rcases L with _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _⟩⟩ <;> simp [actSylCFast, actCCFast] <;> omega

theorem pushRevC_len_le :
    ∀ (ks acc : List SylC), (pushRevC ks acc).length ≤ ks.length + acc.length
  | [], acc => by simp [pushRevC]
  | s :: ks, acc => by
      have ih := pushRevC_len_le ks (actSylCFast s acc)
      have ha := actSylCFast_len_le s acc
      simp only [pushRevC, List.length_cons]
      omega

def cycStepCFast : List SylC → Option (List SylC)
  | [] => none
  | [_] => none
  | x :: y :: tl =>
      match x, lastElem y tl with
      | .a, .a => some (initList y tl)
      | .a, .c1 => none
      | .a, .c2 => none
      | .c1, .a => none
      | .c1, .c1 => some (.c2 :: initList y tl)
      | .c1, .c2 => some (initList y tl)
      | .c2, .a => none
      | .c2, .c1 => some (initList y tl)
      | .c2, .c2 => some (.c1 :: initList y tl)

theorem cycStepCFast_lt {L L' : List SylC} (h : cycStepCFast L = some L') :
    L'.length < L.length := by
  rcases L with _ | ⟨x, _ | ⟨y, tl⟩⟩
  · cases h
  · cases h
  · have hinit : (initList y tl).length = tl.length := initList_length y tl
    simp only [cycStepCFast] at h
    cases x <;> cases hlast : lastElem y tl <;> rw [hlast] at h <;> dsimp only at h <;>
      first
      | (cases h; done)
      | (injection h with h'; subst h'; simp only [List.length_cons, hinit]; omega)

def cycRedSylCAux : Nat → List SylC → List SylC
  | 0, s => s
  | Nat.succ fuel, s =>
      match cycStepCFast s with
      | none => s
      | some s' => cycRedSylCAux fuel s'

def cycRedSylCFast (s : List SylC) : List SylC :=
  cycRedSylCAux s.length s

theorem cycRedSylCAux_eq_cycRedSylCFast :
    ∀ (fuel : Nat) (s : List SylC), s.length ≤ fuel → cycRedSylCAux fuel s = cycRedSylCFast s
  | 0, s, hle => by
      have h0 : s.length = 0 := by omega
      unfold cycRedSylCFast; rw [h0]
  | Nat.succ fuel, s, hle => by
      unfold cycRedSylCFast
      rcases hlen : s.length with _ | m
      · rcases s with _ | _
        · rfl
        · cases hlen
      · simp only [cycRedSylCAux]
        cases hst : cycStepCFast s with
        | none => rfl
        | some s' =>
            have hlt := cycStepCFast_lt hst
            rw [hlen] at hlt
            exact (cycRedSylCAux_eq_cycRedSylCFast fuel s' (by omega)).trans
              (cycRedSylCAux_eq_cycRedSylCFast m s' (by omega)).symm

def cResFast : List SylC → List Bool
  | [] => []
  | .a :: xs => cResFast xs
  | .c1 :: xs => false :: cResFast xs
  | .c2 :: xs => true :: cResFast xs

def adjTTChainFast : List Bool → Nat
  | true :: true :: rest => Nat.succ (adjTTChainFast (true :: rest))
  | _ :: rest => adjTTChainFast rest
  | [] => 0

def cycAdjTTFast : List Bool → Nat
  | [] => 0
  | b :: bs => adjTTChainFast (b :: (bs ++ [b]))

def run3ChainFast : List Bool → Nat
  | x :: y :: z :: rest =>
      match bEq x y && bEq y z with
      | true => Nat.succ (run3ChainFast (y :: z :: rest))
      | false => run3ChainFast (y :: z :: rest)
  | _ => 0

def cycRun3Fast : List Bool → Nat
  | [] => 0
  | [_] => 0
  | [_, _] => 0
  | a :: b :: c :: rest => run3ChainFast (a :: b :: c :: (rest ++ [a, b]))

def countBoolFast (target : Bool) : List Bool → Nat
  | [] => 0
  | x :: xs =>
      match bEq x target with
      | true => Nat.succ (countBoolFast target xs)
      | false => countBoolFast target xs

def strictRevBool : List Bool → List Bool → (List Bool → Bool) → Bool
  | [], acc, k => k acc
  | true :: xs, acc, k => strictRevBool xs (true :: acc) k
  | false :: xs, acc, k => strictRevBool xs (false :: acc) k

theorem strictRevBool_eq (k : List Bool → Bool) :
    ∀ (L acc : List Bool), strictRevBool L acc k = k (L.reverse ++ acc)
  | [], acc => rfl
  | b :: xs, acc => by
      cases b <;> simpa [strictRevBool, List.reverse_cons, List.append_assoc] using strictRevBool_eq k xs _

def withStrictBool (L : List Bool) (k : List Bool → Bool) : Bool :=
  strictRevBool L [] (fun rev => strictRevBool rev [] k)

theorem withStrictBool_eq (L : List Bool) (k : List Bool → Bool) :
    withStrictBool L k = k L := by
  unfold withStrictBool
  rw [strictRevBool_eq, List.append_nil, strictRevBool_eq, List.append_nil, List.reverse_reverse]

def okFinalC2C3_3 (cycW : List SylC) : Bool :=
  withStrictBool (cResFast cycW) (fun N =>
    Nat.ble N.length 1 ||
    Nat.ble 1 (cycAdjTTFast N) ||
    Nat.ble 1 (cycRun3Fast N) ||
    (Nat.beq (countBoolFast true N) 4 && Nat.beq (countBoolFast false N) 5) ||
    (Nat.beq (countBoolFast true N) 4 && Nat.beq (countBoolFast false N) 7))

def okFinalC2C3_4 (cycW : List SylC) : Bool :=
  withStrictBool (cResFast cycW) (fun N =>
    Nat.ble N.length 1 ||
    Nat.ble 1 (cycAdjTTFast N) ||
    Nat.ble 1 (cycRun3Fast N))

def snocBool : List Bool → Bool → List Bool
  | [], z => [z]
  | x :: xs, z => x :: snocBool xs z

theorem snocBool_eq (z : Bool) : ∀ L : List Bool, snocBool L z = L ++ [z]
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (snocBool_eq z xs)

def snoc2Bool : List Bool → Bool → Bool → List Bool
  | [], y, z => [y, z]
  | x :: xs, y, z => x :: snoc2Bool xs y z

theorem snoc2Bool_eq (y z : Bool) : ∀ L : List Bool, snoc2Bool L y z = L ++ [y, z]
  | [] => rfl
  | x :: xs => congrArg (x :: ·) (snoc2Bool_eq y z xs)

def isShortBool : List Bool → Bool
  | [] => true
  | [_] => true
  | _ :: _ :: _ => false

theorem isShortBool_eq (N : List Bool) : isShortBool N = Nat.ble N.length 1 := by
  rcases N with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

def hasAdjTTAux : Bool → List Bool → Bool
  | _, [] => false
  | true, true :: _ => true
  | _, y :: rest => hasAdjTTAux y rest

theorem hasAdjTTAux_eq : ∀ (x : Bool) (rest : List Bool),
    hasAdjTTAux x rest = Nat.ble 1 (adjTTChainFast (x :: rest))
  | x, [] => by cases x <;> rfl
  | true, true :: _ => rfl
  | true, false :: rest => hasAdjTTAux_eq false rest
  | false, y :: rest => by cases y <;> exact hasAdjTTAux_eq _ rest

def hasAdjTTChain : List Bool → Bool
  | [] => false
  | x :: rest => hasAdjTTAux x rest

theorem hasAdjTTChain_eq (L : List Bool) : hasAdjTTChain L = Nat.ble 1 (adjTTChainFast L) := by
  cases L with
  | nil => rfl
  | cons x rest => exact hasAdjTTAux_eq x rest

def hasCycAdjTT : List Bool → Bool
  | [] => false
  | b :: bs => hasAdjTTAux b (snocBool bs b)

theorem hasCycAdjTT_eq (N : List Bool) : hasCycAdjTT N = Nat.ble 1 (cycAdjTTFast N) := by
  cases N with
  | nil => rfl
  | cons b bs => simp only [hasCycAdjTT, cycAdjTTFast, snocBool_eq, hasAdjTTAux_eq]

def hasRun3Aux : Bool → Bool → List Bool → Bool
  | _, _, [] => false
  | true, true, true :: _ => true
  | false, false, false :: _ => true
  | _, y, z :: rest => hasRun3Aux y z rest

theorem hasRun3Aux_eq : ∀ (x y : Bool) (rest : List Bool),
    hasRun3Aux x y rest = Nat.ble 1 (run3ChainFast (x :: y :: rest))
  | _, _, [] => rfl
  | x, y, z :: rest => by
      cases x <;> cases y <;> cases z <;>
        first | rfl | exact hasRun3Aux_eq _ _ rest

def hasRun3Chain : List Bool → Bool
  | [] => false
  | [_] => false
  | x :: y :: rest => hasRun3Aux x y rest

theorem hasRun3Chain_eq (L : List Bool) : hasRun3Chain L = Nat.ble 1 (run3ChainFast L) := by
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rfl
  · rfl
  · exact hasRun3Aux_eq x y rest

def hasCycRun3 : List Bool → Bool
  | [] => false
  | [_] => false
  | [_, _] => false
  | a :: b :: c :: rest => hasRun3Aux a b (c :: snoc2Bool rest a b)

theorem hasCycRun3_eq (N : List Bool) : hasCycRun3 N = Nat.ble 1 (cycRun3Fast N) := by
  rcases N with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · rfl
  · rfl
  · simp only [hasCycRun3, cycRun3Fast, snoc2Bool_eq, hasRun3Aux_eq]

def okFinalC2C3_3Tail (N : List Bool) : Bool :=
  match hasCycAdjTT N with
  | true => true
  | false =>
      match hasCycRun3 N with
      | true => true
      | false =>
          match Nat.beq (countBoolFast true N) 4 with
          | false => false
          | true =>
              orBool (Nat.beq (countBoolFast false N) 5) (Nat.beq (countBoolFast false N) 7)

def okFinalC2C3_3Check (N : List Bool) : Bool :=
  match isShortBool N with
  | true => true
  | false => okFinalC2C3_3Tail N

def okFinalC2C3_3Fast (cycW : List SylC) : Bool :=
  okFinalC2C3_3Check (cResFast cycW)

theorem okFinalC2C3_3Fast_eq (cycW : List SylC) : okFinalC2C3_3Fast cycW = okFinalC2C3_3 cycW := by
  unfold okFinalC2C3_3Fast okFinalC2C3_3
  rw [withStrictBool_eq]
  generalize cResFast cycW = N
  unfold okFinalC2C3_3Check okFinalC2C3_3Tail
  rw [isShortBool_eq, hasCycAdjTT_eq, hasCycRun3_eq]
  cases Nat.ble N.length 1 <;> cases Nat.ble 1 (cycAdjTTFast N) <;>
    cases Nat.ble 1 (cycRun3Fast N) <;> cases Nat.beq (countBoolFast true N) 4 <;>
    simp [orBool_eq_or]

def okFinalC2C3_4Check (N : List Bool) : Bool :=
  match isShortBool N with
  | true => true
  | false =>
      match hasCycAdjTT N with
      | true => true
      | false => hasCycRun3 N

def okFinalC2C3_4Fast (cycW : List SylC) : Bool :=
  okFinalC2C3_4Check (cResFast cycW)

theorem okFinalC2C3_4Fast_eq (cycW : List SylC) : okFinalC2C3_4Fast cycW = okFinalC2C3_4 cycW := by
  unfold okFinalC2C3_4Fast okFinalC2C3_4
  rw [withStrictBool_eq]
  generalize cResFast cycW = N
  unfold okFinalC2C3_4Check
  rw [isShortBool_eq, hasCycAdjTT_eq, hasCycRun3_eq]
  cases Nat.ble N.length 1 <;> cases Nat.ble 1 (cycAdjTTFast N) <;> rfl

-- Strict literal-list CPS combinators for `SylC`:
def strictRevC : List SylC → List SylC → (List SylC → Bool) → Bool
  | [], acc, k => k acc
  | .a :: xs, acc, k => strictRevC xs (.a :: acc) k
  | .c1 :: xs, acc, k => strictRevC xs (.c1 :: acc) k
  | .c2 :: xs, acc, k => strictRevC xs (.c2 :: acc) k

theorem strictRevC_eq (k : List SylC → Bool) :
    ∀ (L acc : List SylC), strictRevC L acc k = k (L.reverse ++ acc)
  | [], acc => rfl
  | s :: xs, acc => by
      cases s <;> simpa [strictRevC, List.reverse_cons, List.append_assoc] using strictRevC_eq k xs _

def withStrictC (L : List SylC) (k : List SylC → Bool) : Bool :=
  strictRevC L [] (fun rev => strictRevC rev [] k)

theorem withStrictC_eq (L : List SylC) (k : List SylC → Bool) :
    withStrictC L k = k L := by
  unfold withStrictC
  rw [strictRevC_eq, List.append_nil, strictRevC_eq, List.append_nil, List.reverse_reverse]

def rotOneCK : List SylC → (List SylC → Bool) → Bool
  | [], k => k []
  | .a :: xs, k => strictRevC xs [] (fun rev => strictRevC rev [.a] k)
  | .c1 :: xs, k => strictRevC xs [] (fun rev => strictRevC rev [.c1] k)
  | .c2 :: xs, k => strictRevC xs [] (fun rev => strictRevC rev [.c2] k)

theorem rotOneCK_eq (L : List SylC) (k : List SylC → Bool) :
    rotOneCK L k = k (rotOne L) := by
  rcases L with _ | ⟨s, xs⟩
  · rfl
  · cases s <;>
      (simp only [rotOneCK, rotOne];
       rw [strictRevC_eq, List.append_nil, strictRevC_eq, List.reverse_reverse])

def checkAllRotsAuxC (p : List SylC → Bool) : Nat → List SylC → Bool
  | 0, _ => true
  | Nat.succ k, cur =>
      match p cur with
      | false => false
      | true => rotOneCK cur (fun nxt => checkAllRotsAuxC p k nxt)

def checkAllRotsC (p : List SylC → Bool) (w : List SylC) : Bool :=
  checkAllRotsAuxC p (Nat.succ (lenC w)) w

theorem checkAllRotsAuxC_spec (p : List SylC → Bool) :
    ∀ (k r : Nat) (cur : List SylC),
      checkAllRotsAuxC p (Nat.succ k) cur = true → r ≤ k → p (iterRot r cur) = true
  | _, 0, cur, h, _ => by
      unfold checkAllRotsAuxC at h
      cases hp : p cur <;> rw [hp] at h
      · cases h
      · exact hp
  | 0, Nat.succ _, _, _, hr => by
      cases hr
  | Nat.succ k, Nat.succ r, cur, h, hr => by
      unfold checkAllRotsAuxC at h
      cases hp : p cur <;> rw [hp] at h
      · cases h
      · dsimp only at h
        rw [rotOneCK_eq] at h
        exact checkAllRotsAuxC_spec p k r (rotOne cur) h (Nat.le_of_succ_le_succ hr)

theorem checkAllRotsC_spec {p : List SylC → Bool} {w : List SylC}
    (h : checkAllRotsC p w = true) {r : Nat} (hr : r ≤ w.length) :
    p (iterRot r w) = true := by
  unfold checkAllRotsC at h
  rw [lenC_eq] at h
  exact checkAllRotsAuxC_spec p w.length r w h hr

def anyRotAuxC (p : List SylC → Bool) : Nat → List SylC → Bool
  | 0, _ => false
  | Nat.succ k, cur =>
      match p cur with
      | true => true
      | false => rotOneCK cur (fun nxt => anyRotAuxC p k nxt)

def anyRotC (p : List SylC → Bool) (w : List SylC) : Bool :=
  anyRotAuxC p (Nat.succ (lenC w)) w

theorem anyRotAuxC_spec (p : List SylC → Bool) :
    ∀ (k : Nat) (cur : List SylC),
      anyRotAuxC p (Nat.succ k) cur = true → ∃ s, s ≤ k ∧ p (iterRot s cur) = true
  | 0, cur, h => by
      unfold anyRotAuxC at h
      cases hp : p cur <;> rw [hp] at h <;> dsimp only at h
      · rw [rotOneCK_eq] at h
        cases h
      · exact ⟨0, Nat.le_refl 0, hp⟩
  | Nat.succ k, cur, h => by
      unfold anyRotAuxC at h
      cases hp : p cur <;> rw [hp] at h <;> dsimp only at h
      · rw [rotOneCK_eq] at h
        obtain ⟨s, hs, hps⟩ := anyRotAuxC_spec p k (rotOne cur) h
        exact ⟨Nat.succ s, Nat.succ_le_succ hs, hps⟩
      · exact ⟨0, Nat.zero_le _, hp⟩

theorem anyRotC_spec {p : List SylC → Bool} {w : List SylC}
    (h : anyRotC p w = true) :
    ∃ s, s ≤ w.length ∧ p (iterRot s w) = true := by
  unfold anyRotC at h
  rw [lenC_eq] at h
  exact anyRotAuxC_spec p w.length w h

def strictInitC : SylC → List SylC → List SylC → (List SylC → Bool) → Bool
  | _, [], revAcc, k => strictRevC revAcc [] k
  | .a, y :: ys, revAcc, k => strictInitC y ys (.a :: revAcc) k
  | .c1, y :: ys, revAcc, k => strictInitC y ys (.c1 :: revAcc) k
  | .c2, y :: ys, revAcc, k => strictInitC y ys (.c2 :: revAcc) k

theorem strictInitC_eq (k : List SylC → Bool) :
    ∀ (x : SylC) (xs revAcc : List SylC),
      strictInitC x xs revAcc k = k (revAcc.reverse ++ initList x xs)
  | _, [], revAcc => by
      simp only [strictInitC, initList, strictRevC_eq, List.append_nil]
  | s, y :: ys, revAcc => by
      cases s <;> (simp only [strictInitC, initList]; rw [strictInitC_eq]; simp [List.append_assoc])

def stepCycC (x y : SylC) (tl : List SylC) (k : List SylC → Bool)
    (recFuel : List SylC → (List SylC → Bool) → Bool) : SylC → SylC → Bool
  | .a, .a => strictInitC y tl [] (fun mid => recFuel mid k)
  | .a, .c1 => k (x :: y :: tl)
  | .a, .c2 => k (x :: y :: tl)
  | .c1, .a => k (x :: y :: tl)
  | .c1, .c1 => strictInitC y tl [.c2] (fun mid => recFuel mid k)
  | .c1, .c2 => strictInitC y tl [] (fun mid => recFuel mid k)
  | .c2, .a => k (x :: y :: tl)
  | .c2, .c1 => strictInitC y tl [] (fun mid => recFuel mid k)
  | .c2, .c2 => strictInitC y tl [.c1] (fun mid => recFuel mid k)

def cycRedSylCAuxK : Nat → List SylC → (List SylC → Bool) → Bool
  | 0, s, k => k s
  | Nat.succ _, [], k => k []
  | Nat.succ _, [x], k => k [x]
  | Nat.succ fuel, x :: y :: tl, k =>
      stepCycC x y tl k (cycRedSylCAuxK fuel) x (lastElem y tl)

theorem cycRedSylCAuxK_eq (k : List SylC → Bool) :
    ∀ (fuel : Nat) (s : List SylC), cycRedSylCAuxK fuel s k = k (cycRedSylCAux fuel s)
  | 0, _ => rfl
  | Nat.succ _, [] => rfl
  | Nat.succ _, [_] => rfl
  | Nat.succ fuel, x :: y :: tl => by
      unfold cycRedSylCAuxK
      simp only [cycRedSylCAux, cycStepCFast]
      cases x <;> cases lastElem y tl <;> dsimp only [stepCycC] <;>
        first
        | rfl
        | (rw [strictInitC_eq]; exact cycRedSylCAuxK_eq k fuel _)

def pushRevCK : List SylC → List SylC → (List SylC → Bool) → Bool
  | [], acc, k => k acc
  | .a :: ks, [], k => pushRevCK ks [.a] k
  | .a :: ks, .a :: rest, k => pushRevCK ks rest k
  | .a :: ks, .c1 :: rest, k => pushRevCK ks (.a :: .c1 :: rest) k
  | .a :: ks, .c2 :: rest, k => pushRevCK ks (.a :: .c2 :: rest) k
  | .c1 :: ks, [], k => pushRevCK ks [.c1] k
  | .c1 :: ks, .a :: rest, k => pushRevCK ks (.c1 :: .a :: rest) k
  | .c1 :: ks, .c1 :: rest, k => pushRevCK ks (.c2 :: rest) k
  | .c1 :: ks, .c2 :: rest, k => pushRevCK ks rest k
  | .c2 :: ks, [], k => pushRevCK ks [.c2] k
  | .c2 :: ks, .a :: rest, k => pushRevCK ks (.c2 :: .a :: rest) k
  | .c2 :: ks, .c1 :: rest, k => pushRevCK ks rest k
  | .c2 :: ks, .c2 :: [], k => pushRevCK ks [.c1] k
  | .c2 :: ks, .c2 :: .a :: r, k => pushRevCK ks (.c1 :: .a :: r) k
  | .c2 :: ks, .c2 :: .c1 :: r, k => pushRevCK ks (.c2 :: r) k
  | .c2 :: ks, .c2 :: .c2 :: r, k => pushRevCK ks r k

theorem pushRevCK_eq (k : List SylC → Bool) :
    ∀ (ks acc : List SylC), pushRevCK ks acc k = k (pushRevC ks acc)
  | [], _ => rfl
  | s :: ks, [] => by cases s <;> exact pushRevCK_eq k ks _
  | s :: ks, h :: [] => by cases s <;> cases h <;> exact pushRevCK_eq k ks _
  | s :: ks, h :: h2 :: r => by cases s <;> cases h <;> cases h2 <;> exact pushRevCK_eq k ks _

theorem strictRedCK_eq (L : List SylC) (k : List SylC → Bool) :
    strictRevC L [] (fun rev => pushRevCK rev [] k) = k (redCFast L) := by
  have h := redCFast_append L []
  rw [List.append_nil] at h
  dsimp only [redCFast] at h
  rw [strictRevC_eq, List.append_nil, pushRevCK_eq, ← h]

def reassembleC (front back : List SylC) (k : List SylC → Bool) : Bool :=
  strictRevC front [] (fun fr => strictRevC back [] (fun bk => strictRevC fr bk k))

theorem reassembleC_eq (front back : List SylC) (k : List SylC → Bool) :
    reassembleC front back k = k (front ++ back.reverse) := by
  unfold reassembleC
  rw [strictRevC_eq, List.append_nil, strictRevC_eq, List.append_nil,
      strictRevC_eq, List.reverse_reverse]

def splitHalfC : Nat → List SylC → List SylC → (List SylC → List SylC → Bool) → Bool
  | 0, rem, fRev, k =>
      strictRevC fRev [] (fun front =>
        strictRevC rem [] (fun back => k front back))
  | Nat.succ _, [], fRev, k =>
      strictRevC fRev [] (fun front => k front [])
  | Nat.succ h, .a :: xs, fRev, k => splitHalfC h xs (.a :: fRev) k
  | Nat.succ h, .c1 :: xs, fRev, k => splitHalfC h xs (.c1 :: fRev) k
  | Nat.succ h, .c2 :: xs, fRev, k => splitHalfC h xs (.c2 :: fRev) k

theorem splitHalfC_spec (k : List SylC → List SylC → Bool) :
    ∀ (h : Nat) (rem fRev : List SylC),
      h ≤ rem.length →
      ∃ front back : List SylC,
        splitHalfC h rem fRev k = k front back ∧
        front ++ back.reverse = fRev.reverse ++ rem ∧
        front.length = fRev.length + h ∧
        back.length = rem.length - h
  | 0, rem, fRev, _ =>
      ⟨fRev.reverse, rem.reverse,
       by simp [splitHalfC, strictRevC_eq],
       by simp,
       by simp,
       by simp⟩
  | Nat.succ _, [], _, hle => by cases hle
  | Nat.succ h, s :: xs, fRev, hle => by
      have hle' : h ≤ xs.length := by simp at hle; omega
      obtain ⟨front, back, heq, happ, hfl, hbl⟩ := splitHalfC_spec k h xs (s :: fRev) hle'
      refine ⟨front, back, ?_, ?_, ?_, ?_⟩
      · cases s <;> exact heq
      · rw [happ]; simp [List.append_assoc]
      · rw [hfl]; simp; omega
      · rw [hbl]; simp

def stepDequeC (f : SylC) (fs : List SylC) (b : SylC) (bs : List SylC)
    (k : List SylC → Bool)
    (recDeque : List SylC → List SylC → (List SylC → Bool) → Bool)
    (recFallback : List SylC → (List SylC → Bool) → Bool) : SylC → SylC → Bool
  | .a, .a => recDeque fs bs k
  | .a, .c1 => reassembleC (f :: fs) (b :: bs) k
  | .a, .c2 => reassembleC (f :: fs) (b :: bs) k
  | .c1, .a => reassembleC (f :: fs) (b :: bs) k
  | .c1, .c1 => reassembleC (.c2 :: fs) bs (fun mid => recFallback mid k)
  | .c1, .c2 => recDeque fs bs k
  | .c2, .a => reassembleC (f :: fs) (b :: bs) k
  | .c2, .c1 => recDeque fs bs k
  | .c2, .c2 => reassembleC (.c1 :: fs) bs (fun mid => recFallback mid k)

def cycRedDequeCAux : Nat → List SylC → List SylC → (List SylC → Bool) → Bool
  | 0, front, back, k => reassembleC front back k
  | Nat.succ _, [], back, k => k back
  | Nat.succ _, front, [], k => k front
  | Nat.succ fuel, f :: fs, b :: bs, k =>
      stepDequeC f fs b bs k (cycRedDequeCAux fuel) (cycRedSylCAuxK fuel) f b

theorem cycRedDequeCAux_eq (k : List SylC → Bool) :
    ∀ (fuel : Nat) (front back : List SylC),
      front.length ≤ back.length →
      back.length ≤ Nat.succ front.length →
      cycRedDequeCAux fuel front back k = k (cycRedSylCAux fuel (front ++ back.reverse))
  | 0, front, back, _, _ => reassembleC_eq front back k
  | Nat.succ _, [], back, _, h2 => by
      rcases back with _ | ⟨b₁, _ | ⟨b₂, bs⟩⟩
      · rfl
      · rfl
      · simp at h2
  | Nat.succ _, _ :: _, [], h1, _ => by
      simp at h1
  | Nat.succ fuel, f :: fs, b :: bs, h1, h2 => by
      have h1' : fs.length ≤ bs.length := by simp at h1; omega
      have h2' : bs.length ≤ Nat.succ fs.length := by simp at h2; omega
      obtain ⟨y, tl, hcat, hinit, hlast⟩ := cons_snoc_init_last b (fs ++ bs.reverse)
      have hword : (f :: fs) ++ (b :: bs).reverse = f :: y :: tl := by
        simp only [List.cons_append, List.reverse_cons, ← List.append_assoc, hcat]
      rw [hword]
      unfold cycRedDequeCAux
      simp only [cycRedSylCAux, cycStepCFast, hlast, hinit]
      cases f <;> cases b <;> dsimp only [stepDequeC]
      · exact cycRedDequeCAux_eq k fuel fs bs h1' h2'
      · rw [reassembleC_eq, hword]
      · rw [reassembleC_eq, hword]
      · rw [reassembleC_eq, hword]
      · rw [reassembleC_eq, cycRedSylCAuxK_eq]; rfl
      · exact cycRedDequeCAux_eq k fuel fs bs h1' h2'
      · rw [reassembleC_eq, hword]
      · exact cycRedDequeCAux_eq k fuel fs bs h1' h2'
      · rw [reassembleC_eq, cycRedSylCAuxK_eq]; rfl

def cycRedDequeC (fuel : Nat) (pm : List SylC) (k : List SylC → Bool) : Bool :=
  splitHalfC (div2 (lenC pm)) pm [] (fun front back => cycRedDequeCAux fuel front back k)

theorem cycRedDequeC_eq (fuel : Nat) (pm : List SylC) (k : List SylC → Bool) :
    cycRedDequeC fuel pm k = k (cycRedSylCAux fuel pm) := by
  unfold cycRedDequeC
  rw [lenC_eq]
  have hb := div2_bounds pm.length
  obtain ⟨front, back, hsp, happ, hfl, hbl⟩ :=
    splitHalfC_spec (fun f b => cycRedDequeCAux fuel f b k) (div2 pm.length) pm [] (by omega)
  simp only [List.length_nil, Nat.zero_add] at hfl
  rw [hsp, cycRedDequeCAux_eq k fuel front back (by omega) (by omega), happ]
  rfl

def checkKRotFastC (okFn : List SylC → Bool) (ms : List (List SylC)) (Kr : List SylC) : Bool :=
  strictRevC Kr [] (fun kr_rev =>
    allList (fun M => pushRevCK kr_rev M (fun pm => cycRedDequeC 64 pm okFn)) ms)

theorem checkKRotFastC_sound {okFn : List SylC → Bool} {ms : List (List SylC)}
    {Kr M : List SylC}
    (hFast : checkKRotFastC okFn ms Kr = true)
    (hMem : M ∈ ms)
    (hM_red : redCFast M = M)
    (hLen : Kr.length + M.length ≤ 64) :
    okFn (cycRedSylCFast (redCFast (Kr ++ M))) = true := by
  unfold checkKRotFastC at hFast
  rw [strictRevC_eq, List.append_nil] at hFast
  have h1 : pushRevCK Kr.reverse M (fun pm => cycRedDequeC 64 pm okFn) = true :=
    allList_mem (fun X => pushRevCK Kr.reverse X (fun pm => cycRedDequeC 64 pm okFn)) hFast hMem
  rw [pushRevCK_eq, cycRedDequeC_eq] at h1
  have hpush : redCFast (Kr ++ M) = pushRevC Kr.reverse M := by
    rw [redCFast_append, hM_red]
  have hplen : (pushRevC Kr.reverse M).length ≤ 64 := by
    have hp := pushRevC_len_le Kr.reverse M
    rw [List.length_reverse] at hp
    omega
  rw [hpush, ← cycRedSylCAux_eq_cycRedSylCFast 64 _ hplen]
  exact h1

theorem redCFast_eq_pushRevC (L : List SylC) :
    redCFast L = pushRevC L.reverse [] := by
  have h := redCFast_append L []
  rw [List.append_nil] at h
  dsimp only [redCFast] at h
  exact h

def strictRedConjC (G U : List SylC) (k : List SylC → Bool) : Bool :=
  strictRevC G [] (fun r1 =>
    strictRevC U r1 (fun r2 =>
      strictRevC (revInvCFast G) r2 (fun r3 =>
        pushRevCK r3 [] k)))

theorem strictRedConjC_eq (G U : List SylC) (k : List SylC → Bool) :
    strictRedConjC G U k = k (redCFast (G ++ U ++ revInvCFast G)) := by
  unfold strictRedConjC
  rw [strictRevC_eq, List.append_nil, strictRevC_eq, strictRevC_eq, pushRevCK_eq]
  have hrev : (revInvCFast G).reverse ++ (U.reverse ++ G.reverse) = (G ++ U ++ revInvCFast G).reverse := by
    simp [List.append_assoc]
  rw [hrev, ← redCFast_eq_pushRevC]

def c2c3_pairInTree (t : BTree (List SylC)) (xs ys : List (List SylC)) : Bool :=
  allList (fun A => allList (fun B =>
    strictRevC A [] (fun revA =>
      pushRevCK revA B (fun P =>
        memBTree ltWordC eqWordC P t))) ys) xs

theorem c2c3_pair_sound {okFn okFnFast : List SylC → Bool}
    (hokEq : ∀ L, okFnFast L = okFn L)
    (ms0 : List (List SylC))
    {t : BTree (List SylC)} {xs ys : List (List SylC)}
    (hTree : allBTree (fun P => andBool (Nat.ble (lenC P) 40) (checkKRotFastC okFnFast ms0 P)) t = true)
    (hPair : c2c3_pairInTree t xs ys = true)
    (hysProps : allList (fun Y => andBool (eqWordC (redCFast Y) Y) (Nat.ble (lenC Y) 22)) ys = true)
    (hms0Props : allList (fun M => andBool (eqWordC (redCFast M) M) (Nat.ble (lenC M) 22)) ms0 = true)
    {A B M : List SylC}
    (hA : A ∈ xs) (hB : B ∈ ys) (hM : M ∈ ms0) :
    okFn (cycRedSylCFast (redCFast (redCFast (A ++ B) ++ M))) = true := by
  have hPA := allList_mem _ hPair hA
  have hPB := allList_mem _ hPA hB
  rw [strictRevC_eq, List.append_nil, pushRevCK_eq] at hPB
  have hBProps := allList_mem _ hysProps hB
  rw [andBool_eq_and] at hBProps
  have hBRed : redCFast B = B := eqWordC_sound _ _ (and_left_true hBProps)
  have hAB : pushRevC A.reverse B = redCFast (A ++ B) := by
    rw [redCFast_append, hBRed]
  rw [hAB] at hPB
  have hChkP := memBTree_sound eqWordC_sound hPB hTree
  rw [andBool_eq_and, lenC_eq] at hChkP
  have hPLen : (redCFast (A ++ B)).length ≤ 40 := Nat.ble_eq.mp (and_left_true hChkP)
  have hKRot : checkKRotFastC okFnFast ms0 (redCFast (A ++ B)) = true := and_right_true hChkP
  have hMProps := allList_mem _ hms0Props hM
  rw [andBool_eq_and, lenC_eq] at hMProps
  have hMRed : redCFast M = M := eqWordC_sound _ _ (and_left_true hMProps)
  have hMLen : M.length ≤ 22 := Nat.ble_eq.mp (and_right_true hMProps)
  rw [← hokEq]
  exact checkKRotFastC_sound hKRot hM hMRed (by omega)

def wordBFast : List Bool → List SylC
  | [] => []
  | true :: bs => .c2 :: .a :: wordBFast bs
  | false :: bs => .c1 :: .a :: wordBFast bs

def altWordCFast (p : Bool) (E : List Bool) : List SylC :=
  match p with
  | false => wordBFast E
  | true => redCFast ([.a] ++ wordBFast E ++ [.a])

def repBool : Nat → Bool → List Bool
  | 0, _ => []
  | Nat.succ k, b => b :: repBool k b

def baseNecklacesFast (n : Nat) : List (List Bool) :=
  [repBool n true ++ repBool (Nat.succ n) false,
   repBool (Nat.succ n) true ++ repBool n false]

def allRotsBoolAux : Nat → List Bool → List (List Bool)
  | 0, _ => []
  | Nat.succ k, cur => cur :: allRotsBoolAux k (rotOne cur)

def allAltWordsCFast (n : Nat) : List (List SylC) :=
  (baseNecklacesFast n).foldr (fun base acc =>
    (allRotsBoolAux base.length base).foldr (fun E acc2 =>
      altWordCFast false E :: altWordCFast true E :: acc2) acc) []

def coats1CFast : List (List SylC) :=
  [[], [.a], [.c1], [.c2]]

def coatsCCSub : List (List SylC) :=
  [[], [.c1], [.c2]]

-- ============================================================================
-- Section 4: `ℤ_n * ℤ_{n+1}` Tables & Proofs
-- ============================================================================

def zn3_ms1 : List (List SylZ) := [
  [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3],
  [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1],
  [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1],
  [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3],
  [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3],
  [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1],
  [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2],
  [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1],
  [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1],
  [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2],
  [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2],
  [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1],
  [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1],
  [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1],
  [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1],
  [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2],
  [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2],
  [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2],
  [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2],
  [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2],
  [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2],
  [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1],
  [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3],
  [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3],
  [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1],
  [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1],
  [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3],
  [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2],
  [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2],
  [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
]

def zn3_ms2 : List (List SylZ) := [
  [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3],
  [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1],
  [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1],
  [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3],
  [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3],
  [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1],
  [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2],
  [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1],
  [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1],
  [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2],
  [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2],
  [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1],
  [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1],
  [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1],
  [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1],
  [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2],
  [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2],
  [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2],
  [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2],
  [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2],
  [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2],
  [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1],
  [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3],
  [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3],
  [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1],
  [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1],
  [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3],
  [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2],
  [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2],
  [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2],
  [.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2],
  [.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2],
  [.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2],
  [.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2],
  [.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2],
  [.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2],
  [.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2],
  [.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2],
  [.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2],
  [.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2],
  [.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2],
  [.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2],
  [.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1],
  [.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1],
  [.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1],
  [.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1],
  [.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1],
  [.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1],
  [.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1],
  [.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1],
  [.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1],
  [.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1],
  [.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1],
  [.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1],
  [.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3],
  [.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3],
  [.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3],
  [.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3],
  [.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3],
  [.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3],
  [.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2],
  [.y .y2,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y2],
  [.y .y2,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2],
  [.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2],
  [.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2],
  [.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2],
  [.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1],
  [.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1],
  [.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1],
  [.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1],
  [.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1],
  [.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1]
]

private theorem zn3_ms1_props_hold : HoldTrue (allList (fun A => andBool (eqWordZ (redZFast 3 A) A) (Nat.ble (lenZ A) 8)) zn3_ms1) := .mk rfl
private theorem zn3_ms2_props_hold : HoldTrue (allList (fun M => andBool (eqWordZ (redZFast 3 M) M) (Nat.ble (lenZ M) 10)) zn3_ms2) := .mk rfl

def zn3_checkP (P : List SylZ) : Bool :=
  andBool (Nat.ble (lenZ P) 16) (checkKRotFastZ3 okFinalZn3Fast zn3_ms2 P)

def zn3_sub_0 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
    (.node []
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_1 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1]
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2]
      (.node [.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_2 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1]
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1]
      (.node [.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_3 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
    (.node [.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_4 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y2]
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_5 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1]
    (.node [.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2]
      (.node [.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_6 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2]
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_7 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2]
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1]
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_8 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1]
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_9 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3]
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3]
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_10 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1]
    (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_11 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y1]
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_12 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1]
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_13 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_14 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_15 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1]
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_16 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1]
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_17 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_18 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_19 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_20 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_21 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_22 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_23 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_24 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_25 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_26 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_27 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_28 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_29 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_30 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_31 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_32 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_33 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_34 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_35 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_36 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_37 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_38 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_39 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_40 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_41 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
    (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_42 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
    (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_43 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_44 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_45 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_46 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_47 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_48 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_49 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_50 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_51 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_52 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_53 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_54 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_55 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_56 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_57 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_58 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_59 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
    (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_60 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_61 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
    (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_62 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_63 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_64 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_65 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_66 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_67 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_68 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
    (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_69 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
    (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_70 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
    (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_71 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
    (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_72 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_73 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_74 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_75 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_76 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_77 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
      (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_78 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_79 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_80 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_81 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_82 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_83 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_84 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_85 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_86 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_87 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_88 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_89 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_90 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
    (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_91 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
    (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_92 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_93 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_94 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_95 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_96 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_97 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_98 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_99 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_100 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_101 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
      .leaf
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_102 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_103 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
    (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      .leaf
      (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_104 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_105 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
    (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_106 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
    (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_107 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_108 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
    (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_109 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_110 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
    (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      .leaf
      (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_111 : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      .leaf
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_112 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)))

def zn3_sub_113 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_114 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
    (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
      .leaf
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_115 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
    (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
      .leaf
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
      (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        .leaf
        .leaf)
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
        .leaf
        .leaf)))

def zn3_sub_116 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
        .leaf
        .leaf))
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
        .leaf
        .leaf)))

def zn3_sub_117 : BTree (List SylZ) :=
  (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
    (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
      .leaf
      (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_118 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
    (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      .leaf
      (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_119 : BTree (List SylZ) :=
  (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
    (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_120 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_121 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_122 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      .leaf
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_123 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
    (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
      .leaf
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_124 : BTree (List SylZ) :=
  (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
    (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)))

def zn3_sub_125 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      .leaf
      (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_126 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
    (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
      .leaf
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_sub_127 : BTree (List SylZ) :=
  (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
    (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
      .leaf
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
        .leaf
        .leaf))
    (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
        .leaf
        .leaf)
      (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
        .leaf
        .leaf)))

def zn3_tree : BTree (List SylZ) :=
  (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
    (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
      (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1]
        (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2]
          (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
            (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
              (.node [.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3]
                zn3_sub_0
                zn3_sub_1)
              (.node [.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2]
                zn3_sub_2
                zn3_sub_3))
            (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1]
              (.node [.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y2]
                zn3_sub_4
                zn3_sub_5)
              (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1]
                zn3_sub_6
                zn3_sub_7)))
          (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
            (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y2]
              (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3]
                zn3_sub_8
                zn3_sub_9)
              (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3]
                zn3_sub_10
                zn3_sub_11))
            (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
              (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
                zn3_sub_12
                zn3_sub_13)
              (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
                zn3_sub_14
                zn3_sub_15))))
        (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
          (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
            (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
              (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
                zn3_sub_16
                zn3_sub_17)
              (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
                zn3_sub_18
                zn3_sub_19))
            (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
              (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
                zn3_sub_20
                zn3_sub_21)
              (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
                zn3_sub_22
                zn3_sub_23)))
          (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
            (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]
              (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
                zn3_sub_24
                zn3_sub_25)
              (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
                zn3_sub_26
                zn3_sub_27))
            (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
              (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
                zn3_sub_28
                zn3_sub_29)
              (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
                zn3_sub_30
                zn3_sub_31)))))
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
        (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
          (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
            (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
              (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
                zn3_sub_32
                zn3_sub_33)
              (.node [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
                zn3_sub_34
                zn3_sub_35))
            (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
              (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
                zn3_sub_36
                zn3_sub_37)
              (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
                zn3_sub_38
                zn3_sub_39)))
          (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
            (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
              (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
                zn3_sub_40
                zn3_sub_41)
              (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
                zn3_sub_42
                zn3_sub_43))
            (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
              (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
                zn3_sub_44
                zn3_sub_45)
              (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
                zn3_sub_46
                zn3_sub_47))))
        (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
          (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
            (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
              (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]
                zn3_sub_48
                zn3_sub_49)
              (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
                zn3_sub_50
                zn3_sub_51))
            (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
              (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
                zn3_sub_52
                zn3_sub_53)
              (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]
                zn3_sub_54
                zn3_sub_55)))
          (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
            (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
              (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
                zn3_sub_56
                zn3_sub_57)
              (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]
                zn3_sub_58
                zn3_sub_59))
            (.node [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
              (.node [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
                zn3_sub_60
                zn3_sub_61)
              (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]
                zn3_sub_62
                zn3_sub_63))))))
    (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
      (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
        (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
          (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]
            (.node [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
              (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
                zn3_sub_64
                zn3_sub_65)
              (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
                zn3_sub_66
                zn3_sub_67))
            (.node [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
              (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]
                zn3_sub_68
                zn3_sub_69)
              (.node [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
                zn3_sub_70
                zn3_sub_71)))
          (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
            (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
              (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
                zn3_sub_72
                zn3_sub_73)
              (.node [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
                zn3_sub_74
                zn3_sub_75))
            (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
              (.node [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
                zn3_sub_76
                zn3_sub_77)
              (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]
                zn3_sub_78
                zn3_sub_79))))
        (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
          (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
            (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
              (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
                zn3_sub_80
                zn3_sub_81)
              (.node [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
                zn3_sub_82
                zn3_sub_83))
            (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
              (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]
                zn3_sub_84
                zn3_sub_85)
              (.node [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
                zn3_sub_86
                zn3_sub_87)))
          (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
            (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]
              (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]
                zn3_sub_88
                zn3_sub_89)
              (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
                zn3_sub_90
                zn3_sub_91))
            (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
              (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]
                zn3_sub_92
                zn3_sub_93)
              (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
                zn3_sub_94
                zn3_sub_95)))))
      (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
        (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
          (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
            (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]
              (.node [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
                zn3_sub_96
                zn3_sub_97)
              (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]
                zn3_sub_98
                zn3_sub_99))
            (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
              (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]
                zn3_sub_100
                zn3_sub_101)
              (.node [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
                zn3_sub_102
                zn3_sub_103)))
          (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
            (.node [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]
              (.node [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]
                zn3_sub_104
                zn3_sub_105)
              (.node [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
                zn3_sub_106
                zn3_sub_107))
            (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]
              (.node [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
                zn3_sub_108
                zn3_sub_109)
              (.node [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]
                zn3_sub_110
                zn3_sub_111))))
        (.node [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
          (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]
            (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]
              (.node [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]
                zn3_sub_112
                zn3_sub_113)
              (.node [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]
                zn3_sub_114
                zn3_sub_115))
            (.node [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
              (.node [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]
                zn3_sub_116
                zn3_sub_117)
              (.node [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
                zn3_sub_118
                zn3_sub_119)))
          (.node [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]
            (.node [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]
              (.node [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
                zn3_sub_120
                zn3_sub_121)
              (.node [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]
                zn3_sub_122
                zn3_sub_123))
            (.node [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]
              (.node [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]
                zn3_sub_124
                zn3_sub_125)
              (.node [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]
                zn3_sub_126
                zn3_sub_127)))))))

private theorem zn3_sub_ok_0 : HoldTrue (allBTree zn3_checkP zn3_sub_0) := .mk rfl
private theorem zn3_sub_ok_1 : HoldTrue (allBTree zn3_checkP zn3_sub_1) := .mk rfl
private theorem zn3_sub_ok_2 : HoldTrue (allBTree zn3_checkP zn3_sub_2) := .mk rfl
private theorem zn3_sub_ok_3 : HoldTrue (allBTree zn3_checkP zn3_sub_3) := .mk rfl
private theorem zn3_sub_ok_4 : HoldTrue (allBTree zn3_checkP zn3_sub_4) := .mk rfl
private theorem zn3_sub_ok_5 : HoldTrue (allBTree zn3_checkP zn3_sub_5) := .mk rfl
private theorem zn3_sub_ok_6 : HoldTrue (allBTree zn3_checkP zn3_sub_6) := .mk rfl
private theorem zn3_sub_ok_7 : HoldTrue (allBTree zn3_checkP zn3_sub_7) := .mk rfl
private theorem zn3_sub_ok_8 : HoldTrue (allBTree zn3_checkP zn3_sub_8) := .mk rfl
private theorem zn3_sub_ok_9 : HoldTrue (allBTree zn3_checkP zn3_sub_9) := .mk rfl
private theorem zn3_sub_ok_10 : HoldTrue (allBTree zn3_checkP zn3_sub_10) := .mk rfl
private theorem zn3_sub_ok_11 : HoldTrue (allBTree zn3_checkP zn3_sub_11) := .mk rfl
private theorem zn3_sub_ok_12 : HoldTrue (allBTree zn3_checkP zn3_sub_12) := .mk rfl
private theorem zn3_sub_ok_13 : HoldTrue (allBTree zn3_checkP zn3_sub_13) := .mk rfl
private theorem zn3_sub_ok_14 : HoldTrue (allBTree zn3_checkP zn3_sub_14) := .mk rfl
private theorem zn3_sub_ok_15 : HoldTrue (allBTree zn3_checkP zn3_sub_15) := .mk rfl
private theorem zn3_sub_ok_16 : HoldTrue (allBTree zn3_checkP zn3_sub_16) := .mk rfl
private theorem zn3_sub_ok_17 : HoldTrue (allBTree zn3_checkP zn3_sub_17) := .mk rfl
private theorem zn3_sub_ok_18 : HoldTrue (allBTree zn3_checkP zn3_sub_18) := .mk rfl
private theorem zn3_sub_ok_19 : HoldTrue (allBTree zn3_checkP zn3_sub_19) := .mk rfl
private theorem zn3_sub_ok_20 : HoldTrue (allBTree zn3_checkP zn3_sub_20) := .mk rfl
private theorem zn3_sub_ok_21 : HoldTrue (allBTree zn3_checkP zn3_sub_21) := .mk rfl
private theorem zn3_sub_ok_22 : HoldTrue (allBTree zn3_checkP zn3_sub_22) := .mk rfl
private theorem zn3_sub_ok_23 : HoldTrue (allBTree zn3_checkP zn3_sub_23) := .mk rfl
private theorem zn3_sub_ok_24 : HoldTrue (allBTree zn3_checkP zn3_sub_24) := .mk rfl
private theorem zn3_sub_ok_25 : HoldTrue (allBTree zn3_checkP zn3_sub_25) := .mk rfl
private theorem zn3_sub_ok_26 : HoldTrue (allBTree zn3_checkP zn3_sub_26) := .mk rfl
private theorem zn3_sub_ok_27 : HoldTrue (allBTree zn3_checkP zn3_sub_27) := .mk rfl
private theorem zn3_sub_ok_28 : HoldTrue (allBTree zn3_checkP zn3_sub_28) := .mk rfl
private theorem zn3_sub_ok_29 : HoldTrue (allBTree zn3_checkP zn3_sub_29) := .mk rfl
private theorem zn3_sub_ok_30 : HoldTrue (allBTree zn3_checkP zn3_sub_30) := .mk rfl
private theorem zn3_sub_ok_31 : HoldTrue (allBTree zn3_checkP zn3_sub_31) := .mk rfl
private theorem zn3_sub_ok_32 : HoldTrue (allBTree zn3_checkP zn3_sub_32) := .mk rfl
private theorem zn3_sub_ok_33 : HoldTrue (allBTree zn3_checkP zn3_sub_33) := .mk rfl
private theorem zn3_sub_ok_34 : HoldTrue (allBTree zn3_checkP zn3_sub_34) := .mk rfl
private theorem zn3_sub_ok_35 : HoldTrue (allBTree zn3_checkP zn3_sub_35) := .mk rfl
private theorem zn3_sub_ok_36 : HoldTrue (allBTree zn3_checkP zn3_sub_36) := .mk rfl
private theorem zn3_sub_ok_37 : HoldTrue (allBTree zn3_checkP zn3_sub_37) := .mk rfl
private theorem zn3_sub_ok_38 : HoldTrue (allBTree zn3_checkP zn3_sub_38) := .mk rfl
private theorem zn3_sub_ok_39 : HoldTrue (allBTree zn3_checkP zn3_sub_39) := .mk rfl
private theorem zn3_sub_ok_40 : HoldTrue (allBTree zn3_checkP zn3_sub_40) := .mk rfl
private theorem zn3_sub_ok_41 : HoldTrue (allBTree zn3_checkP zn3_sub_41) := .mk rfl
private theorem zn3_sub_ok_42 : HoldTrue (allBTree zn3_checkP zn3_sub_42) := .mk rfl
private theorem zn3_sub_ok_43 : HoldTrue (allBTree zn3_checkP zn3_sub_43) := .mk rfl
private theorem zn3_sub_ok_44 : HoldTrue (allBTree zn3_checkP zn3_sub_44) := .mk rfl
private theorem zn3_sub_ok_45 : HoldTrue (allBTree zn3_checkP zn3_sub_45) := .mk rfl
private theorem zn3_sub_ok_46 : HoldTrue (allBTree zn3_checkP zn3_sub_46) := .mk rfl
private theorem zn3_sub_ok_47 : HoldTrue (allBTree zn3_checkP zn3_sub_47) := .mk rfl
private theorem zn3_sub_ok_48 : HoldTrue (allBTree zn3_checkP zn3_sub_48) := .mk rfl
private theorem zn3_sub_ok_49 : HoldTrue (allBTree zn3_checkP zn3_sub_49) := .mk rfl
private theorem zn3_sub_ok_50 : HoldTrue (allBTree zn3_checkP zn3_sub_50) := .mk rfl
private theorem zn3_sub_ok_51 : HoldTrue (allBTree zn3_checkP zn3_sub_51) := .mk rfl
private theorem zn3_sub_ok_52 : HoldTrue (allBTree zn3_checkP zn3_sub_52) := .mk rfl
private theorem zn3_sub_ok_53 : HoldTrue (allBTree zn3_checkP zn3_sub_53) := .mk rfl
private theorem zn3_sub_ok_54 : HoldTrue (allBTree zn3_checkP zn3_sub_54) := .mk rfl
private theorem zn3_sub_ok_55 : HoldTrue (allBTree zn3_checkP zn3_sub_55) := .mk rfl
private theorem zn3_sub_ok_56 : HoldTrue (allBTree zn3_checkP zn3_sub_56) := .mk rfl
private theorem zn3_sub_ok_57 : HoldTrue (allBTree zn3_checkP zn3_sub_57) := .mk rfl
private theorem zn3_sub_ok_58 : HoldTrue (allBTree zn3_checkP zn3_sub_58) := .mk rfl
private theorem zn3_sub_ok_59 : HoldTrue (allBTree zn3_checkP zn3_sub_59) := .mk rfl
private theorem zn3_sub_ok_60 : HoldTrue (allBTree zn3_checkP zn3_sub_60) := .mk rfl
private theorem zn3_sub_ok_61 : HoldTrue (allBTree zn3_checkP zn3_sub_61) := .mk rfl
private theorem zn3_sub_ok_62 : HoldTrue (allBTree zn3_checkP zn3_sub_62) := .mk rfl
private theorem zn3_sub_ok_63 : HoldTrue (allBTree zn3_checkP zn3_sub_63) := .mk rfl
private theorem zn3_sub_ok_64 : HoldTrue (allBTree zn3_checkP zn3_sub_64) := .mk rfl
private theorem zn3_sub_ok_65 : HoldTrue (allBTree zn3_checkP zn3_sub_65) := .mk rfl
private theorem zn3_sub_ok_66 : HoldTrue (allBTree zn3_checkP zn3_sub_66) := .mk rfl
private theorem zn3_sub_ok_67 : HoldTrue (allBTree zn3_checkP zn3_sub_67) := .mk rfl
private theorem zn3_sub_ok_68 : HoldTrue (allBTree zn3_checkP zn3_sub_68) := .mk rfl
private theorem zn3_sub_ok_69 : HoldTrue (allBTree zn3_checkP zn3_sub_69) := .mk rfl
private theorem zn3_sub_ok_70 : HoldTrue (allBTree zn3_checkP zn3_sub_70) := .mk rfl
private theorem zn3_sub_ok_71 : HoldTrue (allBTree zn3_checkP zn3_sub_71) := .mk rfl
private theorem zn3_sub_ok_72 : HoldTrue (allBTree zn3_checkP zn3_sub_72) := .mk rfl
private theorem zn3_sub_ok_73 : HoldTrue (allBTree zn3_checkP zn3_sub_73) := .mk rfl
private theorem zn3_sub_ok_74 : HoldTrue (allBTree zn3_checkP zn3_sub_74) := .mk rfl
private theorem zn3_sub_ok_75 : HoldTrue (allBTree zn3_checkP zn3_sub_75) := .mk rfl
private theorem zn3_sub_ok_76 : HoldTrue (allBTree zn3_checkP zn3_sub_76) := .mk rfl
private theorem zn3_sub_ok_77 : HoldTrue (allBTree zn3_checkP zn3_sub_77) := .mk rfl
private theorem zn3_sub_ok_78 : HoldTrue (allBTree zn3_checkP zn3_sub_78) := .mk rfl
private theorem zn3_sub_ok_79 : HoldTrue (allBTree zn3_checkP zn3_sub_79) := .mk rfl
private theorem zn3_sub_ok_80 : HoldTrue (allBTree zn3_checkP zn3_sub_80) := .mk rfl
private theorem zn3_sub_ok_81 : HoldTrue (allBTree zn3_checkP zn3_sub_81) := .mk rfl
private theorem zn3_sub_ok_82 : HoldTrue (allBTree zn3_checkP zn3_sub_82) := .mk rfl
private theorem zn3_sub_ok_83 : HoldTrue (allBTree zn3_checkP zn3_sub_83) := .mk rfl
private theorem zn3_sub_ok_84 : HoldTrue (allBTree zn3_checkP zn3_sub_84) := .mk rfl
private theorem zn3_sub_ok_85 : HoldTrue (allBTree zn3_checkP zn3_sub_85) := .mk rfl
private theorem zn3_sub_ok_86 : HoldTrue (allBTree zn3_checkP zn3_sub_86) := .mk rfl
private theorem zn3_sub_ok_87 : HoldTrue (allBTree zn3_checkP zn3_sub_87) := .mk rfl
private theorem zn3_sub_ok_88 : HoldTrue (allBTree zn3_checkP zn3_sub_88) := .mk rfl
private theorem zn3_sub_ok_89 : HoldTrue (allBTree zn3_checkP zn3_sub_89) := .mk rfl
private theorem zn3_sub_ok_90 : HoldTrue (allBTree zn3_checkP zn3_sub_90) := .mk rfl
private theorem zn3_sub_ok_91 : HoldTrue (allBTree zn3_checkP zn3_sub_91) := .mk rfl
private theorem zn3_sub_ok_92 : HoldTrue (allBTree zn3_checkP zn3_sub_92) := .mk rfl
private theorem zn3_sub_ok_93 : HoldTrue (allBTree zn3_checkP zn3_sub_93) := .mk rfl
private theorem zn3_sub_ok_94 : HoldTrue (allBTree zn3_checkP zn3_sub_94) := .mk rfl
private theorem zn3_sub_ok_95 : HoldTrue (allBTree zn3_checkP zn3_sub_95) := .mk rfl
private theorem zn3_sub_ok_96 : HoldTrue (allBTree zn3_checkP zn3_sub_96) := .mk rfl
private theorem zn3_sub_ok_97 : HoldTrue (allBTree zn3_checkP zn3_sub_97) := .mk rfl
private theorem zn3_sub_ok_98 : HoldTrue (allBTree zn3_checkP zn3_sub_98) := .mk rfl
private theorem zn3_sub_ok_99 : HoldTrue (allBTree zn3_checkP zn3_sub_99) := .mk rfl
private theorem zn3_sub_ok_100 : HoldTrue (allBTree zn3_checkP zn3_sub_100) := .mk rfl
private theorem zn3_sub_ok_101 : HoldTrue (allBTree zn3_checkP zn3_sub_101) := .mk rfl
private theorem zn3_sub_ok_102 : HoldTrue (allBTree zn3_checkP zn3_sub_102) := .mk rfl
private theorem zn3_sub_ok_103 : HoldTrue (allBTree zn3_checkP zn3_sub_103) := .mk rfl
private theorem zn3_sub_ok_104 : HoldTrue (allBTree zn3_checkP zn3_sub_104) := .mk rfl
private theorem zn3_sub_ok_105 : HoldTrue (allBTree zn3_checkP zn3_sub_105) := .mk rfl
private theorem zn3_sub_ok_106 : HoldTrue (allBTree zn3_checkP zn3_sub_106) := .mk rfl
private theorem zn3_sub_ok_107 : HoldTrue (allBTree zn3_checkP zn3_sub_107) := .mk rfl
private theorem zn3_sub_ok_108 : HoldTrue (allBTree zn3_checkP zn3_sub_108) := .mk rfl
private theorem zn3_sub_ok_109 : HoldTrue (allBTree zn3_checkP zn3_sub_109) := .mk rfl
private theorem zn3_sub_ok_110 : HoldTrue (allBTree zn3_checkP zn3_sub_110) := .mk rfl
private theorem zn3_sub_ok_111 : HoldTrue (allBTree zn3_checkP zn3_sub_111) := .mk rfl
private theorem zn3_sub_ok_112 : HoldTrue (allBTree zn3_checkP zn3_sub_112) := .mk rfl
private theorem zn3_sub_ok_113 : HoldTrue (allBTree zn3_checkP zn3_sub_113) := .mk rfl
private theorem zn3_sub_ok_114 : HoldTrue (allBTree zn3_checkP zn3_sub_114) := .mk rfl
private theorem zn3_sub_ok_115 : HoldTrue (allBTree zn3_checkP zn3_sub_115) := .mk rfl
private theorem zn3_sub_ok_116 : HoldTrue (allBTree zn3_checkP zn3_sub_116) := .mk rfl
private theorem zn3_sub_ok_117 : HoldTrue (allBTree zn3_checkP zn3_sub_117) := .mk rfl
private theorem zn3_sub_ok_118 : HoldTrue (allBTree zn3_checkP zn3_sub_118) := .mk rfl
private theorem zn3_sub_ok_119 : HoldTrue (allBTree zn3_checkP zn3_sub_119) := .mk rfl
private theorem zn3_sub_ok_120 : HoldTrue (allBTree zn3_checkP zn3_sub_120) := .mk rfl
private theorem zn3_sub_ok_121 : HoldTrue (allBTree zn3_checkP zn3_sub_121) := .mk rfl
private theorem zn3_sub_ok_122 : HoldTrue (allBTree zn3_checkP zn3_sub_122) := .mk rfl
private theorem zn3_sub_ok_123 : HoldTrue (allBTree zn3_checkP zn3_sub_123) := .mk rfl
private theorem zn3_sub_ok_124 : HoldTrue (allBTree zn3_checkP zn3_sub_124) := .mk rfl
private theorem zn3_sub_ok_125 : HoldTrue (allBTree zn3_checkP zn3_sub_125) := .mk rfl
private theorem zn3_sub_ok_126 : HoldTrue (allBTree zn3_checkP zn3_sub_126) := .mk rfl
private theorem zn3_sub_ok_127 : HoldTrue (allBTree zn3_checkP zn3_sub_127) := .mk rfl
private theorem zn3_piv_ok_5 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_19 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_12 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_32 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_46 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_39 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_26 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_59 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_73 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_66 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_87 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_101 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_94 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_80 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_53 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_114 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_128 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_121 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_141 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_155 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_148 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_135 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_168 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_182 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_175 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_196 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_210 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_203 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_189 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_162 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_108 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_223 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_237 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_230 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_250 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_264 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_257 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_244 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_277 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_291 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_284 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_305 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_319 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_312 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_298 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_271 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_332 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_346 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_339 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_359 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_373 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_366 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_353 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_386 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_400 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_393 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_414 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_428 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_421 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_407 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_380 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_326 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_217 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_441 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_455 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_448 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_468 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_482 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_475 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_462 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_495 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_509 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_502 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_523 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_537 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_530 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_516 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_489 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_550 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_564 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_557 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_577 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_591 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_584 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_571 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_604 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_618 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_611 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_632 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_646 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_639 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_625 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_598 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_544 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_659 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_673 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_666 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_686 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_700 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_693 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_680 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_713 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_727 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_720 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_741 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_755 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_748 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_734 : HoldTrue (zn3_checkP [.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_707 : HoldTrue (zn3_checkP [.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_768 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_782 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1]) := .mk rfl
private theorem zn3_piv_ok_775 : HoldTrue (zn3_checkP [.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_795 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_809 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_802 : HoldTrue (zn3_checkP [.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_789 : HoldTrue (zn3_checkP [.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2,.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_822 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_836 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y1,.x .x1,.y .y1,.x .x2,.y .y1,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_829 : HoldTrue (zn3_checkP [.y .y2,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_850 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_864 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_857 : HoldTrue (zn3_checkP [.y .y3,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y2,.x .x2,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_843 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1]) := .mk rfl
private theorem zn3_piv_ok_816 : HoldTrue (zn3_checkP [.y .y1,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y2,.x .x2,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x2]) := .mk rfl
private theorem zn3_piv_ok_762 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y2]) := .mk rfl
private theorem zn3_piv_ok_653 : HoldTrue (zn3_checkP [.y .y2,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1,.y .y3,.x .x2,.y .y3,.x .x1,.y .y1,.x .x1,.y .y3]) := .mk rfl
private theorem zn3_piv_ok_435 : HoldTrue (zn3_checkP [.x .x1,.y .y3,.x .x2,.y .y1,.x .x1,.y .y1,.x .x1,.y .y1,.x .x2,.y .y3,.x .x2,.y .y1,.x .x1]) := .mk rfl

private theorem zn3_tree_hold : HoldTrue (allBTree zn3_checkP zn3_tree) :=
  (allBTree_node_hold zn3_piv_ok_435 (allBTree_node_hold zn3_piv_ok_217 (allBTree_node_hold zn3_piv_ok_108 (allBTree_node_hold zn3_piv_ok_53 (allBTree_node_hold zn3_piv_ok_26 (allBTree_node_hold zn3_piv_ok_12 (allBTree_node_hold zn3_piv_ok_5 zn3_sub_ok_0 zn3_sub_ok_1) (allBTree_node_hold zn3_piv_ok_19 zn3_sub_ok_2 zn3_sub_ok_3)) (allBTree_node_hold zn3_piv_ok_39 (allBTree_node_hold zn3_piv_ok_32 zn3_sub_ok_4 zn3_sub_ok_5) (allBTree_node_hold zn3_piv_ok_46 zn3_sub_ok_6 zn3_sub_ok_7))) (allBTree_node_hold zn3_piv_ok_80 (allBTree_node_hold zn3_piv_ok_66 (allBTree_node_hold zn3_piv_ok_59 zn3_sub_ok_8 zn3_sub_ok_9) (allBTree_node_hold zn3_piv_ok_73 zn3_sub_ok_10 zn3_sub_ok_11)) (allBTree_node_hold zn3_piv_ok_94 (allBTree_node_hold zn3_piv_ok_87 zn3_sub_ok_12 zn3_sub_ok_13) (allBTree_node_hold zn3_piv_ok_101 zn3_sub_ok_14 zn3_sub_ok_15)))) (allBTree_node_hold zn3_piv_ok_162 (allBTree_node_hold zn3_piv_ok_135 (allBTree_node_hold zn3_piv_ok_121 (allBTree_node_hold zn3_piv_ok_114 zn3_sub_ok_16 zn3_sub_ok_17) (allBTree_node_hold zn3_piv_ok_128 zn3_sub_ok_18 zn3_sub_ok_19)) (allBTree_node_hold zn3_piv_ok_148 (allBTree_node_hold zn3_piv_ok_141 zn3_sub_ok_20 zn3_sub_ok_21) (allBTree_node_hold zn3_piv_ok_155 zn3_sub_ok_22 zn3_sub_ok_23))) (allBTree_node_hold zn3_piv_ok_189 (allBTree_node_hold zn3_piv_ok_175 (allBTree_node_hold zn3_piv_ok_168 zn3_sub_ok_24 zn3_sub_ok_25) (allBTree_node_hold zn3_piv_ok_182 zn3_sub_ok_26 zn3_sub_ok_27)) (allBTree_node_hold zn3_piv_ok_203 (allBTree_node_hold zn3_piv_ok_196 zn3_sub_ok_28 zn3_sub_ok_29) (allBTree_node_hold zn3_piv_ok_210 zn3_sub_ok_30 zn3_sub_ok_31))))) (allBTree_node_hold zn3_piv_ok_326 (allBTree_node_hold zn3_piv_ok_271 (allBTree_node_hold zn3_piv_ok_244 (allBTree_node_hold zn3_piv_ok_230 (allBTree_node_hold zn3_piv_ok_223 zn3_sub_ok_32 zn3_sub_ok_33) (allBTree_node_hold zn3_piv_ok_237 zn3_sub_ok_34 zn3_sub_ok_35)) (allBTree_node_hold zn3_piv_ok_257 (allBTree_node_hold zn3_piv_ok_250 zn3_sub_ok_36 zn3_sub_ok_37) (allBTree_node_hold zn3_piv_ok_264 zn3_sub_ok_38 zn3_sub_ok_39))) (allBTree_node_hold zn3_piv_ok_298 (allBTree_node_hold zn3_piv_ok_284 (allBTree_node_hold zn3_piv_ok_277 zn3_sub_ok_40 zn3_sub_ok_41) (allBTree_node_hold zn3_piv_ok_291 zn3_sub_ok_42 zn3_sub_ok_43)) (allBTree_node_hold zn3_piv_ok_312 (allBTree_node_hold zn3_piv_ok_305 zn3_sub_ok_44 zn3_sub_ok_45) (allBTree_node_hold zn3_piv_ok_319 zn3_sub_ok_46 zn3_sub_ok_47)))) (allBTree_node_hold zn3_piv_ok_380 (allBTree_node_hold zn3_piv_ok_353 (allBTree_node_hold zn3_piv_ok_339 (allBTree_node_hold zn3_piv_ok_332 zn3_sub_ok_48 zn3_sub_ok_49) (allBTree_node_hold zn3_piv_ok_346 zn3_sub_ok_50 zn3_sub_ok_51)) (allBTree_node_hold zn3_piv_ok_366 (allBTree_node_hold zn3_piv_ok_359 zn3_sub_ok_52 zn3_sub_ok_53) (allBTree_node_hold zn3_piv_ok_373 zn3_sub_ok_54 zn3_sub_ok_55))) (allBTree_node_hold zn3_piv_ok_407 (allBTree_node_hold zn3_piv_ok_393 (allBTree_node_hold zn3_piv_ok_386 zn3_sub_ok_56 zn3_sub_ok_57) (allBTree_node_hold zn3_piv_ok_400 zn3_sub_ok_58 zn3_sub_ok_59)) (allBTree_node_hold zn3_piv_ok_421 (allBTree_node_hold zn3_piv_ok_414 zn3_sub_ok_60 zn3_sub_ok_61) (allBTree_node_hold zn3_piv_ok_428 zn3_sub_ok_62 zn3_sub_ok_63)))))) (allBTree_node_hold zn3_piv_ok_653 (allBTree_node_hold zn3_piv_ok_544 (allBTree_node_hold zn3_piv_ok_489 (allBTree_node_hold zn3_piv_ok_462 (allBTree_node_hold zn3_piv_ok_448 (allBTree_node_hold zn3_piv_ok_441 zn3_sub_ok_64 zn3_sub_ok_65) (allBTree_node_hold zn3_piv_ok_455 zn3_sub_ok_66 zn3_sub_ok_67)) (allBTree_node_hold zn3_piv_ok_475 (allBTree_node_hold zn3_piv_ok_468 zn3_sub_ok_68 zn3_sub_ok_69) (allBTree_node_hold zn3_piv_ok_482 zn3_sub_ok_70 zn3_sub_ok_71))) (allBTree_node_hold zn3_piv_ok_516 (allBTree_node_hold zn3_piv_ok_502 (allBTree_node_hold zn3_piv_ok_495 zn3_sub_ok_72 zn3_sub_ok_73) (allBTree_node_hold zn3_piv_ok_509 zn3_sub_ok_74 zn3_sub_ok_75)) (allBTree_node_hold zn3_piv_ok_530 (allBTree_node_hold zn3_piv_ok_523 zn3_sub_ok_76 zn3_sub_ok_77) (allBTree_node_hold zn3_piv_ok_537 zn3_sub_ok_78 zn3_sub_ok_79)))) (allBTree_node_hold zn3_piv_ok_598 (allBTree_node_hold zn3_piv_ok_571 (allBTree_node_hold zn3_piv_ok_557 (allBTree_node_hold zn3_piv_ok_550 zn3_sub_ok_80 zn3_sub_ok_81) (allBTree_node_hold zn3_piv_ok_564 zn3_sub_ok_82 zn3_sub_ok_83)) (allBTree_node_hold zn3_piv_ok_584 (allBTree_node_hold zn3_piv_ok_577 zn3_sub_ok_84 zn3_sub_ok_85) (allBTree_node_hold zn3_piv_ok_591 zn3_sub_ok_86 zn3_sub_ok_87))) (allBTree_node_hold zn3_piv_ok_625 (allBTree_node_hold zn3_piv_ok_611 (allBTree_node_hold zn3_piv_ok_604 zn3_sub_ok_88 zn3_sub_ok_89) (allBTree_node_hold zn3_piv_ok_618 zn3_sub_ok_90 zn3_sub_ok_91)) (allBTree_node_hold zn3_piv_ok_639 (allBTree_node_hold zn3_piv_ok_632 zn3_sub_ok_92 zn3_sub_ok_93) (allBTree_node_hold zn3_piv_ok_646 zn3_sub_ok_94 zn3_sub_ok_95))))) (allBTree_node_hold zn3_piv_ok_762 (allBTree_node_hold zn3_piv_ok_707 (allBTree_node_hold zn3_piv_ok_680 (allBTree_node_hold zn3_piv_ok_666 (allBTree_node_hold zn3_piv_ok_659 zn3_sub_ok_96 zn3_sub_ok_97) (allBTree_node_hold zn3_piv_ok_673 zn3_sub_ok_98 zn3_sub_ok_99)) (allBTree_node_hold zn3_piv_ok_693 (allBTree_node_hold zn3_piv_ok_686 zn3_sub_ok_100 zn3_sub_ok_101) (allBTree_node_hold zn3_piv_ok_700 zn3_sub_ok_102 zn3_sub_ok_103))) (allBTree_node_hold zn3_piv_ok_734 (allBTree_node_hold zn3_piv_ok_720 (allBTree_node_hold zn3_piv_ok_713 zn3_sub_ok_104 zn3_sub_ok_105) (allBTree_node_hold zn3_piv_ok_727 zn3_sub_ok_106 zn3_sub_ok_107)) (allBTree_node_hold zn3_piv_ok_748 (allBTree_node_hold zn3_piv_ok_741 zn3_sub_ok_108 zn3_sub_ok_109) (allBTree_node_hold zn3_piv_ok_755 zn3_sub_ok_110 zn3_sub_ok_111)))) (allBTree_node_hold zn3_piv_ok_816 (allBTree_node_hold zn3_piv_ok_789 (allBTree_node_hold zn3_piv_ok_775 (allBTree_node_hold zn3_piv_ok_768 zn3_sub_ok_112 zn3_sub_ok_113) (allBTree_node_hold zn3_piv_ok_782 zn3_sub_ok_114 zn3_sub_ok_115)) (allBTree_node_hold zn3_piv_ok_802 (allBTree_node_hold zn3_piv_ok_795 zn3_sub_ok_116 zn3_sub_ok_117) (allBTree_node_hold zn3_piv_ok_809 zn3_sub_ok_118 zn3_sub_ok_119))) (allBTree_node_hold zn3_piv_ok_843 (allBTree_node_hold zn3_piv_ok_829 (allBTree_node_hold zn3_piv_ok_822 zn3_sub_ok_120 zn3_sub_ok_121) (allBTree_node_hold zn3_piv_ok_836 zn3_sub_ok_122 zn3_sub_ok_123)) (allBTree_node_hold zn3_piv_ok_857 (allBTree_node_hold zn3_piv_ok_850 zn3_sub_ok_124 zn3_sub_ok_125) (allBTree_node_hold zn3_piv_ok_864 zn3_sub_ok_126 zn3_sub_ok_127)))))))

theorem zn3_tree_ok : allBTree zn3_checkP zn3_tree = true :=
  holdTrue_elim zn3_tree_hold

def zn3_coats1 : List (List SylZ) := [
  [.x .x1],
  [.x .x2],
  [.y .y1],
  [.y .y2],
  [.y .y3],
  []
]

def zn3_coats2 : List (List SylZ) := [
  [.x .x1,.y .y1],
  [.x .x1,.y .y2],
  [.x .x1,.y .y3],
  [.x .x2,.y .y1],
  [.x .x2,.y .y2],
  [.x .x2,.y .y3],
  [.y .y1,.x .x1],
  [.y .y1,.x .x2],
  [.y .y2,.x .x1],
  [.y .y2,.x .x2],
  [.y .y3,.x .x1],
  [.y .y3,.x .x2],
  [.x .x1],
  [.x .x2],
  [.y .y1],
  [.y .y2],
  [.y .y3],
  []
]

private theorem zn3_coats1_cov_hold : HoldTrue (allList (fun G => memList eqWordZ G zn3_coats1) (coatsUpToZFast 3 1)) := .mk rfl
private theorem zn3_coats2_cov_hold : HoldTrue (allList (fun H => memList eqWordZ H zn3_coats2) (coatsUpToZFast 3 2)) := .mk rfl

def zn3_stageM1 : Bool :=
  all12 (fun i => allList (fun G =>
    strictRedConjZ3 G (rotRZFast 3 i) (fun A =>
      memList eqWordZ A zn3_ms1)) zn3_coats1)
private theorem zn3_stageM1_hold : HoldTrue zn3_stageM1 := .mk rfl

def zn3_stageM2 : Bool :=
  all12 (fun i => allList (fun H =>
    strictRedConjZ3 H (rotRZFast 3 i) (fun M =>
      memList eqWordZ M zn3_ms2)) zn3_coats2)
private theorem zn3_stageM2_hold : HoldTrue zn3_stageM2 := .mk rfl

private theorem zn3_stageP_hold : HoldTrue (zn3_pairInTree zn3_tree zn3_ms1 zn3_ms1) := .mk rfl

theorem zn3_master_spec {i j u : Nat} (hi : i < 12) (hj : j < 12) (hu : u < 12)
    {G₁ G₂ H₃ : List SylZ}
    (hG₁ : G₁ ∈ coatsUpToZFast 3 1)
    (hG₂ : G₂ ∈ coatsUpToZFast 3 1)
    (hH₃ : H₃ ∈ coatsUpToZFast 3 2) :
    let F₁ := redZFast 3 (G₁ ++ rotRZFast 3 i ++ revInvZ 3 G₁)
    let F₂ := redZFast 3 (G₂ ++ rotRZFast 3 j ++ revInvZ 3 G₂)
    let F₃ := redZFast 3 (H₃ ++ rotRZFast 3 u ++ revInvZ 3 H₃)
    okFinalZn3 (cycRedZFast 3 (redZFast 3 (redZFast 3 (F₁ ++ F₂) ++ F₃))) = true := by
  intro F₁ F₂ F₃
  have hG₁' : G₁ ∈ zn3_coats1 := memList_mem eqWordZ_sound (allList_mem (fun X => memList eqWordZ X zn3_coats1) (holdTrue_elim zn3_coats1_cov_hold) hG₁)
  have hG₂' : G₂ ∈ zn3_coats1 := memList_mem eqWordZ_sound (allList_mem (fun X => memList eqWordZ X zn3_coats1) (holdTrue_elim zn3_coats1_cov_hold) hG₂)
  have hH₃' : H₃ ∈ zn3_coats2 := memList_mem eqWordZ_sound (allList_mem (fun X => memList eqWordZ X zn3_coats2) (holdTrue_elim zn3_coats2_cov_hold) hH₃)
  have hF₁b := allList_mem _ (all12_true_imp (holdTrue_elim zn3_stageM1_hold) hi) hG₁'
  rw [strictRedConjZ3_eq] at hF₁b
  have hF₂b := allList_mem _ (all12_true_imp (holdTrue_elim zn3_stageM1_hold) hj) hG₂'
  rw [strictRedConjZ3_eq] at hF₂b
  have hF₃b := allList_mem _ (all12_true_imp (holdTrue_elim zn3_stageM2_hold) hu) hH₃'
  rw [strictRedConjZ3_eq] at hF₃b
  exact zn3_pair_sound okFinalZn3Fast_eq zn3_ms2 zn3_tree_ok (holdTrue_elim zn3_stageP_hold)
    (holdTrue_elim zn3_ms1_props_hold) (holdTrue_elim zn3_ms2_props_hold)
    (memList_mem eqWordZ_sound hF₁b) (memList_mem eqWordZ_sound hF₂b) (memList_mem eqWordZ_sound hF₃b)

-- ============================================================================
-- Section 5: `C₂ * C₃` Tables & Proofs
-- ============================================================================

def c2c3_3_alts : List (List SylC) := [
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
]

def c2c3_3_ms0 : List (List SylC) := [
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
]

def c2c3_3_mc1 : List (List SylC) := [
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
]

def c2c3_3_mc2 : List (List SylC) := [
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
]

private theorem c2c3_3_alts_cov_hold : HoldTrue (allList (fun V => memList eqWordC V c2c3_3_alts) (allAltWordsCFast 3)) := .mk rfl
private theorem c2c3_3_ms0_props_hold : HoldTrue (allList (fun X => andBool (eqWordC (redCFast X) X) (Nat.ble (lenC X) 22)) c2c3_3_ms0) := .mk rfl
private theorem c2c3_3_mc1_props_hold : HoldTrue (allList (fun X => andBool (eqWordC (redCFast X) X) (Nat.ble (lenC X) 22)) c2c3_3_mc1) := .mk rfl
private theorem c2c3_3_mc2_props_hold : HoldTrue (allList (fun X => andBool (eqWordC (redCFast X) X) (Nat.ble (lenC X) 22)) c2c3_3_mc2) := .mk rfl

private theorem c2c3_3_stageM0_hold : HoldTrue (allList (fun U => strictRedConjC [] U (fun M => memList eqWordC M c2c3_3_ms0)) c2c3_3_alts) := .mk rfl
private theorem c2c3_3_stageMc1_hold : HoldTrue (allList (fun U => strictRedConjC [.c1] U (fun M => memList eqWordC M c2c3_3_mc1)) c2c3_3_alts) := .mk rfl
private theorem c2c3_3_stageMc2_hold : HoldTrue (allList (fun U => strictRedConjC [.c2] U (fun M => memList eqWordC M c2c3_3_mc2)) c2c3_3_alts) := .mk rfl

def c2c3_3_checkP (P : List SylC) : Bool :=
  andBool (Nat.ble (lenC P) 40) (checkKRotFastC okFinalC2C3_3Fast c2c3_3_ms0 P)

def c2c3_3_sub_0 : BTree (List SylC) :=
  (.node [.c2]
    (.node []
      .leaf
      (.node [.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_1 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_2 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_3 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_4 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_5 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_6 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_7 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_8 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_9 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_10 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_11 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_12 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_13 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_14 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_15 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_16 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_17 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_18 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_19 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_20 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_21 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_22 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_23 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_24 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_25 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_26 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_27 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_28 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_29 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_30 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_31 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_32 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_33 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_34 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_35 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_36 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_37 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_38 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_39 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_40 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_41 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_42 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_43 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_44 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_45 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_46 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_47 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_48 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_49 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_50 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_51 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_52 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_53 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_54 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_55 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_56 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_57 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_58 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_59 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_60 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_61 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_62 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_63 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_64 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_65 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_66 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_67 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_68 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_69 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_70 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_71 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_72 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_73 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_74 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_75 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_76 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_77 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_78 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_79 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_80 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_81 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_82 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_83 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_84 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_85 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_86 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_87 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_88 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_89 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_90 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_91 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_92 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_93 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_94 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_95 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_96 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_97 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_98 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_99 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_100 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_101 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_102 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_103 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_104 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_105 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_106 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_107 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_108 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_109 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_110 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_111 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_112 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_113 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_114 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_115 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_116 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_117 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_118 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_119 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_120 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_121 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_122 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_123 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_124 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_125 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_126 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_127 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_128 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_129 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_130 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_131 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_132 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_133 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_134 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_135 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_136 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_137 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_138 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_139 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_140 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_141 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_142 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_143 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_144 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_145 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_146 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_147 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_148 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_149 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_150 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_151 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_152 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_153 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_154 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_155 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_156 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_157 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_158 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_159 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_160 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_161 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_162 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_163 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_164 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_165 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_166 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_167 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_168 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_169 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_170 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_171 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_172 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_173 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_174 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_175 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_176 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_177 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_178 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_179 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_180 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_181 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_3_sub_182 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_183 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_184 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_185 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_186 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_187 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_188 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_189 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_190 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_191 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_192 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_193 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_194 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_195 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_196 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_197 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_198 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_199 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_200 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_201 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_202 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_203 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_204 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_205 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_206 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_207 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_208 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_209 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_210 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_211 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_212 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_213 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_214 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_215 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_216 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_217 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_218 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_219 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_220 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_221 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_222 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_223 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_224 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_225 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_226 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_227 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_228 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_229 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_230 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_231 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_232 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_233 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_234 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_235 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_236 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_237 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_238 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_239 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_240 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_241 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_242 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_243 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_244 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_245 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_246 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_247 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_248 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_249 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_250 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_251 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_252 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_253 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_3_sub_254 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_sub_255 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_3_tree : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
          (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
            (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
              (.node [.a,.c2,.a,.c2,.a,.c1,.a]
                (.node [.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_0
                  c2c3_3_sub_1)
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_2
                  c2c3_3_sub_3))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_4
                  c2c3_3_sub_5)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_6
                  c2c3_3_sub_7)))
            (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a]
              (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_8
                  c2c3_3_sub_9)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_10
                  c2c3_3_sub_11))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_12
                  c2c3_3_sub_13)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_14
                  c2c3_3_sub_15))))
          (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
            (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_16
                  c2c3_3_sub_17)
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                  c2c3_3_sub_18
                  c2c3_3_sub_19))
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  c2c3_3_sub_20
                  c2c3_3_sub_21)
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_22
                  c2c3_3_sub_23)))
            (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
              (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_24
                  c2c3_3_sub_25)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_26
                  c2c3_3_sub_27))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_28
                  c2c3_3_sub_29)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                  c2c3_3_sub_30
                  c2c3_3_sub_31)))))
        (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
          (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
            (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_32
                  c2c3_3_sub_33)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_34
                  c2c3_3_sub_35))
              (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_36
                  c2c3_3_sub_37)
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_38
                  c2c3_3_sub_39)))
            (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  c2c3_3_sub_40
                  c2c3_3_sub_41)
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_42
                  c2c3_3_sub_43))
              (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_44
                  c2c3_3_sub_45)
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_46
                  c2c3_3_sub_47))))
          (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
            (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_48
                  c2c3_3_sub_49)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_50
                  c2c3_3_sub_51))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_52
                  c2c3_3_sub_53)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_54
                  c2c3_3_sub_55)))
            (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_56
                  c2c3_3_sub_57)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_58
                  c2c3_3_sub_59))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_60
                  c2c3_3_sub_61)
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_62
                  c2c3_3_sub_63))))))
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
          (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
            (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
              (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_64
                  c2c3_3_sub_65)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_66
                  c2c3_3_sub_67))
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_68
                  c2c3_3_sub_69)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_70
                  c2c3_3_sub_71)))
            (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
              (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_72
                  c2c3_3_sub_73)
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  c2c3_3_sub_74
                  c2c3_3_sub_75))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_76
                  c2c3_3_sub_77)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_78
                  c2c3_3_sub_79))))
          (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
            (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_80
                  c2c3_3_sub_81)
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_82
                  c2c3_3_sub_83))
              (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_84
                  c2c3_3_sub_85)
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_86
                  c2c3_3_sub_87)))
            (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
              (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_88
                  c2c3_3_sub_89)
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_90
                  c2c3_3_sub_91))
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_92
                  c2c3_3_sub_93)
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_94
                  c2c3_3_sub_95)))))
        (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
          (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
            (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_96
                  c2c3_3_sub_97)
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_98
                  c2c3_3_sub_99))
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_100
                  c2c3_3_sub_101)
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  c2c3_3_sub_102
                  c2c3_3_sub_103)))
            (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
              (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_104
                  c2c3_3_sub_105)
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_106
                  c2c3_3_sub_107))
              (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_108
                  c2c3_3_sub_109)
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_110
                  c2c3_3_sub_111))))
          (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
            (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
              (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_112
                  c2c3_3_sub_113)
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  c2c3_3_sub_114
                  c2c3_3_sub_115))
              (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_116
                  c2c3_3_sub_117)
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_118
                  c2c3_3_sub_119)))
            (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
              (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_120
                  c2c3_3_sub_121)
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_122
                  c2c3_3_sub_123))
              (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_124
                  c2c3_3_sub_125)
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_126
                  c2c3_3_sub_127)))))))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
          (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
            (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_128
                  c2c3_3_sub_129)
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_130
                  c2c3_3_sub_131))
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                  c2c3_3_sub_132
                  c2c3_3_sub_133)
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_134
                  c2c3_3_sub_135)))
            (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_136
                  c2c3_3_sub_137)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_138
                  c2c3_3_sub_139))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  c2c3_3_sub_140
                  c2c3_3_sub_141)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_142
                  c2c3_3_sub_143))))
          (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
            (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_144
                  c2c3_3_sub_145)
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  c2c3_3_sub_146
                  c2c3_3_sub_147))
              (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_148
                  c2c3_3_sub_149)
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_150
                  c2c3_3_sub_151)))
            (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
              (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_152
                  c2c3_3_sub_153)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  c2c3_3_sub_154
                  c2c3_3_sub_155))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_156
                  c2c3_3_sub_157)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_158
                  c2c3_3_sub_159)))))
        (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
          (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
            (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  c2c3_3_sub_160
                  c2c3_3_sub_161)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_162
                  c2c3_3_sub_163))
              (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_164
                  c2c3_3_sub_165)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_166
                  c2c3_3_sub_167)))
            (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
              (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                  c2c3_3_sub_168
                  c2c3_3_sub_169)
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_170
                  c2c3_3_sub_171))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  c2c3_3_sub_172
                  c2c3_3_sub_173)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_174
                  c2c3_3_sub_175))))
          (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
            (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_176
                  c2c3_3_sub_177)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  c2c3_3_sub_178
                  c2c3_3_sub_179))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                  c2c3_3_sub_180
                  c2c3_3_sub_181)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_182
                  c2c3_3_sub_183)))
            (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_184
                  c2c3_3_sub_185)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  c2c3_3_sub_186
                  c2c3_3_sub_187))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_188
                  c2c3_3_sub_189)
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_190
                  c2c3_3_sub_191))))))
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
          (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
            (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  c2c3_3_sub_192
                  c2c3_3_sub_193)
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_194
                  c2c3_3_sub_195))
              (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_196
                  c2c3_3_sub_197)
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_198
                  c2c3_3_sub_199)))
            (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
              (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_200
                  c2c3_3_sub_201)
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_202
                  c2c3_3_sub_203))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_204
                  c2c3_3_sub_205)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_206
                  c2c3_3_sub_207))))
          (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
            (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
              (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_208
                  c2c3_3_sub_209)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_210
                  c2c3_3_sub_211))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_212
                  c2c3_3_sub_213)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  c2c3_3_sub_214
                  c2c3_3_sub_215)))
            (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_216
                  c2c3_3_sub_217)
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_218
                  c2c3_3_sub_219))
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_220
                  c2c3_3_sub_221)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  c2c3_3_sub_222
                  c2c3_3_sub_223)))))
        (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
          (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
            (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_224
                  c2c3_3_sub_225)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_226
                  c2c3_3_sub_227))
              (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  c2c3_3_sub_228
                  c2c3_3_sub_229)
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_230
                  c2c3_3_sub_231)))
            (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
              (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_232
                  c2c3_3_sub_233)
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  c2c3_3_sub_234
                  c2c3_3_sub_235))
              (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_236
                  c2c3_3_sub_237)
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_238
                  c2c3_3_sub_239))))
          (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
            (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
              (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_240
                  c2c3_3_sub_241)
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  c2c3_3_sub_242
                  c2c3_3_sub_243))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_244
                  c2c3_3_sub_245)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  c2c3_3_sub_246
                  c2c3_3_sub_247)))
            (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  c2c3_3_sub_248
                  c2c3_3_sub_249)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_250
                  c2c3_3_sub_251))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  c2c3_3_sub_252
                  c2c3_3_sub_253)
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  c2c3_3_sub_254
                  c2c3_3_sub_255))))))))

private theorem c2c3_3_sub_ok_0 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_0) := .mk rfl
private theorem c2c3_3_sub_ok_1 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_1) := .mk rfl
private theorem c2c3_3_sub_ok_2 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_2) := .mk rfl
private theorem c2c3_3_sub_ok_3 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_3) := .mk rfl
private theorem c2c3_3_sub_ok_4 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_4) := .mk rfl
private theorem c2c3_3_sub_ok_5 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_5) := .mk rfl
private theorem c2c3_3_sub_ok_6 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_6) := .mk rfl
private theorem c2c3_3_sub_ok_7 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_7) := .mk rfl
private theorem c2c3_3_sub_ok_8 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_8) := .mk rfl
private theorem c2c3_3_sub_ok_9 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_9) := .mk rfl
private theorem c2c3_3_sub_ok_10 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_10) := .mk rfl
private theorem c2c3_3_sub_ok_11 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_11) := .mk rfl
private theorem c2c3_3_sub_ok_12 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_12) := .mk rfl
private theorem c2c3_3_sub_ok_13 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_13) := .mk rfl
private theorem c2c3_3_sub_ok_14 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_14) := .mk rfl
private theorem c2c3_3_sub_ok_15 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_15) := .mk rfl
private theorem c2c3_3_sub_ok_16 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_16) := .mk rfl
private theorem c2c3_3_sub_ok_17 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_17) := .mk rfl
private theorem c2c3_3_sub_ok_18 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_18) := .mk rfl
private theorem c2c3_3_sub_ok_19 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_19) := .mk rfl
private theorem c2c3_3_sub_ok_20 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_20) := .mk rfl
private theorem c2c3_3_sub_ok_21 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_21) := .mk rfl
private theorem c2c3_3_sub_ok_22 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_22) := .mk rfl
private theorem c2c3_3_sub_ok_23 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_23) := .mk rfl
private theorem c2c3_3_sub_ok_24 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_24) := .mk rfl
private theorem c2c3_3_sub_ok_25 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_25) := .mk rfl
private theorem c2c3_3_sub_ok_26 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_26) := .mk rfl
private theorem c2c3_3_sub_ok_27 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_27) := .mk rfl
private theorem c2c3_3_sub_ok_28 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_28) := .mk rfl
private theorem c2c3_3_sub_ok_29 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_29) := .mk rfl
private theorem c2c3_3_sub_ok_30 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_30) := .mk rfl
private theorem c2c3_3_sub_ok_31 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_31) := .mk rfl
private theorem c2c3_3_sub_ok_32 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_32) := .mk rfl
private theorem c2c3_3_sub_ok_33 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_33) := .mk rfl
private theorem c2c3_3_sub_ok_34 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_34) := .mk rfl
private theorem c2c3_3_sub_ok_35 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_35) := .mk rfl
private theorem c2c3_3_sub_ok_36 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_36) := .mk rfl
private theorem c2c3_3_sub_ok_37 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_37) := .mk rfl
private theorem c2c3_3_sub_ok_38 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_38) := .mk rfl
private theorem c2c3_3_sub_ok_39 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_39) := .mk rfl
private theorem c2c3_3_sub_ok_40 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_40) := .mk rfl
private theorem c2c3_3_sub_ok_41 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_41) := .mk rfl
private theorem c2c3_3_sub_ok_42 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_42) := .mk rfl
private theorem c2c3_3_sub_ok_43 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_43) := .mk rfl
private theorem c2c3_3_sub_ok_44 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_44) := .mk rfl
private theorem c2c3_3_sub_ok_45 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_45) := .mk rfl
private theorem c2c3_3_sub_ok_46 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_46) := .mk rfl
private theorem c2c3_3_sub_ok_47 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_47) := .mk rfl
private theorem c2c3_3_sub_ok_48 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_48) := .mk rfl
private theorem c2c3_3_sub_ok_49 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_49) := .mk rfl
private theorem c2c3_3_sub_ok_50 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_50) := .mk rfl
private theorem c2c3_3_sub_ok_51 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_51) := .mk rfl
private theorem c2c3_3_sub_ok_52 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_52) := .mk rfl
private theorem c2c3_3_sub_ok_53 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_53) := .mk rfl
private theorem c2c3_3_sub_ok_54 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_54) := .mk rfl
private theorem c2c3_3_sub_ok_55 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_55) := .mk rfl
private theorem c2c3_3_sub_ok_56 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_56) := .mk rfl
private theorem c2c3_3_sub_ok_57 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_57) := .mk rfl
private theorem c2c3_3_sub_ok_58 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_58) := .mk rfl
private theorem c2c3_3_sub_ok_59 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_59) := .mk rfl
private theorem c2c3_3_sub_ok_60 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_60) := .mk rfl
private theorem c2c3_3_sub_ok_61 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_61) := .mk rfl
private theorem c2c3_3_sub_ok_62 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_62) := .mk rfl
private theorem c2c3_3_sub_ok_63 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_63) := .mk rfl
private theorem c2c3_3_sub_ok_64 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_64) := .mk rfl
private theorem c2c3_3_sub_ok_65 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_65) := .mk rfl
private theorem c2c3_3_sub_ok_66 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_66) := .mk rfl
private theorem c2c3_3_sub_ok_67 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_67) := .mk rfl
private theorem c2c3_3_sub_ok_68 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_68) := .mk rfl
private theorem c2c3_3_sub_ok_69 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_69) := .mk rfl
private theorem c2c3_3_sub_ok_70 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_70) := .mk rfl
private theorem c2c3_3_sub_ok_71 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_71) := .mk rfl
private theorem c2c3_3_sub_ok_72 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_72) := .mk rfl
private theorem c2c3_3_sub_ok_73 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_73) := .mk rfl
private theorem c2c3_3_sub_ok_74 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_74) := .mk rfl
private theorem c2c3_3_sub_ok_75 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_75) := .mk rfl
private theorem c2c3_3_sub_ok_76 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_76) := .mk rfl
private theorem c2c3_3_sub_ok_77 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_77) := .mk rfl
private theorem c2c3_3_sub_ok_78 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_78) := .mk rfl
private theorem c2c3_3_sub_ok_79 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_79) := .mk rfl
private theorem c2c3_3_sub_ok_80 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_80) := .mk rfl
private theorem c2c3_3_sub_ok_81 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_81) := .mk rfl
private theorem c2c3_3_sub_ok_82 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_82) := .mk rfl
private theorem c2c3_3_sub_ok_83 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_83) := .mk rfl
private theorem c2c3_3_sub_ok_84 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_84) := .mk rfl
private theorem c2c3_3_sub_ok_85 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_85) := .mk rfl
private theorem c2c3_3_sub_ok_86 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_86) := .mk rfl
private theorem c2c3_3_sub_ok_87 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_87) := .mk rfl
private theorem c2c3_3_sub_ok_88 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_88) := .mk rfl
private theorem c2c3_3_sub_ok_89 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_89) := .mk rfl
private theorem c2c3_3_sub_ok_90 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_90) := .mk rfl
private theorem c2c3_3_sub_ok_91 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_91) := .mk rfl
private theorem c2c3_3_sub_ok_92 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_92) := .mk rfl
private theorem c2c3_3_sub_ok_93 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_93) := .mk rfl
private theorem c2c3_3_sub_ok_94 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_94) := .mk rfl
private theorem c2c3_3_sub_ok_95 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_95) := .mk rfl
private theorem c2c3_3_sub_ok_96 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_96) := .mk rfl
private theorem c2c3_3_sub_ok_97 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_97) := .mk rfl
private theorem c2c3_3_sub_ok_98 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_98) := .mk rfl
private theorem c2c3_3_sub_ok_99 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_99) := .mk rfl
private theorem c2c3_3_sub_ok_100 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_100) := .mk rfl
private theorem c2c3_3_sub_ok_101 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_101) := .mk rfl
private theorem c2c3_3_sub_ok_102 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_102) := .mk rfl
private theorem c2c3_3_sub_ok_103 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_103) := .mk rfl
private theorem c2c3_3_sub_ok_104 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_104) := .mk rfl
private theorem c2c3_3_sub_ok_105 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_105) := .mk rfl
private theorem c2c3_3_sub_ok_106 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_106) := .mk rfl
private theorem c2c3_3_sub_ok_107 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_107) := .mk rfl
private theorem c2c3_3_sub_ok_108 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_108) := .mk rfl
private theorem c2c3_3_sub_ok_109 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_109) := .mk rfl
private theorem c2c3_3_sub_ok_110 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_110) := .mk rfl
private theorem c2c3_3_sub_ok_111 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_111) := .mk rfl
private theorem c2c3_3_sub_ok_112 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_112) := .mk rfl
private theorem c2c3_3_sub_ok_113 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_113) := .mk rfl
private theorem c2c3_3_sub_ok_114 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_114) := .mk rfl
private theorem c2c3_3_sub_ok_115 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_115) := .mk rfl
private theorem c2c3_3_sub_ok_116 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_116) := .mk rfl
private theorem c2c3_3_sub_ok_117 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_117) := .mk rfl
private theorem c2c3_3_sub_ok_118 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_118) := .mk rfl
private theorem c2c3_3_sub_ok_119 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_119) := .mk rfl
private theorem c2c3_3_sub_ok_120 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_120) := .mk rfl
private theorem c2c3_3_sub_ok_121 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_121) := .mk rfl
private theorem c2c3_3_sub_ok_122 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_122) := .mk rfl
private theorem c2c3_3_sub_ok_123 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_123) := .mk rfl
private theorem c2c3_3_sub_ok_124 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_124) := .mk rfl
private theorem c2c3_3_sub_ok_125 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_125) := .mk rfl
private theorem c2c3_3_sub_ok_126 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_126) := .mk rfl
private theorem c2c3_3_sub_ok_127 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_127) := .mk rfl
private theorem c2c3_3_sub_ok_128 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_128) := .mk rfl
private theorem c2c3_3_sub_ok_129 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_129) := .mk rfl
private theorem c2c3_3_sub_ok_130 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_130) := .mk rfl
private theorem c2c3_3_sub_ok_131 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_131) := .mk rfl
private theorem c2c3_3_sub_ok_132 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_132) := .mk rfl
private theorem c2c3_3_sub_ok_133 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_133) := .mk rfl
private theorem c2c3_3_sub_ok_134 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_134) := .mk rfl
private theorem c2c3_3_sub_ok_135 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_135) := .mk rfl
private theorem c2c3_3_sub_ok_136 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_136) := .mk rfl
private theorem c2c3_3_sub_ok_137 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_137) := .mk rfl
private theorem c2c3_3_sub_ok_138 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_138) := .mk rfl
private theorem c2c3_3_sub_ok_139 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_139) := .mk rfl
private theorem c2c3_3_sub_ok_140 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_140) := .mk rfl
private theorem c2c3_3_sub_ok_141 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_141) := .mk rfl
private theorem c2c3_3_sub_ok_142 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_142) := .mk rfl
private theorem c2c3_3_sub_ok_143 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_143) := .mk rfl
private theorem c2c3_3_sub_ok_144 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_144) := .mk rfl
private theorem c2c3_3_sub_ok_145 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_145) := .mk rfl
private theorem c2c3_3_sub_ok_146 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_146) := .mk rfl
private theorem c2c3_3_sub_ok_147 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_147) := .mk rfl
private theorem c2c3_3_sub_ok_148 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_148) := .mk rfl
private theorem c2c3_3_sub_ok_149 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_149) := .mk rfl
private theorem c2c3_3_sub_ok_150 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_150) := .mk rfl
private theorem c2c3_3_sub_ok_151 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_151) := .mk rfl
private theorem c2c3_3_sub_ok_152 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_152) := .mk rfl
private theorem c2c3_3_sub_ok_153 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_153) := .mk rfl
private theorem c2c3_3_sub_ok_154 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_154) := .mk rfl
private theorem c2c3_3_sub_ok_155 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_155) := .mk rfl
private theorem c2c3_3_sub_ok_156 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_156) := .mk rfl
private theorem c2c3_3_sub_ok_157 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_157) := .mk rfl
private theorem c2c3_3_sub_ok_158 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_158) := .mk rfl
private theorem c2c3_3_sub_ok_159 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_159) := .mk rfl
private theorem c2c3_3_sub_ok_160 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_160) := .mk rfl
private theorem c2c3_3_sub_ok_161 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_161) := .mk rfl
private theorem c2c3_3_sub_ok_162 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_162) := .mk rfl
private theorem c2c3_3_sub_ok_163 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_163) := .mk rfl
private theorem c2c3_3_sub_ok_164 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_164) := .mk rfl
private theorem c2c3_3_sub_ok_165 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_165) := .mk rfl
private theorem c2c3_3_sub_ok_166 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_166) := .mk rfl
private theorem c2c3_3_sub_ok_167 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_167) := .mk rfl
private theorem c2c3_3_sub_ok_168 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_168) := .mk rfl
private theorem c2c3_3_sub_ok_169 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_169) := .mk rfl
private theorem c2c3_3_sub_ok_170 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_170) := .mk rfl
private theorem c2c3_3_sub_ok_171 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_171) := .mk rfl
private theorem c2c3_3_sub_ok_172 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_172) := .mk rfl
private theorem c2c3_3_sub_ok_173 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_173) := .mk rfl
private theorem c2c3_3_sub_ok_174 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_174) := .mk rfl
private theorem c2c3_3_sub_ok_175 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_175) := .mk rfl
private theorem c2c3_3_sub_ok_176 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_176) := .mk rfl
private theorem c2c3_3_sub_ok_177 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_177) := .mk rfl
private theorem c2c3_3_sub_ok_178 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_178) := .mk rfl
private theorem c2c3_3_sub_ok_179 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_179) := .mk rfl
private theorem c2c3_3_sub_ok_180 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_180) := .mk rfl
private theorem c2c3_3_sub_ok_181 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_181) := .mk rfl
private theorem c2c3_3_sub_ok_182 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_182) := .mk rfl
private theorem c2c3_3_sub_ok_183 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_183) := .mk rfl
private theorem c2c3_3_sub_ok_184 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_184) := .mk rfl
private theorem c2c3_3_sub_ok_185 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_185) := .mk rfl
private theorem c2c3_3_sub_ok_186 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_186) := .mk rfl
private theorem c2c3_3_sub_ok_187 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_187) := .mk rfl
private theorem c2c3_3_sub_ok_188 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_188) := .mk rfl
private theorem c2c3_3_sub_ok_189 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_189) := .mk rfl
private theorem c2c3_3_sub_ok_190 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_190) := .mk rfl
private theorem c2c3_3_sub_ok_191 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_191) := .mk rfl
private theorem c2c3_3_sub_ok_192 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_192) := .mk rfl
private theorem c2c3_3_sub_ok_193 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_193) := .mk rfl
private theorem c2c3_3_sub_ok_194 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_194) := .mk rfl
private theorem c2c3_3_sub_ok_195 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_195) := .mk rfl
private theorem c2c3_3_sub_ok_196 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_196) := .mk rfl
private theorem c2c3_3_sub_ok_197 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_197) := .mk rfl
private theorem c2c3_3_sub_ok_198 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_198) := .mk rfl
private theorem c2c3_3_sub_ok_199 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_199) := .mk rfl
private theorem c2c3_3_sub_ok_200 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_200) := .mk rfl
private theorem c2c3_3_sub_ok_201 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_201) := .mk rfl
private theorem c2c3_3_sub_ok_202 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_202) := .mk rfl
private theorem c2c3_3_sub_ok_203 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_203) := .mk rfl
private theorem c2c3_3_sub_ok_204 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_204) := .mk rfl
private theorem c2c3_3_sub_ok_205 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_205) := .mk rfl
private theorem c2c3_3_sub_ok_206 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_206) := .mk rfl
private theorem c2c3_3_sub_ok_207 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_207) := .mk rfl
private theorem c2c3_3_sub_ok_208 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_208) := .mk rfl
private theorem c2c3_3_sub_ok_209 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_209) := .mk rfl
private theorem c2c3_3_sub_ok_210 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_210) := .mk rfl
private theorem c2c3_3_sub_ok_211 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_211) := .mk rfl
private theorem c2c3_3_sub_ok_212 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_212) := .mk rfl
private theorem c2c3_3_sub_ok_213 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_213) := .mk rfl
private theorem c2c3_3_sub_ok_214 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_214) := .mk rfl
private theorem c2c3_3_sub_ok_215 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_215) := .mk rfl
private theorem c2c3_3_sub_ok_216 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_216) := .mk rfl
private theorem c2c3_3_sub_ok_217 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_217) := .mk rfl
private theorem c2c3_3_sub_ok_218 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_218) := .mk rfl
private theorem c2c3_3_sub_ok_219 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_219) := .mk rfl
private theorem c2c3_3_sub_ok_220 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_220) := .mk rfl
private theorem c2c3_3_sub_ok_221 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_221) := .mk rfl
private theorem c2c3_3_sub_ok_222 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_222) := .mk rfl
private theorem c2c3_3_sub_ok_223 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_223) := .mk rfl
private theorem c2c3_3_sub_ok_224 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_224) := .mk rfl
private theorem c2c3_3_sub_ok_225 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_225) := .mk rfl
private theorem c2c3_3_sub_ok_226 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_226) := .mk rfl
private theorem c2c3_3_sub_ok_227 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_227) := .mk rfl
private theorem c2c3_3_sub_ok_228 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_228) := .mk rfl
private theorem c2c3_3_sub_ok_229 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_229) := .mk rfl
private theorem c2c3_3_sub_ok_230 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_230) := .mk rfl
private theorem c2c3_3_sub_ok_231 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_231) := .mk rfl
private theorem c2c3_3_sub_ok_232 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_232) := .mk rfl
private theorem c2c3_3_sub_ok_233 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_233) := .mk rfl
private theorem c2c3_3_sub_ok_234 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_234) := .mk rfl
private theorem c2c3_3_sub_ok_235 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_235) := .mk rfl
private theorem c2c3_3_sub_ok_236 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_236) := .mk rfl
private theorem c2c3_3_sub_ok_237 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_237) := .mk rfl
private theorem c2c3_3_sub_ok_238 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_238) := .mk rfl
private theorem c2c3_3_sub_ok_239 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_239) := .mk rfl
private theorem c2c3_3_sub_ok_240 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_240) := .mk rfl
private theorem c2c3_3_sub_ok_241 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_241) := .mk rfl
private theorem c2c3_3_sub_ok_242 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_242) := .mk rfl
private theorem c2c3_3_sub_ok_243 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_243) := .mk rfl
private theorem c2c3_3_sub_ok_244 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_244) := .mk rfl
private theorem c2c3_3_sub_ok_245 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_245) := .mk rfl
private theorem c2c3_3_sub_ok_246 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_246) := .mk rfl
private theorem c2c3_3_sub_ok_247 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_247) := .mk rfl
private theorem c2c3_3_sub_ok_248 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_248) := .mk rfl
private theorem c2c3_3_sub_ok_249 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_249) := .mk rfl
private theorem c2c3_3_sub_ok_250 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_250) := .mk rfl
private theorem c2c3_3_sub_ok_251 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_251) := .mk rfl
private theorem c2c3_3_sub_ok_252 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_252) := .mk rfl
private theorem c2c3_3_sub_ok_253 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_253) := .mk rfl
private theorem c2c3_3_sub_ok_254 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_254) := .mk rfl
private theorem c2c3_3_sub_ok_255 : HoldTrue (allBTree c2c3_3_checkP c2c3_3_sub_255) := .mk rfl
private theorem c2c3_3_piv_ok_5 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_18 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_12 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_31 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_44 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_38 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_25 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_57 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_70 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_64 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_83 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_96 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_90 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_77 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_51 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_109 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_122 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_116 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_135 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_148 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_142 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_129 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_161 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_174 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_168 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_187 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_201 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_194 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_181 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_155 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_103 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_214 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_227 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_221 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_240 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_253 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_247 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_234 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_266 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_279 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_273 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_292 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_305 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_299 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_286 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_260 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_318 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_331 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_325 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_344 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_357 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_351 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_338 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_370 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_383 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_377 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_396 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_410 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_403 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_390 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_364 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_312 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_208 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_423 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_436 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_430 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_449 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_462 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_456 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_443 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_475 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_488 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_482 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_501 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_514 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_508 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_495 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_469 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_527 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_540 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_534 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_553 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_566 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_560 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_547 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_579 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_592 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_586 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_605 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_619 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_612 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_599 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_573 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_521 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_632 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_645 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_639 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_658 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_671 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_665 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_652 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_684 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_697 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_691 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_710 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_723 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_717 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_704 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_678 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_736 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_749 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_743 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_762 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_775 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_769 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_756 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_788 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_801 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_795 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_814 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_828 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_821 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_808 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_782 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_730 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_626 : HoldTrue (c2c3_3_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_417 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_841 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_854 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_848 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_867 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_880 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_874 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_861 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_893 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_906 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_900 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_919 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_932 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_926 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_913 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_887 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_945 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_958 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_952 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_971 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_984 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_978 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_965 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_997 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1010 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1004 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1023 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1037 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1030 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1017 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_991 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_939 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1050 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1063 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1057 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1076 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1089 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1083 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1070 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1102 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1115 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1109 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1128 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1141 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1135 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1122 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1096 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1154 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1167 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1161 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1180 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1193 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1187 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1174 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1206 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1219 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1213 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1232 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1246 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1239 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1226 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1200 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1148 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1044 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_3_piv_ok_1259 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1272 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1266 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1285 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1298 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1292 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1279 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1311 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1324 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1318 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1337 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1350 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1344 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1331 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1305 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1363 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1376 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1370 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1389 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1402 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1396 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1383 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1415 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1428 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1422 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1441 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1455 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1448 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1435 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1409 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1357 : HoldTrue (c2c3_3_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1468 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1481 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1475 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1494 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1507 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1501 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1488 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1520 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1533 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1527 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1546 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1559 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1553 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1540 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1514 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1572 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1585 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1579 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1598 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1611 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1605 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1592 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1624 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1637 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1631 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1650 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1664 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1657 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1644 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1618 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1566 : HoldTrue (c2c3_3_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_3_piv_ok_1462 : HoldTrue (c2c3_3_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_1253 : HoldTrue (c2c3_3_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_3_piv_ok_835 : HoldTrue (c2c3_3_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl

private theorem c2c3_3_tree_hold : HoldTrue (allBTree c2c3_3_checkP c2c3_3_tree) :=
  (allBTree_node_hold c2c3_3_piv_ok_835 (allBTree_node_hold c2c3_3_piv_ok_417 (allBTree_node_hold c2c3_3_piv_ok_208 (allBTree_node_hold c2c3_3_piv_ok_103 (allBTree_node_hold c2c3_3_piv_ok_51 (allBTree_node_hold c2c3_3_piv_ok_25 (allBTree_node_hold c2c3_3_piv_ok_12 (allBTree_node_hold c2c3_3_piv_ok_5 c2c3_3_sub_ok_0 c2c3_3_sub_ok_1) (allBTree_node_hold c2c3_3_piv_ok_18 c2c3_3_sub_ok_2 c2c3_3_sub_ok_3)) (allBTree_node_hold c2c3_3_piv_ok_38 (allBTree_node_hold c2c3_3_piv_ok_31 c2c3_3_sub_ok_4 c2c3_3_sub_ok_5) (allBTree_node_hold c2c3_3_piv_ok_44 c2c3_3_sub_ok_6 c2c3_3_sub_ok_7))) (allBTree_node_hold c2c3_3_piv_ok_77 (allBTree_node_hold c2c3_3_piv_ok_64 (allBTree_node_hold c2c3_3_piv_ok_57 c2c3_3_sub_ok_8 c2c3_3_sub_ok_9) (allBTree_node_hold c2c3_3_piv_ok_70 c2c3_3_sub_ok_10 c2c3_3_sub_ok_11)) (allBTree_node_hold c2c3_3_piv_ok_90 (allBTree_node_hold c2c3_3_piv_ok_83 c2c3_3_sub_ok_12 c2c3_3_sub_ok_13) (allBTree_node_hold c2c3_3_piv_ok_96 c2c3_3_sub_ok_14 c2c3_3_sub_ok_15)))) (allBTree_node_hold c2c3_3_piv_ok_155 (allBTree_node_hold c2c3_3_piv_ok_129 (allBTree_node_hold c2c3_3_piv_ok_116 (allBTree_node_hold c2c3_3_piv_ok_109 c2c3_3_sub_ok_16 c2c3_3_sub_ok_17) (allBTree_node_hold c2c3_3_piv_ok_122 c2c3_3_sub_ok_18 c2c3_3_sub_ok_19)) (allBTree_node_hold c2c3_3_piv_ok_142 (allBTree_node_hold c2c3_3_piv_ok_135 c2c3_3_sub_ok_20 c2c3_3_sub_ok_21) (allBTree_node_hold c2c3_3_piv_ok_148 c2c3_3_sub_ok_22 c2c3_3_sub_ok_23))) (allBTree_node_hold c2c3_3_piv_ok_181 (allBTree_node_hold c2c3_3_piv_ok_168 (allBTree_node_hold c2c3_3_piv_ok_161 c2c3_3_sub_ok_24 c2c3_3_sub_ok_25) (allBTree_node_hold c2c3_3_piv_ok_174 c2c3_3_sub_ok_26 c2c3_3_sub_ok_27)) (allBTree_node_hold c2c3_3_piv_ok_194 (allBTree_node_hold c2c3_3_piv_ok_187 c2c3_3_sub_ok_28 c2c3_3_sub_ok_29) (allBTree_node_hold c2c3_3_piv_ok_201 c2c3_3_sub_ok_30 c2c3_3_sub_ok_31))))) (allBTree_node_hold c2c3_3_piv_ok_312 (allBTree_node_hold c2c3_3_piv_ok_260 (allBTree_node_hold c2c3_3_piv_ok_234 (allBTree_node_hold c2c3_3_piv_ok_221 (allBTree_node_hold c2c3_3_piv_ok_214 c2c3_3_sub_ok_32 c2c3_3_sub_ok_33) (allBTree_node_hold c2c3_3_piv_ok_227 c2c3_3_sub_ok_34 c2c3_3_sub_ok_35)) (allBTree_node_hold c2c3_3_piv_ok_247 (allBTree_node_hold c2c3_3_piv_ok_240 c2c3_3_sub_ok_36 c2c3_3_sub_ok_37) (allBTree_node_hold c2c3_3_piv_ok_253 c2c3_3_sub_ok_38 c2c3_3_sub_ok_39))) (allBTree_node_hold c2c3_3_piv_ok_286 (allBTree_node_hold c2c3_3_piv_ok_273 (allBTree_node_hold c2c3_3_piv_ok_266 c2c3_3_sub_ok_40 c2c3_3_sub_ok_41) (allBTree_node_hold c2c3_3_piv_ok_279 c2c3_3_sub_ok_42 c2c3_3_sub_ok_43)) (allBTree_node_hold c2c3_3_piv_ok_299 (allBTree_node_hold c2c3_3_piv_ok_292 c2c3_3_sub_ok_44 c2c3_3_sub_ok_45) (allBTree_node_hold c2c3_3_piv_ok_305 c2c3_3_sub_ok_46 c2c3_3_sub_ok_47)))) (allBTree_node_hold c2c3_3_piv_ok_364 (allBTree_node_hold c2c3_3_piv_ok_338 (allBTree_node_hold c2c3_3_piv_ok_325 (allBTree_node_hold c2c3_3_piv_ok_318 c2c3_3_sub_ok_48 c2c3_3_sub_ok_49) (allBTree_node_hold c2c3_3_piv_ok_331 c2c3_3_sub_ok_50 c2c3_3_sub_ok_51)) (allBTree_node_hold c2c3_3_piv_ok_351 (allBTree_node_hold c2c3_3_piv_ok_344 c2c3_3_sub_ok_52 c2c3_3_sub_ok_53) (allBTree_node_hold c2c3_3_piv_ok_357 c2c3_3_sub_ok_54 c2c3_3_sub_ok_55))) (allBTree_node_hold c2c3_3_piv_ok_390 (allBTree_node_hold c2c3_3_piv_ok_377 (allBTree_node_hold c2c3_3_piv_ok_370 c2c3_3_sub_ok_56 c2c3_3_sub_ok_57) (allBTree_node_hold c2c3_3_piv_ok_383 c2c3_3_sub_ok_58 c2c3_3_sub_ok_59)) (allBTree_node_hold c2c3_3_piv_ok_403 (allBTree_node_hold c2c3_3_piv_ok_396 c2c3_3_sub_ok_60 c2c3_3_sub_ok_61) (allBTree_node_hold c2c3_3_piv_ok_410 c2c3_3_sub_ok_62 c2c3_3_sub_ok_63)))))) (allBTree_node_hold c2c3_3_piv_ok_626 (allBTree_node_hold c2c3_3_piv_ok_521 (allBTree_node_hold c2c3_3_piv_ok_469 (allBTree_node_hold c2c3_3_piv_ok_443 (allBTree_node_hold c2c3_3_piv_ok_430 (allBTree_node_hold c2c3_3_piv_ok_423 c2c3_3_sub_ok_64 c2c3_3_sub_ok_65) (allBTree_node_hold c2c3_3_piv_ok_436 c2c3_3_sub_ok_66 c2c3_3_sub_ok_67)) (allBTree_node_hold c2c3_3_piv_ok_456 (allBTree_node_hold c2c3_3_piv_ok_449 c2c3_3_sub_ok_68 c2c3_3_sub_ok_69) (allBTree_node_hold c2c3_3_piv_ok_462 c2c3_3_sub_ok_70 c2c3_3_sub_ok_71))) (allBTree_node_hold c2c3_3_piv_ok_495 (allBTree_node_hold c2c3_3_piv_ok_482 (allBTree_node_hold c2c3_3_piv_ok_475 c2c3_3_sub_ok_72 c2c3_3_sub_ok_73) (allBTree_node_hold c2c3_3_piv_ok_488 c2c3_3_sub_ok_74 c2c3_3_sub_ok_75)) (allBTree_node_hold c2c3_3_piv_ok_508 (allBTree_node_hold c2c3_3_piv_ok_501 c2c3_3_sub_ok_76 c2c3_3_sub_ok_77) (allBTree_node_hold c2c3_3_piv_ok_514 c2c3_3_sub_ok_78 c2c3_3_sub_ok_79)))) (allBTree_node_hold c2c3_3_piv_ok_573 (allBTree_node_hold c2c3_3_piv_ok_547 (allBTree_node_hold c2c3_3_piv_ok_534 (allBTree_node_hold c2c3_3_piv_ok_527 c2c3_3_sub_ok_80 c2c3_3_sub_ok_81) (allBTree_node_hold c2c3_3_piv_ok_540 c2c3_3_sub_ok_82 c2c3_3_sub_ok_83)) (allBTree_node_hold c2c3_3_piv_ok_560 (allBTree_node_hold c2c3_3_piv_ok_553 c2c3_3_sub_ok_84 c2c3_3_sub_ok_85) (allBTree_node_hold c2c3_3_piv_ok_566 c2c3_3_sub_ok_86 c2c3_3_sub_ok_87))) (allBTree_node_hold c2c3_3_piv_ok_599 (allBTree_node_hold c2c3_3_piv_ok_586 (allBTree_node_hold c2c3_3_piv_ok_579 c2c3_3_sub_ok_88 c2c3_3_sub_ok_89) (allBTree_node_hold c2c3_3_piv_ok_592 c2c3_3_sub_ok_90 c2c3_3_sub_ok_91)) (allBTree_node_hold c2c3_3_piv_ok_612 (allBTree_node_hold c2c3_3_piv_ok_605 c2c3_3_sub_ok_92 c2c3_3_sub_ok_93) (allBTree_node_hold c2c3_3_piv_ok_619 c2c3_3_sub_ok_94 c2c3_3_sub_ok_95))))) (allBTree_node_hold c2c3_3_piv_ok_730 (allBTree_node_hold c2c3_3_piv_ok_678 (allBTree_node_hold c2c3_3_piv_ok_652 (allBTree_node_hold c2c3_3_piv_ok_639 (allBTree_node_hold c2c3_3_piv_ok_632 c2c3_3_sub_ok_96 c2c3_3_sub_ok_97) (allBTree_node_hold c2c3_3_piv_ok_645 c2c3_3_sub_ok_98 c2c3_3_sub_ok_99)) (allBTree_node_hold c2c3_3_piv_ok_665 (allBTree_node_hold c2c3_3_piv_ok_658 c2c3_3_sub_ok_100 c2c3_3_sub_ok_101) (allBTree_node_hold c2c3_3_piv_ok_671 c2c3_3_sub_ok_102 c2c3_3_sub_ok_103))) (allBTree_node_hold c2c3_3_piv_ok_704 (allBTree_node_hold c2c3_3_piv_ok_691 (allBTree_node_hold c2c3_3_piv_ok_684 c2c3_3_sub_ok_104 c2c3_3_sub_ok_105) (allBTree_node_hold c2c3_3_piv_ok_697 c2c3_3_sub_ok_106 c2c3_3_sub_ok_107)) (allBTree_node_hold c2c3_3_piv_ok_717 (allBTree_node_hold c2c3_3_piv_ok_710 c2c3_3_sub_ok_108 c2c3_3_sub_ok_109) (allBTree_node_hold c2c3_3_piv_ok_723 c2c3_3_sub_ok_110 c2c3_3_sub_ok_111)))) (allBTree_node_hold c2c3_3_piv_ok_782 (allBTree_node_hold c2c3_3_piv_ok_756 (allBTree_node_hold c2c3_3_piv_ok_743 (allBTree_node_hold c2c3_3_piv_ok_736 c2c3_3_sub_ok_112 c2c3_3_sub_ok_113) (allBTree_node_hold c2c3_3_piv_ok_749 c2c3_3_sub_ok_114 c2c3_3_sub_ok_115)) (allBTree_node_hold c2c3_3_piv_ok_769 (allBTree_node_hold c2c3_3_piv_ok_762 c2c3_3_sub_ok_116 c2c3_3_sub_ok_117) (allBTree_node_hold c2c3_3_piv_ok_775 c2c3_3_sub_ok_118 c2c3_3_sub_ok_119))) (allBTree_node_hold c2c3_3_piv_ok_808 (allBTree_node_hold c2c3_3_piv_ok_795 (allBTree_node_hold c2c3_3_piv_ok_788 c2c3_3_sub_ok_120 c2c3_3_sub_ok_121) (allBTree_node_hold c2c3_3_piv_ok_801 c2c3_3_sub_ok_122 c2c3_3_sub_ok_123)) (allBTree_node_hold c2c3_3_piv_ok_821 (allBTree_node_hold c2c3_3_piv_ok_814 c2c3_3_sub_ok_124 c2c3_3_sub_ok_125) (allBTree_node_hold c2c3_3_piv_ok_828 c2c3_3_sub_ok_126 c2c3_3_sub_ok_127))))))) (allBTree_node_hold c2c3_3_piv_ok_1253 (allBTree_node_hold c2c3_3_piv_ok_1044 (allBTree_node_hold c2c3_3_piv_ok_939 (allBTree_node_hold c2c3_3_piv_ok_887 (allBTree_node_hold c2c3_3_piv_ok_861 (allBTree_node_hold c2c3_3_piv_ok_848 (allBTree_node_hold c2c3_3_piv_ok_841 c2c3_3_sub_ok_128 c2c3_3_sub_ok_129) (allBTree_node_hold c2c3_3_piv_ok_854 c2c3_3_sub_ok_130 c2c3_3_sub_ok_131)) (allBTree_node_hold c2c3_3_piv_ok_874 (allBTree_node_hold c2c3_3_piv_ok_867 c2c3_3_sub_ok_132 c2c3_3_sub_ok_133) (allBTree_node_hold c2c3_3_piv_ok_880 c2c3_3_sub_ok_134 c2c3_3_sub_ok_135))) (allBTree_node_hold c2c3_3_piv_ok_913 (allBTree_node_hold c2c3_3_piv_ok_900 (allBTree_node_hold c2c3_3_piv_ok_893 c2c3_3_sub_ok_136 c2c3_3_sub_ok_137) (allBTree_node_hold c2c3_3_piv_ok_906 c2c3_3_sub_ok_138 c2c3_3_sub_ok_139)) (allBTree_node_hold c2c3_3_piv_ok_926 (allBTree_node_hold c2c3_3_piv_ok_919 c2c3_3_sub_ok_140 c2c3_3_sub_ok_141) (allBTree_node_hold c2c3_3_piv_ok_932 c2c3_3_sub_ok_142 c2c3_3_sub_ok_143)))) (allBTree_node_hold c2c3_3_piv_ok_991 (allBTree_node_hold c2c3_3_piv_ok_965 (allBTree_node_hold c2c3_3_piv_ok_952 (allBTree_node_hold c2c3_3_piv_ok_945 c2c3_3_sub_ok_144 c2c3_3_sub_ok_145) (allBTree_node_hold c2c3_3_piv_ok_958 c2c3_3_sub_ok_146 c2c3_3_sub_ok_147)) (allBTree_node_hold c2c3_3_piv_ok_978 (allBTree_node_hold c2c3_3_piv_ok_971 c2c3_3_sub_ok_148 c2c3_3_sub_ok_149) (allBTree_node_hold c2c3_3_piv_ok_984 c2c3_3_sub_ok_150 c2c3_3_sub_ok_151))) (allBTree_node_hold c2c3_3_piv_ok_1017 (allBTree_node_hold c2c3_3_piv_ok_1004 (allBTree_node_hold c2c3_3_piv_ok_997 c2c3_3_sub_ok_152 c2c3_3_sub_ok_153) (allBTree_node_hold c2c3_3_piv_ok_1010 c2c3_3_sub_ok_154 c2c3_3_sub_ok_155)) (allBTree_node_hold c2c3_3_piv_ok_1030 (allBTree_node_hold c2c3_3_piv_ok_1023 c2c3_3_sub_ok_156 c2c3_3_sub_ok_157) (allBTree_node_hold c2c3_3_piv_ok_1037 c2c3_3_sub_ok_158 c2c3_3_sub_ok_159))))) (allBTree_node_hold c2c3_3_piv_ok_1148 (allBTree_node_hold c2c3_3_piv_ok_1096 (allBTree_node_hold c2c3_3_piv_ok_1070 (allBTree_node_hold c2c3_3_piv_ok_1057 (allBTree_node_hold c2c3_3_piv_ok_1050 c2c3_3_sub_ok_160 c2c3_3_sub_ok_161) (allBTree_node_hold c2c3_3_piv_ok_1063 c2c3_3_sub_ok_162 c2c3_3_sub_ok_163)) (allBTree_node_hold c2c3_3_piv_ok_1083 (allBTree_node_hold c2c3_3_piv_ok_1076 c2c3_3_sub_ok_164 c2c3_3_sub_ok_165) (allBTree_node_hold c2c3_3_piv_ok_1089 c2c3_3_sub_ok_166 c2c3_3_sub_ok_167))) (allBTree_node_hold c2c3_3_piv_ok_1122 (allBTree_node_hold c2c3_3_piv_ok_1109 (allBTree_node_hold c2c3_3_piv_ok_1102 c2c3_3_sub_ok_168 c2c3_3_sub_ok_169) (allBTree_node_hold c2c3_3_piv_ok_1115 c2c3_3_sub_ok_170 c2c3_3_sub_ok_171)) (allBTree_node_hold c2c3_3_piv_ok_1135 (allBTree_node_hold c2c3_3_piv_ok_1128 c2c3_3_sub_ok_172 c2c3_3_sub_ok_173) (allBTree_node_hold c2c3_3_piv_ok_1141 c2c3_3_sub_ok_174 c2c3_3_sub_ok_175)))) (allBTree_node_hold c2c3_3_piv_ok_1200 (allBTree_node_hold c2c3_3_piv_ok_1174 (allBTree_node_hold c2c3_3_piv_ok_1161 (allBTree_node_hold c2c3_3_piv_ok_1154 c2c3_3_sub_ok_176 c2c3_3_sub_ok_177) (allBTree_node_hold c2c3_3_piv_ok_1167 c2c3_3_sub_ok_178 c2c3_3_sub_ok_179)) (allBTree_node_hold c2c3_3_piv_ok_1187 (allBTree_node_hold c2c3_3_piv_ok_1180 c2c3_3_sub_ok_180 c2c3_3_sub_ok_181) (allBTree_node_hold c2c3_3_piv_ok_1193 c2c3_3_sub_ok_182 c2c3_3_sub_ok_183))) (allBTree_node_hold c2c3_3_piv_ok_1226 (allBTree_node_hold c2c3_3_piv_ok_1213 (allBTree_node_hold c2c3_3_piv_ok_1206 c2c3_3_sub_ok_184 c2c3_3_sub_ok_185) (allBTree_node_hold c2c3_3_piv_ok_1219 c2c3_3_sub_ok_186 c2c3_3_sub_ok_187)) (allBTree_node_hold c2c3_3_piv_ok_1239 (allBTree_node_hold c2c3_3_piv_ok_1232 c2c3_3_sub_ok_188 c2c3_3_sub_ok_189) (allBTree_node_hold c2c3_3_piv_ok_1246 c2c3_3_sub_ok_190 c2c3_3_sub_ok_191)))))) (allBTree_node_hold c2c3_3_piv_ok_1462 (allBTree_node_hold c2c3_3_piv_ok_1357 (allBTree_node_hold c2c3_3_piv_ok_1305 (allBTree_node_hold c2c3_3_piv_ok_1279 (allBTree_node_hold c2c3_3_piv_ok_1266 (allBTree_node_hold c2c3_3_piv_ok_1259 c2c3_3_sub_ok_192 c2c3_3_sub_ok_193) (allBTree_node_hold c2c3_3_piv_ok_1272 c2c3_3_sub_ok_194 c2c3_3_sub_ok_195)) (allBTree_node_hold c2c3_3_piv_ok_1292 (allBTree_node_hold c2c3_3_piv_ok_1285 c2c3_3_sub_ok_196 c2c3_3_sub_ok_197) (allBTree_node_hold c2c3_3_piv_ok_1298 c2c3_3_sub_ok_198 c2c3_3_sub_ok_199))) (allBTree_node_hold c2c3_3_piv_ok_1331 (allBTree_node_hold c2c3_3_piv_ok_1318 (allBTree_node_hold c2c3_3_piv_ok_1311 c2c3_3_sub_ok_200 c2c3_3_sub_ok_201) (allBTree_node_hold c2c3_3_piv_ok_1324 c2c3_3_sub_ok_202 c2c3_3_sub_ok_203)) (allBTree_node_hold c2c3_3_piv_ok_1344 (allBTree_node_hold c2c3_3_piv_ok_1337 c2c3_3_sub_ok_204 c2c3_3_sub_ok_205) (allBTree_node_hold c2c3_3_piv_ok_1350 c2c3_3_sub_ok_206 c2c3_3_sub_ok_207)))) (allBTree_node_hold c2c3_3_piv_ok_1409 (allBTree_node_hold c2c3_3_piv_ok_1383 (allBTree_node_hold c2c3_3_piv_ok_1370 (allBTree_node_hold c2c3_3_piv_ok_1363 c2c3_3_sub_ok_208 c2c3_3_sub_ok_209) (allBTree_node_hold c2c3_3_piv_ok_1376 c2c3_3_sub_ok_210 c2c3_3_sub_ok_211)) (allBTree_node_hold c2c3_3_piv_ok_1396 (allBTree_node_hold c2c3_3_piv_ok_1389 c2c3_3_sub_ok_212 c2c3_3_sub_ok_213) (allBTree_node_hold c2c3_3_piv_ok_1402 c2c3_3_sub_ok_214 c2c3_3_sub_ok_215))) (allBTree_node_hold c2c3_3_piv_ok_1435 (allBTree_node_hold c2c3_3_piv_ok_1422 (allBTree_node_hold c2c3_3_piv_ok_1415 c2c3_3_sub_ok_216 c2c3_3_sub_ok_217) (allBTree_node_hold c2c3_3_piv_ok_1428 c2c3_3_sub_ok_218 c2c3_3_sub_ok_219)) (allBTree_node_hold c2c3_3_piv_ok_1448 (allBTree_node_hold c2c3_3_piv_ok_1441 c2c3_3_sub_ok_220 c2c3_3_sub_ok_221) (allBTree_node_hold c2c3_3_piv_ok_1455 c2c3_3_sub_ok_222 c2c3_3_sub_ok_223))))) (allBTree_node_hold c2c3_3_piv_ok_1566 (allBTree_node_hold c2c3_3_piv_ok_1514 (allBTree_node_hold c2c3_3_piv_ok_1488 (allBTree_node_hold c2c3_3_piv_ok_1475 (allBTree_node_hold c2c3_3_piv_ok_1468 c2c3_3_sub_ok_224 c2c3_3_sub_ok_225) (allBTree_node_hold c2c3_3_piv_ok_1481 c2c3_3_sub_ok_226 c2c3_3_sub_ok_227)) (allBTree_node_hold c2c3_3_piv_ok_1501 (allBTree_node_hold c2c3_3_piv_ok_1494 c2c3_3_sub_ok_228 c2c3_3_sub_ok_229) (allBTree_node_hold c2c3_3_piv_ok_1507 c2c3_3_sub_ok_230 c2c3_3_sub_ok_231))) (allBTree_node_hold c2c3_3_piv_ok_1540 (allBTree_node_hold c2c3_3_piv_ok_1527 (allBTree_node_hold c2c3_3_piv_ok_1520 c2c3_3_sub_ok_232 c2c3_3_sub_ok_233) (allBTree_node_hold c2c3_3_piv_ok_1533 c2c3_3_sub_ok_234 c2c3_3_sub_ok_235)) (allBTree_node_hold c2c3_3_piv_ok_1553 (allBTree_node_hold c2c3_3_piv_ok_1546 c2c3_3_sub_ok_236 c2c3_3_sub_ok_237) (allBTree_node_hold c2c3_3_piv_ok_1559 c2c3_3_sub_ok_238 c2c3_3_sub_ok_239)))) (allBTree_node_hold c2c3_3_piv_ok_1618 (allBTree_node_hold c2c3_3_piv_ok_1592 (allBTree_node_hold c2c3_3_piv_ok_1579 (allBTree_node_hold c2c3_3_piv_ok_1572 c2c3_3_sub_ok_240 c2c3_3_sub_ok_241) (allBTree_node_hold c2c3_3_piv_ok_1585 c2c3_3_sub_ok_242 c2c3_3_sub_ok_243)) (allBTree_node_hold c2c3_3_piv_ok_1605 (allBTree_node_hold c2c3_3_piv_ok_1598 c2c3_3_sub_ok_244 c2c3_3_sub_ok_245) (allBTree_node_hold c2c3_3_piv_ok_1611 c2c3_3_sub_ok_246 c2c3_3_sub_ok_247))) (allBTree_node_hold c2c3_3_piv_ok_1644 (allBTree_node_hold c2c3_3_piv_ok_1631 (allBTree_node_hold c2c3_3_piv_ok_1624 c2c3_3_sub_ok_248 c2c3_3_sub_ok_249) (allBTree_node_hold c2c3_3_piv_ok_1637 c2c3_3_sub_ok_250 c2c3_3_sub_ok_251)) (allBTree_node_hold c2c3_3_piv_ok_1657 (allBTree_node_hold c2c3_3_piv_ok_1650 c2c3_3_sub_ok_252 c2c3_3_sub_ok_253) (allBTree_node_hold c2c3_3_piv_ok_1664 c2c3_3_sub_ok_254 c2c3_3_sub_ok_255))))))))

theorem c2c3_3_tree_ok : allBTree c2c3_3_checkP c2c3_3_tree = true :=
  holdTrue_elim c2c3_3_tree_hold

private theorem c2c3_3_stageP_00_hold : HoldTrue (c2c3_pairInTree c2c3_3_tree c2c3_3_ms0 c2c3_3_ms0) := .mk rfl
private theorem c2c3_3_stageP_10_hold : HoldTrue (c2c3_pairInTree c2c3_3_tree c2c3_3_mc1 c2c3_3_ms0) := .mk rfl
private theorem c2c3_3_stageP_20_hold : HoldTrue (c2c3_pairInTree c2c3_3_tree c2c3_3_mc2 c2c3_3_ms0) := .mk rfl
private theorem c2c3_3_stageP_12_hold : HoldTrue (c2c3_pairInTree c2c3_3_tree c2c3_3_mc1 c2c3_3_mc2) := .mk rfl
private theorem c2c3_3_stageP_21_hold : HoldTrue (c2c3_pairInTree c2c3_3_tree c2c3_3_mc2 c2c3_3_mc1) := .mk rfl

theorem c2c3_3_master_spec {V W U C₁ C₂ : List SylC}
    (hV : V ∈ allAltWordsCFast 3)
    (hW : W ∈ allAltWordsCFast 3)
    (hU : U ∈ allAltWordsCFast 3)
    (hCoats : (C₁ = [] ∧ C₂ = []) ∨ (C₁ = [.c1] ∧ C₂ = []) ∨ (C₁ = [.c2] ∧ C₂ = []) ∨
              (C₁ = [.c1] ∧ C₂ = [.c2]) ∨ (C₁ = [.c2] ∧ C₂ = [.c1])) :
    let F₁ := redCFast (C₁ ++ V ++ revInvCFast C₁)
    let F₂ := redCFast (C₂ ++ W ++ revInvCFast C₂)
    let F₃ := redCFast ([] ++ U ++ revInvCFast [])
    okFinalC2C3_3 (cycRedSylCFast (redCFast (redCFast (F₁ ++ F₂) ++ F₃))) = true := by
  intro F₁ F₂ F₃
  have hV' : V ∈ c2c3_3_alts := memList_mem eqWordC_sound (allList_mem (fun X => memList eqWordC X c2c3_3_alts) (holdTrue_elim c2c3_3_alts_cov_hold) hV)
  have hW' : W ∈ c2c3_3_alts := memList_mem eqWordC_sound (allList_mem (fun X => memList eqWordC X c2c3_3_alts) (holdTrue_elim c2c3_3_alts_cov_hold) hW)
  have hU' : U ∈ c2c3_3_alts := memList_mem eqWordC_sound (allList_mem (fun X => memList eqWordC X c2c3_3_alts) (holdTrue_elim c2c3_3_alts_cov_hold) hU)
  have hF₃b := allList_mem _ (holdTrue_elim c2c3_3_stageM0_hold) hU'; rw [strictRedConjC_eq] at hF₃b
  have hF₃m : F₃ ∈ c2c3_3_ms0 := memList_mem eqWordC_sound hF₃b
  rcases hCoats with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hF₁b := allList_mem _ (holdTrue_elim c2c3_3_stageM0_hold) hV'; rw [strictRedConjC_eq] at hF₁b
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_3_stageM0_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    exact c2c3_pair_sound okFinalC2C3_3Fast_eq c2c3_3_ms0 c2c3_3_tree_ok (holdTrue_elim c2c3_3_stageP_00_hold)
      (holdTrue_elim c2c3_3_ms0_props_hold) (holdTrue_elim c2c3_3_ms0_props_hold)
      (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁b := allList_mem _ (holdTrue_elim c2c3_3_stageMc1_hold) hV'; rw [strictRedConjC_eq] at hF₁b
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_3_stageM0_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    exact c2c3_pair_sound okFinalC2C3_3Fast_eq c2c3_3_ms0 c2c3_3_tree_ok (holdTrue_elim c2c3_3_stageP_10_hold)
      (holdTrue_elim c2c3_3_ms0_props_hold) (holdTrue_elim c2c3_3_ms0_props_hold)
      (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁b := allList_mem _ (holdTrue_elim c2c3_3_stageMc2_hold) hV'; rw [strictRedConjC_eq] at hF₁b
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_3_stageM0_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    exact c2c3_pair_sound okFinalC2C3_3Fast_eq c2c3_3_ms0 c2c3_3_tree_ok (holdTrue_elim c2c3_3_stageP_20_hold)
      (holdTrue_elim c2c3_3_ms0_props_hold) (holdTrue_elim c2c3_3_ms0_props_hold)
      (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁b := allList_mem _ (holdTrue_elim c2c3_3_stageMc1_hold) hV'; rw [strictRedConjC_eq] at hF₁b
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_3_stageMc2_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    exact c2c3_pair_sound okFinalC2C3_3Fast_eq c2c3_3_ms0 c2c3_3_tree_ok (holdTrue_elim c2c3_3_stageP_12_hold)
      (holdTrue_elim c2c3_3_mc2_props_hold) (holdTrue_elim c2c3_3_ms0_props_hold)
      (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁b := allList_mem _ (holdTrue_elim c2c3_3_stageMc2_hold) hV'; rw [strictRedConjC_eq] at hF₁b
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_3_stageMc1_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    exact c2c3_pair_sound okFinalC2C3_3Fast_eq c2c3_3_ms0 c2c3_3_tree_ok (holdTrue_elim c2c3_3_stageP_21_hold)
      (holdTrue_elim c2c3_3_mc1_props_hold) (holdTrue_elim c2c3_3_ms0_props_hold)
      (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m

end Dec01.AK3FourMulFiniteChecks
