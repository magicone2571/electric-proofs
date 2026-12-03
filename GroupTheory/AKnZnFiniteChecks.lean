/-! Finite syllable checks for the bridge induction. -/

namespace AKnZnFiniteChecks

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

def all12 (f : Nat → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4 && f 5 &&
  f 6 && f 7 && f 8 && f 9 && f 10 && f 11

inductive Exp8
  | m4 | m3 | m2 | m1 | p1 | p2 | p3 | p4

def Exp8.neg : Exp8 → Exp8
  | .m4 => .p4 | .m3 => .p3 | .m2 => .p2 | .m1 => .p1
  | .p1 => .m1 | .p2 => .m2 | .p3 => .m3 | .p4 => .m4

def Exp8.toBias : Exp8 → Nat
  | .m4 => 0 | .m3 => 1 | .m2 => 2 | .m1 => 3
  | .p1 => 5 | .p2 => 6 | .p3 => 7 | .p4 => 8

def Exp8.toInt : Exp8 → Int
  | .m4 => -4 | .m3 => -3 | .m2 => -2 | .m1 => -1
  | .p1 => 1  | .p2 => 2  | .p3 => 3  | .p4 => 4

inductive Add8Res
  | zero
  | ok (e : Exp8)
  | overflow

def fromBiasSum : Nat → Add8Res
  | 4 => .ok .m4 | 5 => .ok .m3 | 6 => .ok .m2 | 7 => .ok .m1
  | 8 => .zero
  | 9 => .ok .p1 | 10 => .ok .p2 | 11 => .ok .p3 | 12 => .ok .p4
  | _ => .overflow

def addExp8 (e₁ e₂ : Exp8) : Add8Res :=
  fromBiasSum (Nat.add e₁.toBias e₂.toBias)

abbrev Syl8 := Bool × Exp8

def bEq : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

theorem bEq_eq_true (a b : Bool) : bEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem bEq_eq_false (a b : Bool) : bEq a b = false ↔ a ≠ b := by
  cases a <;> cases b <;> decide

def actSyl8 (s : Syl8) : List Syl8 → Option (List Syl8)
  | [] => some [s]
  | h :: t =>
      match bEq s.1 h.1 with
      | true =>
          match addExp8 s.2 h.2 with
          | .zero => some t
          | .ok e => some ((s.1, e) :: t)
          | .overflow => none
      | false =>
          some (s :: h :: t)

def redList8 : List Syl8 → Option (List Syl8)
  | [] => some []
  | s :: tl =>
      match redList8 tl with
      | none => none
      | some R => actSyl8 s R

def cycRed8Aux : Nat → List Syl8 → Option (List Syl8)
  | 0, L => some L
  | Nat.succ _, [] => some []
  | Nat.succ _, [s] => some [s]
  | Nat.succ fuel, s₁ :: s₂ :: tl =>
      match lastElem s₂ tl with
      | (b₂, e₂) =>
          match bEq s₁.1 b₂ with
          | true =>
              match addExp8 e₂ s₁.2 with
              | .zero => cycRed8Aux fuel (initList s₂ tl)
              | .ok e => cycRed8Aux fuel ((s₁.1, e) :: initList s₂ tl)
              | .overflow => none
          | false =>
              some (s₁ :: s₂ :: tl)

def badSyl8 : Syl8 → Bool
  | (false, .p1) => false
  | (false, _)   => true
  | (true, .m1)  => false
  | (true, .m2)  => false
  | (true, _)    => true

def okFinal8 : List Syl8 → Bool
  | [] => true
  | C  => C.any badSyl8

def rotR8 : Nat → List Syl8
  | 0  => [(true, .m1), (false, .m1), (true, .m1), (false, .p1), (true, .p1), (false, .p1)]
  | 1  => [(false, .m1), (true, .m1), (false, .p1), (true, .p1), (false, .p1), (true, .m1)]
  | 2  => [(true, .m1), (false, .p1), (true, .p1), (false, .p1), (true, .m1), (false, .m1)]
  | 3  => [(false, .p1), (true, .p1), (false, .p1), (true, .m1), (false, .m1), (true, .m1)]
  | 4  => [(true, .p1), (false, .p1), (true, .m1), (false, .m1), (true, .m1), (false, .p1)]
  | 5  => [(false, .p1), (true, .m1), (false, .m1), (true, .m1), (false, .p1), (true, .p1)]
  | 6  => [(false, .m1), (true, .m1), (false, .m1), (true, .p1), (false, .p1), (true, .p1)]
  | 7  => [(true, .m1), (false, .m1), (true, .p1), (false, .p1), (true, .p1), (false, .m1)]
  | 8  => [(false, .m1), (true, .p1), (false, .p1), (true, .p1), (false, .m1), (true, .m1)]
  | 9  => [(true, .p1), (false, .p1), (true, .p1), (false, .m1), (true, .m1), (false, .m1)]
  | 10 => [(false, .p1), (true, .p1), (false, .m1), (true, .m1), (false, .m1), (true, .p1)]
  | 11 => [(true, .p1), (false, .m1), (true, .m1), (false, .m1), (true, .p1), (false, .p1)]
  | _  => []

def shortBridges8 : List (List Syl8) :=
  [[], [(false, .p1)], [(false, .m1)], [(false, .p2)], [(false, .m2)],
   [(true, .p1)], [(true, .m1)], [(true, .p2)], [(true, .m2)]]

def revInv8 (L : List Syl8) : List Syl8 :=
  (L.map (fun s => (s.1, s.2.neg))).reverse

def checkOne8 (i j : Nat) (M : List Syl8) : Bool :=
  match redList8 (List.append (List.append (List.append (rotR8 i) M) (rotR8 j)) (revInv8 M)) with
  | none => false
  | some R =>
      match cycRed8Aux R.length R with
      | none => false
      | some C => okFinal8 C

def checkShort8 : Bool :=
  all12 (fun i => all12 (fun j => shortBridges8.all (checkOne8 i j)))

theorem checkShort8_true : checkShort8 = true := rfl

-- Finite `ℤ_n * ℤ_{n+1}` short-bridge tables for `n = 3, 4, 5`

def modLimFast (n : Nat) : Bool → Nat
  | true  => Nat.succ n
  | false => n

def actSylFast (n : Nat) (s : Bool × Nat) : List (Bool × Nat) → List (Bool × Nat)
  | [] => [s]
  | h :: t =>
      match bEq s.1 h.1 with
      | true =>
          match Nat.mod (Nat.add s.2 h.2) (modLimFast n s.1) with
          | 0 => t
          | sum => (s.1, sum) :: t
      | false => s :: h :: t

def redListFast (n : Nat) : List (Bool × Nat) → Option (List (Bool × Nat))
  | [] => some []
  | s :: tl =>
      match redListFast n tl with
      | none => none
      | some R => some (actSylFast n s R)

def cycStepFast (n : Nat) : List (Bool × Nat) → Option (List (Bool × Nat))
  | [] => none
  | [_] => none
  | s₁ :: s₂ :: tl =>
      let last := lastElem s₂ tl
      match bEq s₁.1 last.1 with
      | true =>
          match Nat.mod (Nat.add last.2 s₁.2) (modLimFast n s₁.1) with
          | 0 => some (initList s₂ tl)
          | sum => some ((s₁.1, sum) :: initList s₂ tl)
      | false => none

def cycRedFastAux (n : Nat) : Nat → List (Bool × Nat) → List (Bool × Nat)
  | 0, L => L
  | Nat.succ fuel, L =>
      match cycStepFast n L with
      | none => L
      | some Lnext => cycRedFastAux n fuel Lnext

def badSylFast (n : Nat) : Bool × Nat → Bool
  | (true, e)  => !(Nat.beq e n || Nat.beq e (Nat.sub n 1))
  | (false, e) => !(Nat.beq e 1)

def okFinalFast (n : Nat) : List (Bool × Nat) → Bool
  | [] => true
  | C  => C.any (badSylFast n)

def rotRFast (n : Nat) : Nat → List (Bool × Nat)
  | 0  => [(true, n), (false, Nat.sub n 1), (true, n), (false, 1), (true, 1), (false, 1)]
  | 1  => [(false, Nat.sub n 1), (true, n), (false, 1), (true, 1), (false, 1), (true, n)]
  | 2  => [(true, n), (false, 1), (true, 1), (false, 1), (true, n), (false, Nat.sub n 1)]
  | 3  => [(false, 1), (true, 1), (false, 1), (true, n), (false, Nat.sub n 1), (true, n)]
  | 4  => [(true, 1), (false, 1), (true, n), (false, Nat.sub n 1), (true, n), (false, 1)]
  | 5  => [(false, 1), (true, n), (false, Nat.sub n 1), (true, n), (false, 1), (true, 1)]
  | 6  => [(false, Nat.sub n 1), (true, n), (false, Nat.sub n 1), (true, 1), (false, 1), (true, 1)]
  | 7  => [(true, n), (false, Nat.sub n 1), (true, 1), (false, 1), (true, 1), (false, Nat.sub n 1)]
  | 8  => [(false, Nat.sub n 1), (true, 1), (false, 1), (true, 1), (false, Nat.sub n 1), (true, n)]
  | 9  => [(true, 1), (false, 1), (true, 1), (false, Nat.sub n 1), (true, n), (false, Nat.sub n 1)]
  | 10 => [(false, 1), (true, 1), (false, Nat.sub n 1), (true, n), (false, Nat.sub n 1), (true, 1)]
  | 11 => [(true, 1), (false, Nat.sub n 1), (true, n), (false, Nat.sub n 1), (true, 1), (false, 1)]
  | _  => []

def shortBridgesFast (n : Nat) : List (List (Bool × Nat)) :=
  [[], [(false, 1)], [(false, Nat.sub n 1)], [(false, 2)], [(false, Nat.sub n 2)],
   [(true, 1)], [(true, n)], [(true, 2)], [(true, Nat.sub n 1)]]

def revInvFast (n : Nat) (L : List (Bool × Nat)) : List (Bool × Nat) :=
  (L.map (fun s => (s.1, Nat.sub (modLimFast n s.1) s.2))).reverse

def runOneFast (n i j : Nat) (M : List (Bool × Nat)) : Bool :=
  match redListFast n (List.append (List.append (List.append (rotRFast n i) M) (rotRFast n j))
      (revInvFast n M)) with
  | none => false
  | some R => okFinalFast n (cycRedFastAux n R.length R)

def checkShortFast (n : Nat) : Bool :=
  all12 (fun i => all12 (fun j => (shortBridgesFast n).all (runOneFast n i j)))

theorem checkShortFast_3 : checkShortFast 3 = true := rfl
theorem checkShortFast_4 : checkShortFast 4 = true := rfl
theorem checkShortFast_5 : checkShortFast 5 = true := rfl

end AKnZnFiniteChecks
