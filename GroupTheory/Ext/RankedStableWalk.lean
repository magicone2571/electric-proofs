import FibonacciBound

/-! Stable moves with a bound on rank and their encoding in the rank-eight move set. -/
namespace Ext.RankedStableWalk
open AC Bluepug Function FibonacciBound

inductive SLStableStep : Presentation → Presentation → Prop where
  | inv {n : ℕ} (R : Relators n) (i : Fin n) :
      SLStableStep ⟨n, R⟩ ⟨n, update R i (R i)⁻¹⟩
  | mulPos {n : ℕ} (R : Relators n) (i j : Fin n) (hne : i ≠ j) :
      SLStableStep ⟨n, R⟩ ⟨n, update R i (R i * R j)⟩
  | mulInv {n : ℕ} (R : Relators n) (i j : Fin n) (hne : i ≠ j) :
      SLStableStep ⟨n, R⟩ ⟨n, update R i (R i * (R j)⁻¹)⟩
  | conjPos {n : ℕ} (R : Relators n) (i g : Fin n) :
      SLStableStep ⟨n, R⟩ ⟨n, update R i (FreeGroup.of g * R i * (FreeGroup.of g)⁻¹)⟩
  | conjNeg {n : ℕ} (R : Relators n) (i g : Fin n) :
      SLStableStep ⟨n, R⟩ ⟨n, update R i ((FreeGroup.of g)⁻¹ * R i * FreeGroup.of g)⟩
  | stabLast {n : ℕ} (R : Relators n) :
      SLStableStep ⟨n, R⟩ ⟨n + 1, AC.stabilize R (Fin.last n) (Fin.last n)⟩
  | destab {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
      SLStableStep ⟨n + 1, AC.stabilize R g i⟩ ⟨n, R⟩

inductive SLStableWalkRanked : ℕ → ℕ → Presentation → Presentation → Prop where
  | nil {maxRank : ℕ} {P : Presentation} (hp : P.1 ≤ maxRank) :
      SLStableWalkRanked 0 maxRank P P
  | cons {k maxRank : ℕ} {A B C : Presentation}
      (ha : A.1 ≤ maxRank) (hs : SLStableStep A B)
      (hw : SLStableWalkRanked k maxRank B C) :
      SLStableWalkRanked (k + 1) maxRank A C

theorem slWalk_append {k1 k2 maxRank : ℕ} {A B C : Presentation}
    (h1 : SLStableWalkRanked k1 maxRank A B)
    (h2 : SLStableWalkRanked k2 maxRank B C) :
    SLStableWalkRanked (k1 + k2) maxRank A C := by
  induction h1 with
  | nil _ => simpa using h2
  | cons ha hs _ ih =>
    rw [Nat.add_right_comm]
    exact .cons ha hs (ih h2)

theorem slWalk_mono_rank {k r1 r2 : ℕ} {A B : Presentation} (hle : r1 ≤ r2)
    (hw : SLStableWalkRanked k r1 A B) :
    SLStableWalkRanked k r2 A B := by
  induction hw with
  | nil hp => exact .nil (le_trans hp hle)
  | cons ha hs _ ih => exact .cons (le_trans ha hle) hs (ih hle)

private def isSacInv (i : ℕ) : FibonacciBound.RawSacOp → Bool
  | .inv i' => i == i'
  | _ => false

private def isSacMul (i j : ℕ) (b : Bool) : FibonacciBound.RawSacOp → Bool
  | .mul i' j' b' => i == i' && j == j' && b == b'
  | _ => false

private def isSacConj (i g : ℕ) (b : Bool) : FibonacciBound.RawSacOp → Bool
  | .conj i' g' b' => i == i' && g == g' && b == b'
  | _ => false

private def invCode (i : ℕ) : ℕ :=
  if i < 2 then i else 21 + i

private def mulCode (i j : ℕ) (b : Bool) : ℕ :=
  let bi := if b then 1 else 0
  if i = 0 then (if j = 1 then 2 + bi else 29 + 2 * (j - 2) + bi)
  else if i = 1 then (if j = 0 then 4 + bi else 41 + 2 * (j - 2) + bi)
  else 53 + 14 * (i - 2) + 2 * (if j < i then j else j - 1) + bi

private def conjCode (i g : ℕ) (b : Bool) : ℕ :=
  let bi := if b then 0 else 1
  if i < 2 then
    (if g < 2 then 6 + 4 * i + 2 * g + bi else 137 + 12 * i + 2 * (g - 2) + bi)
  else 161 + 16 * (i - 2) + 2 * g + bi

private theorem inv_sacOp_exists (i : Fin 8) :
    ∃ m : ℕ, m < 257 ∧ FibonacciBound.decodeRawSacOp m = .inv i.val := by
  have h : ∀ i : Fin 8, invCode i.val < 257 ∧ isSacInv i.val (FibonacciBound.decodeRawSacOp (invCode i.val)) = true := by
    decide
  refine ⟨invCode i.val, (h i).1, ?_⟩
  have hp := (h i).2
  cases hdec : FibonacciBound.decodeRawSacOp (invCode i.val) <;> simp [isSacInv, hdec] at hp
  subst hp; rfl

private theorem mul_sacOp_exists (i j : Fin 8) (b : Bool) (hne : i ≠ j) :
    ∃ m : ℕ, m < 257 ∧ FibonacciBound.decodeRawSacOp m = .mul i.val j.val b := by
  have h : ∀ (i j : Fin 8) (b : Bool), i ≠ j →
      mulCode i.val j.val b < 257 ∧ isSacMul i.val j.val b (FibonacciBound.decodeRawSacOp (mulCode i.val j.val b)) = true := by
    decide
  refine ⟨mulCode i.val j.val b, (h i j b hne).1, ?_⟩
  have hp := (h i j b hne).2
  cases hdec : FibonacciBound.decodeRawSacOp (mulCode i.val j.val b) <;> simp [isSacMul, hdec] at hp
  rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

private theorem conj_sacOp_exists (i g : Fin 8) (b : Bool) :
    ∃ m : ℕ, m < 257 ∧ FibonacciBound.decodeRawSacOp m = .conj i.val g.val b := by
  have h : ∀ (i g : Fin 8) (b : Bool),
      conjCode i.val g.val b < 257 ∧ isSacConj i.val g.val b (FibonacciBound.decodeRawSacOp (conjCode i.val g.val b)) = true := by
    decide
  refine ⟨conjCode i.val g.val b, (h i g b).1, ?_⟩
  have hp := (h i g b).2
  cases hdec : FibonacciBound.decodeRawSacOp (conjCode i.val g.val b) <;> simp [isSacConj, hdec] at hp
  rcases hp with ⟨⟨rfl, rfl⟩, rfl⟩; rfl

theorem sacStep_of_slStep_le8 {A B : Presentation} (hA : A.1 ≤ 8) (hB : B.1 ≤ 8)
    (hs : SLStableStep A B) : ∃ m : ℕ, SacStep m A B := by
  cases hs with
  | inv R i =>
    have hi8 : i.val < 8 := lt_of_lt_of_le i.isLt hA
    obtain ⟨m, hm, hd⟩ := inv_sacOp_exists ⟨i.val, hi8⟩
    exact ⟨m, .inv hm hd i.isLt R⟩
  | mulPos R i j hij =>
    have hi8 : i.val < 8 := lt_of_lt_of_le i.isLt hA
    have hj8 : j.val < 8 := lt_of_lt_of_le j.isLt hA
    have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hne : (⟨i.val, hi8⟩ : Fin 8) ≠ ⟨j.val, hj8⟩ := fun h => hval (congrArg (Fin.val : Fin 8 → ℕ) h)
    obtain ⟨m, hm, hd⟩ := mul_sacOp_exists ⟨i.val, hi8⟩ ⟨j.val, hj8⟩ false hne
    exact ⟨m, .mulPos hm hd i.isLt j.isLt hval R⟩
  | mulInv R i j hij =>
    have hi8 : i.val < 8 := lt_of_lt_of_le i.isLt hA
    have hj8 : j.val < 8 := lt_of_lt_of_le j.isLt hA
    have hval : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have hne : (⟨i.val, hi8⟩ : Fin 8) ≠ ⟨j.val, hj8⟩ := fun h => hval (congrArg (Fin.val : Fin 8 → ℕ) h)
    obtain ⟨m, hm, hd⟩ := mul_sacOp_exists ⟨i.val, hi8⟩ ⟨j.val, hj8⟩ true hne
    exact ⟨m, .mulInv hm hd i.isLt j.isLt hval R⟩
  | conjPos R i g =>
    have hi8 : i.val < 8 := lt_of_lt_of_le i.isLt hA
    have hg8 : g.val < 8 := lt_of_lt_of_le g.isLt hA
    obtain ⟨m, hm, hd⟩ := conj_sacOp_exists ⟨i.val, hi8⟩ ⟨g.val, hg8⟩ true
    exact ⟨m, .conjPos hm hd i.isLt g.isLt R⟩
  | conjNeg R i g =>
    have hi8 : i.val < 8 := lt_of_lt_of_le i.isLt hA
    have hg8 : g.val < 8 := lt_of_lt_of_le g.isLt hA
    obtain ⟨m, hm, hd⟩ := conj_sacOp_exists ⟨i.val, hi8⟩ ⟨g.val, hg8⟩ false
    refine ⟨m, ?_⟩
    have hstep := SacStep.conjNeg hm hd i.isLt g.isLt R
    simpa [inv_inv] using hstep
  | stabLast R =>
    have hn8 : _ < 8 := Nat.lt_of_add_one_le hB
    exact ⟨14, .stab hn8 R⟩
  | destab R g i =>
    exact ⟨15 + i.val, .destab R g i⟩

private theorem slWalk_left_le {k maxRank : ℕ} {A B : Presentation}
    (hw : SLStableWalkRanked k maxRank A B) : A.1 ≤ maxRank := by
  cases hw with
  | nil h => exact h
  | cons h _ _ => exact h

theorem sacWalk_of_slWalk_le8 {k maxRank : ℕ} (hr : maxRank ≤ 8) {A B : Presentation}
    (hw : SLStableWalkRanked k maxRank A B) :
    ∃ ms : List ℕ, ms.length = k ∧ SacWalk ms A B := by
  induction hw with
  | nil _ => exact ⟨[], rfl, .nil _⟩
  | cons ha hs hw ih =>
    have hB := slWalk_left_le hw
    obtain ⟨m, hm⟩ := sacStep_of_slStep_le8 (le_trans ha hr) (le_trans hB hr) hs
    obtain ⟨ms, hlen, hwalk⟩ := ih hr
    exact ⟨m :: ms, by simp [hlen], .cons hm hwalk⟩

end Ext.RankedStableWalk
