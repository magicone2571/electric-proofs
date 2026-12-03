import Bluepug.Moves
import Bluepug.Invariant
import Mathlib.Data.Nat.Fib.Basic

/-! Multiplication counts for plain and signed stable moves. -/
namespace FibonacciBound

open AC Bluepug Function Matrix

@[simp] theorem expSum_one {n : ℕ} (k : Fin n) : expSum k (1 : Word n) = 0 := by
  simp [expSum]

theorem expSum_map_succAbove_self {n : ℕ} (g : Fin (n + 1)) (w : Word n) :
    expSum g (FreeGroup.map g.succAbove w) = 0 := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro x; simp [Fin.succAbove_ne]
  · intro x _; simp [Fin.succAbove_ne]
  · intro x y ihx ihy; simp [ihx, ihy]

theorem expSum_map_succAbove_other {n : ℕ} (g : Fin (n + 1)) (c : Fin n) (w : Word n) :
    expSum (g.succAbove c) (FreeGroup.map g.succAbove w) = expSum c w := by
  refine FreeGroup.induction_on w ?_ ?_ ?_ ?_
  · simp
  · intro x; simp [(Fin.succAbove_right_injective).eq_iff]
  · intro x _; simp [(Fin.succAbove_right_injective).eq_iff]
  · intro x y ihx ihy; simp [ihx, ihy]

theorem expMatrix_stabilize_col_self {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
    expMatrix (AC.stabilize R g i) i g = 1 ∧
    ∀ r : Fin n, expMatrix (AC.stabilize R g i) (i.succAbove r) g = 0 := by
  constructor
  · simp [expMatrix, AC.stabilize]
  · intro r
    simp [expMatrix, AC.stabilize, expSum_map_succAbove_self]

theorem expMatrix_stabilize_submatrix {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
    (expMatrix (AC.stabilize R g i)).submatrix i.succAbove g.succAbove = expMatrix R := by
  ext r c
  simp [expMatrix, AC.stabilize, expSum_map_succAbove_other]

inductive StableTag where
  | inv | mul | conj | stab | destab
  deriving DecidableEq

inductive TaggedStableStep : StableTag → Presentation → Presentation → Prop
  | inv {n : ℕ} (R : Relators n) (i : Fin n) :
      TaggedStableStep .inv ⟨n, R⟩ ⟨n, update R i (R i)⁻¹⟩
  | mul {n : ℕ} (R : Relators n) (i j : Fin n) (h : i ≠ j) :
      TaggedStableStep .mul ⟨n, R⟩ ⟨n, update R i (R i * R j)⟩
  | conj {n : ℕ} (R : Relators n) (i : Fin n) (w : Word n) :
      TaggedStableStep .conj ⟨n, R⟩ ⟨n, update R i (w * R i * w⁻¹)⟩
  | stab {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
      TaggedStableStep .stab ⟨n, R⟩ ⟨n + 1, AC.stabilize R g i⟩
  | destab {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
      TaggedStableStep .destab ⟨n + 1, AC.stabilize R g i⟩ ⟨n, R⟩

inductive TaggedStableWalk : List StableTag → Presentation → Presentation → Prop
  | nil (P : Presentation) : TaggedStableWalk [] P P
  | cons {t : StableTag} {ts : List StableTag} {P Q R : Presentation}
      (hs : TaggedStableStep t P Q) (hw : TaggedStableWalk ts Q R) :
      TaggedStableWalk (t :: ts) P R

def ColFib (m : ℕ) {n : ℕ} (c : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, (c i).natAbs ≤ Nat.fib (m + 1)) ∧
  (∀ i j : Fin n, i ≠ j → (c i).natAbs + (c j).natAbs ≤ Nat.fib (m + 2))

def PresFib (m : ℕ) (P : Presentation) : Prop :=
  ∀ k : Fin P.1, ColFib m (fun i => expMatrix P.2 i k)

theorem fib_pos_succ (m : ℕ) : 1 ≤ Nat.fib (m + 1) :=
  Nat.fib_pos.mpr (by omega)

theorem fib_succ_le_succ_succ (m : ℕ) : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := by
  cases m with
  | zero => decide
  | succ m =>
    have := @Nat.fib_add_two (m + 1)
    omega

theorem presFib_zero_empty (E : Relators 0) : PresFib 0 ⟨0, E⟩ :=
  fun k => Fin.elim0 k

theorem presFib_zero_standard (n : ℕ) : PresFib 0 ⟨n, standard n⟩ := by
  intro k
  dsimp only
  have hf1 : Nat.fib 1 = 1 := rfl
  have hf2 : Nat.fib 2 = 1 := rfl
  rw [ColFib, hf1, hf2]
  constructor
  · intro i
    rw [expMatrix_standard, Matrix.one_apply]
    split_ifs <;> simp
  · intro i j hij
    rw [expMatrix_standard, Matrix.one_apply, Matrix.one_apply]
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := hij.symm
      simp [hjk]
    · simp only [hik, ↓reduceIte]
      split_ifs <;> simp

theorem presFib_pullback_step {t : StableTag} {P Q : Presentation} {m : ℕ}
    (hs : TaggedStableStep t P Q) (hQ : PresFib m Q) :
    PresFib (if t = .mul then m + 1 else m) P := by
  cases hs with
  | inv R r =>
    simp only [show (StableTag.inv = .mul) ↔ False by decide, ↓reduceIte]
    intro k
    obtain ⟨h1, h2⟩ := hQ k
    dsimp only at h1 h2 ⊢
    constructor
    · intro i
      dsimp only
      have := h1 i
      rw [expMatrix_inv] at this
      by_cases hir : i = r
      · rw [hir] at this ⊢; simpa using this
      · simpa [updateRow_ne hir] using this
    · intro i j hij
      dsimp only
      have := h2 i j hij
      rw [expMatrix_inv] at this
      by_cases hir : i = r
      · rw [hir] at this hij ⊢
        have hjr : j ≠ r := hij.symm
        simpa [updateRow_ne hjr] using this
      · by_cases hjr : j = r
        · rw [hjr] at this ⊢; simpa [updateRow_ne hir] using this
        · simpa [updateRow_ne hir, updateRow_ne hjr] using this
  | conj R r w =>
    simp only [show (StableTag.conj = .mul) ↔ False by decide, ↓reduceIte]
    intro k
    obtain ⟨h1, h2⟩ := hQ k
    dsimp only at h1 h2 ⊢
    simpa [ColFib, expMatrix_conj] using And.intro h1 h2
  | mul R r d hrd =>
    simp only [↓reduceIte]
    intro k
    obtain ⟨h1, h2⟩ := hQ k
    dsimp only at h1 h2 ⊢
    have hfib3 : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
    have hfib_le : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := fib_succ_le_succ_succ m
    have hSr_Sd : (expMatrix (update R r (R r * R d)) r k).natAbs +
        (expMatrix (update R r (R r * R d)) d k).natAbs ≤ Nat.fib (m + 2) := h2 r d hrd
    have hRd_eq : expMatrix (update R r (R r * R d)) d k = expMatrix R d k := by
      rw [expMatrix_mulRight, updateRow_ne hrd.symm]
    have hSr_eq : expMatrix (update R r (R r * R d)) r k = expMatrix R r k + expMatrix R d k := by
      rw [expMatrix_mulRight]; simp
    have hRr_sub : (expMatrix R r k).natAbs ≤
        (expMatrix (update R r (R r * R d)) r k).natAbs +
        (expMatrix (update R r (R r * R d)) d k).natAbs := by
      rw [hRd_eq]
      have : expMatrix R r k = expMatrix (update R r (R r * R d)) r k - expMatrix R d k := by omega
      omega
    constructor
    · intro i
      dsimp only
      rw [show m + 1 + 1 = m + 2 by omega]
      by_cases hir : i = r
      · rw [hir]; omega
      · have hi_eq : expMatrix (update R r (R r * R d)) i k = expMatrix R i k := by
          rw [expMatrix_mulRight, updateRow_ne hir]
        have hi1 := h1 i
        rw [hi_eq] at hi1
        omega
    · intro i j hij
      dsimp only
      rw [show m + 1 + 2 = m + 3 by omega, hfib3]
      by_cases hir : i = r
      · rw [hir] at hij ⊢
        have hj_eq : expMatrix (update R r (R r * R d)) j k = expMatrix R j k := by
          rw [expMatrix_mulRight, updateRow_ne hij.symm]
        have hj1 := h1 j
        rw [hj_eq] at hj1
        omega
      · by_cases hjr : j = r
        · rw [hjr]
          have hi_eq : expMatrix (update R r (R r * R d)) i k = expMatrix R i k := by
            rw [expMatrix_mulRight, updateRow_ne hir]
          have hi1 := h1 i
          rw [hi_eq] at hi1
          omega
        · have hi_eq : expMatrix (update R r (R r * R d)) i k = expMatrix R i k := by
            rw [expMatrix_mulRight, updateRow_ne hir]
          have hj_eq : expMatrix (update R r (R r * R d)) j k = expMatrix R j k := by
            rw [expMatrix_mulRight, updateRow_ne hjr]
          have hij2 := h2 i j hij
          rw [hi_eq, hj_eq] at hij2
          omega
  | stab R g idx =>
    simp only [show (StableTag.stab = .mul) ↔ False by decide, ↓reduceIte]
    intro c
    obtain ⟨h1, h2⟩ := hQ (g.succAbove c)
    dsimp only at h1 h2 ⊢
    have hsub := expMatrix_stabilize_submatrix R g idx
    have hentry : ∀ r, expMatrix (AC.stabilize R g idx) (idx.succAbove r) (g.succAbove c) =
        expMatrix R r c := fun r => by rw [← hsub]; rfl
    constructor
    · intro r
      dsimp only
      rw [← hentry r]
      exact h1 (idx.succAbove r)
    · intro r1 r2 hr12
      dsimp only
      rw [← hentry r1, ← hentry r2]
      exact h2 (idx.succAbove r1) (idx.succAbove r2)
        (fun h => hr12 (Fin.succAbove_right_injective h))
  | destab R g idx =>
    simp only [show (StableTag.destab = .mul) ↔ False by decide, ↓reduceIte]
    intro k'
    dsimp only
    have hf1 : 1 ≤ Nat.fib (m + 1) := fib_pos_succ m
    have hf2 : 1 ≤ Nat.fib (m + 2) := fib_pos_succ (m + 1)
    by_cases hkg : k' = g
    · rw [hkg]
      obtain ⟨hself, hother⟩ := expMatrix_stabilize_col_self R g idx
      constructor
      · intro a
        dsimp only
        by_cases ha : a = idx
        · rw [ha, hself]; simpa using hf1
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq ha
          rw [hother r]; simp
      · intro a b hab
        dsimp only
        by_cases ha : a = idx
        · by_cases hb : b = idx
          · exact absurd (ha.trans hb.symm) hab
          · obtain ⟨rb, rfl⟩ := Fin.exists_succAbove_eq hb
            rw [ha, hself, hother rb]; simpa using hf2
        · obtain ⟨ra, rfl⟩ := Fin.exists_succAbove_eq ha
          by_cases hb : b = idx
          · rw [hb, hother ra, hself]; simpa using hf2
          · obtain ⟨rb, rfl⟩ := Fin.exists_succAbove_eq hb
            rw [hother ra, hother rb]; simp
    · obtain ⟨c, hc_eq⟩ := Fin.exists_succAbove_eq hkg
      rw [← hc_eq]
      obtain ⟨h1, h2⟩ := hQ c
      dsimp only at h1 h2
      have hrow_idx : expMatrix (AC.stabilize R g idx) idx (g.succAbove c) = 0 := by
        simp [expMatrix, AC.stabilize]
      have hsub := expMatrix_stabilize_submatrix R g idx
      have hentry : ∀ r, expMatrix (AC.stabilize R g idx) (idx.succAbove r) (g.succAbove c) =
          expMatrix R r c := fun r => by rw [← hsub]; rfl
      have hfib_le : Nat.fib (m + 1) ≤ Nat.fib (m + 2) := fib_succ_le_succ_succ m
      constructor
      · intro a
        dsimp only
        by_cases ha : a = idx
        · rw [ha, hrow_idx]; simp
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq ha
          rw [hentry r]; exact h1 r
      · intro a b hab
        dsimp only
        by_cases ha : a = idx
        · by_cases hb : b = idx
          · exact absurd (ha.trans hb.symm) hab
          · obtain ⟨rb, rfl⟩ := Fin.exists_succAbove_eq hb
            rw [ha, hrow_idx, hentry rb]; have := h1 rb; simp only [Int.natAbs_zero, Nat.zero_add]; omega
        · obtain ⟨ra, rfl⟩ := Fin.exists_succAbove_eq ha
          by_cases hb : b = idx
          · rw [hb, hentry ra, hrow_idx]; have := h1 ra; simp only [Int.natAbs_zero, Nat.add_zero]; omega
          · obtain ⟨rb, rfl⟩ := Fin.exists_succAbove_eq hb
            rw [hentry ra, hentry rb]
            exact h2 ra rb (fun h => hab (congrArg idx.succAbove h))

theorem presFib_of_walk {ts : List StableTag} {P Q : Presentation} {m₀ : ℕ}
    (hw : TaggedStableWalk ts P Q) (hQ : PresFib m₀ Q) :
    PresFib (ts.count .mul + m₀) P := by
  induction hw with
  | nil P => simpa using hQ
  | @cons t ts P Q R hs _ ih =>
    have hstep := presFib_pullback_step hs (ih hQ)
    by_cases ht : t = .mul
    · subst ht
      simpa [List.count_cons, Nat.add_assoc, Nat.add_comm 1] using hstep
    · have hbeq : (t == .mul) = false := beq_false_of_ne ht
      simpa [List.count_cons, ht, hbeq] using hstep

theorem T2_S8_fibonacci_to_standard {ts : List StableTag} {P : Presentation} {n₀ : ℕ}
    (hw : TaggedStableWalk ts P ⟨n₀, standard n₀⟩) (i k : Fin P.1) :
    (expMatrix P.2 i k).natAbs ≤ Nat.fib (ts.count .mul + 1) := by
  have hp := presFib_of_walk hw (presFib_zero_standard n₀)
  simpa using (hp k).1 i

theorem S8_fibonacci_to_empty {ts : List StableTag} {P : Presentation} {E : Relators 0}
    (hw : TaggedStableWalk ts P ⟨0, E⟩) (i k : Fin P.1) :
    (expMatrix P.2 i k).natAbs ≤ Nat.fib (ts.count .mul + 1) := by
  have hp := presFib_of_walk hw (presFib_zero_empty E)
  simpa using (hp k).1 i

def isPlainMult (m : ℕ) : Bool := decide (2 ≤ m ∧ m < 6)

theorem T2_fibonacci_plain_route {R : Relators 2} {ms : List ℕ}
    (h : applyRoute R ms = standard 2) (i k : Fin 2) :
    (expMatrix R i k).natAbs ≤ Nat.fib ((ms.filter isPlainMult).length + 1) := by
  have hgen : ∀ (S : Relators 2) (L : List ℕ),
      applyRoute S L = standard 2 →
      PresFib (L.filter isPlainMult).length ⟨2, S⟩ := by
    intro S L
    induction L generalizing S with
    | nil =>
      intro hS
      simp only [applyRoute] at hS
      rw [hS]
      exact presFib_zero_standard 2
    | cons m L ih =>
      intro hSL
      have ih' := ih (move m S) hSL
      by_cases hm6 : m < 6
      · have hcases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
        · rw [List.filter_cons_of_neg (by decide)]
          exact presFib_pullback_step (.inv S 0) ih'
        · rw [List.filter_cons_of_neg (by decide)]
          exact presFib_pullback_step (.inv S 1) ih'
        · rw [List.filter_cons_of_pos (by decide), List.length_cons]
          exact presFib_pullback_step (.mul S 0 1 (by decide)) ih'
        · rw [List.filter_cons_of_pos (by decide), List.length_cons]
          set S1 := update S 1 (S 1)⁻¹
          set S2 := update S1 0 (S1 0 * S1 1)
          set S3 := update S2 1 (S2 1)⁻¹
          have heq : move 3 S = S3 := by funext a; fin_cases a <;> simp [move, S3, S2, S1]
          rw [heq] at ih'
          have p2 := presFib_pullback_step (.inv S2 1) ih'
          have p1 := presFib_pullback_step (.mul S1 0 1 (by decide)) p2
          exact presFib_pullback_step (.inv S 1) p1
        · rw [List.filter_cons_of_pos (by decide), List.length_cons]
          exact presFib_pullback_step (.mul S 1 0 (by decide)) ih'
        · rw [List.filter_cons_of_pos (by decide), List.length_cons]
          set S1 := update S 0 (S 0)⁻¹
          set S2 := update S1 1 (S1 1 * S1 0)
          set S3 := update S2 0 (S2 0)⁻¹
          have heq : move 5 S = S3 := by funext a; fin_cases a <;> simp [move, S3, S2, S1]
          rw [heq] at ih'
          have p2 := presFib_pullback_step (.inv S2 0) ih'
          have p1 := presFib_pullback_step (.mul S1 1 0 (by decide)) p2
          exact presFib_pullback_step (.inv S 0) p1
      · rw [List.filter_cons_of_neg (by simp [isPlainMult]; omega)]
        by_cases hm10 : m < 10
        · have heq : move m S = update S 0 (conjLetter (m - 6) * S 0 * (conjLetter (m - 6))⁻¹) := by
            unfold move; split_ifs <;> first | rfl | omega
          rw [heq] at ih'
          exact presFib_pullback_step (.conj S 0 (conjLetter (m - 6))) ih'
        · by_cases hm14 : m < 14
          · have heq : move m S = update S 1 (conjLetter (m - 10) * S 1 * (conjLetter (m - 10))⁻¹) := by
              unfold move; split_ifs <;> first | rfl | omega
            rw [heq] at ih'
            exact presFib_pullback_step (.conj S 1 (conjLetter (m - 10))) ih'
          · have heq : move m S = S := by unfold move; split_ifs <;> first | rfl | omega
            rwa [heq] at ih'
  exact ((hgen R ms h) k).1 i


inductive RawSacOp where
  | stabilize
  | destabilize (i : ℕ)
  | inv (i : ℕ)
  | mul (i j : ℕ) (invOther : Bool)
  | conj (i g : ℕ) (pos : Bool)
  | noop

/-- Exact frozen 257-move (`0..256`) `sac-r8-v1` structural decoder matching `verifier.stable_core`. -/
def decodeRawSacOp : ℕ → RawSacOp
  | 0 => .inv 0
  | 1 => .inv 1
  | 2 => .mul 0 1 false
  | 3 => .mul 0 1 true
  | 4 => .mul 1 0 false
  | 5 => .mul 1 0 true
  | 6 => .conj 0 0 true
  | 7 => .conj 0 0 false
  | 8 => .conj 0 1 true
  | 9 => .conj 0 1 false
  | 10 => .conj 1 0 true
  | 11 => .conj 1 0 false
  | 12 => .conj 1 1 true
  | 13 => .conj 1 1 false
  | 14 => .stabilize
  | 15 => .destabilize 0
  | 16 => .destabilize 1
  | 17 => .destabilize 2
  | 18 => .destabilize 3
  | 19 => .destabilize 4
  | 20 => .destabilize 5
  | 21 => .destabilize 6
  | 22 => .destabilize 7
  | 23 => .inv 2
  | 24 => .inv 3
  | 25 => .inv 4
  | 26 => .inv 5
  | 27 => .inv 6
  | 28 => .inv 7
  | 29 => .mul 0 2 false
  | 30 => .mul 0 2 true
  | 31 => .mul 0 3 false
  | 32 => .mul 0 3 true
  | 33 => .mul 0 4 false
  | 34 => .mul 0 4 true
  | 35 => .mul 0 5 false
  | 36 => .mul 0 5 true
  | 37 => .mul 0 6 false
  | 38 => .mul 0 6 true
  | 39 => .mul 0 7 false
  | 40 => .mul 0 7 true
  | 41 => .mul 1 2 false
  | 42 => .mul 1 2 true
  | 43 => .mul 1 3 false
  | 44 => .mul 1 3 true
  | 45 => .mul 1 4 false
  | 46 => .mul 1 4 true
  | 47 => .mul 1 5 false
  | 48 => .mul 1 5 true
  | 49 => .mul 1 6 false
  | 50 => .mul 1 6 true
  | 51 => .mul 1 7 false
  | 52 => .mul 1 7 true
  | 53 => .mul 2 0 false
  | 54 => .mul 2 0 true
  | 55 => .mul 2 1 false
  | 56 => .mul 2 1 true
  | 57 => .mul 2 3 false
  | 58 => .mul 2 3 true
  | 59 => .mul 2 4 false
  | 60 => .mul 2 4 true
  | 61 => .mul 2 5 false
  | 62 => .mul 2 5 true
  | 63 => .mul 2 6 false
  | 64 => .mul 2 6 true
  | 65 => .mul 2 7 false
  | 66 => .mul 2 7 true
  | 67 => .mul 3 0 false
  | 68 => .mul 3 0 true
  | 69 => .mul 3 1 false
  | 70 => .mul 3 1 true
  | 71 => .mul 3 2 false
  | 72 => .mul 3 2 true
  | 73 => .mul 3 4 false
  | 74 => .mul 3 4 true
  | 75 => .mul 3 5 false
  | 76 => .mul 3 5 true
  | 77 => .mul 3 6 false
  | 78 => .mul 3 6 true
  | 79 => .mul 3 7 false
  | 80 => .mul 3 7 true
  | 81 => .mul 4 0 false
  | 82 => .mul 4 0 true
  | 83 => .mul 4 1 false
  | 84 => .mul 4 1 true
  | 85 => .mul 4 2 false
  | 86 => .mul 4 2 true
  | 87 => .mul 4 3 false
  | 88 => .mul 4 3 true
  | 89 => .mul 4 5 false
  | 90 => .mul 4 5 true
  | 91 => .mul 4 6 false
  | 92 => .mul 4 6 true
  | 93 => .mul 4 7 false
  | 94 => .mul 4 7 true
  | 95 => .mul 5 0 false
  | 96 => .mul 5 0 true
  | 97 => .mul 5 1 false
  | 98 => .mul 5 1 true
  | 99 => .mul 5 2 false
  | 100 => .mul 5 2 true
  | 101 => .mul 5 3 false
  | 102 => .mul 5 3 true
  | 103 => .mul 5 4 false
  | 104 => .mul 5 4 true
  | 105 => .mul 5 6 false
  | 106 => .mul 5 6 true
  | 107 => .mul 5 7 false
  | 108 => .mul 5 7 true
  | 109 => .mul 6 0 false
  | 110 => .mul 6 0 true
  | 111 => .mul 6 1 false
  | 112 => .mul 6 1 true
  | 113 => .mul 6 2 false
  | 114 => .mul 6 2 true
  | 115 => .mul 6 3 false
  | 116 => .mul 6 3 true
  | 117 => .mul 6 4 false
  | 118 => .mul 6 4 true
  | 119 => .mul 6 5 false
  | 120 => .mul 6 5 true
  | 121 => .mul 6 7 false
  | 122 => .mul 6 7 true
  | 123 => .mul 7 0 false
  | 124 => .mul 7 0 true
  | 125 => .mul 7 1 false
  | 126 => .mul 7 1 true
  | 127 => .mul 7 2 false
  | 128 => .mul 7 2 true
  | 129 => .mul 7 3 false
  | 130 => .mul 7 3 true
  | 131 => .mul 7 4 false
  | 132 => .mul 7 4 true
  | 133 => .mul 7 5 false
  | 134 => .mul 7 5 true
  | 135 => .mul 7 6 false
  | 136 => .mul 7 6 true
  | 137 => .conj 0 2 true
  | 138 => .conj 0 2 false
  | 139 => .conj 0 3 true
  | 140 => .conj 0 3 false
  | 141 => .conj 0 4 true
  | 142 => .conj 0 4 false
  | 143 => .conj 0 5 true
  | 144 => .conj 0 5 false
  | 145 => .conj 0 6 true
  | 146 => .conj 0 6 false
  | 147 => .conj 0 7 true
  | 148 => .conj 0 7 false
  | 149 => .conj 1 2 true
  | 150 => .conj 1 2 false
  | 151 => .conj 1 3 true
  | 152 => .conj 1 3 false
  | 153 => .conj 1 4 true
  | 154 => .conj 1 4 false
  | 155 => .conj 1 5 true
  | 156 => .conj 1 5 false
  | 157 => .conj 1 6 true
  | 158 => .conj 1 6 false
  | 159 => .conj 1 7 true
  | 160 => .conj 1 7 false
  | 161 => .conj 2 0 true
  | 162 => .conj 2 0 false
  | 163 => .conj 2 1 true
  | 164 => .conj 2 1 false
  | 165 => .conj 2 2 true
  | 166 => .conj 2 2 false
  | 167 => .conj 2 3 true
  | 168 => .conj 2 3 false
  | 169 => .conj 2 4 true
  | 170 => .conj 2 4 false
  | 171 => .conj 2 5 true
  | 172 => .conj 2 5 false
  | 173 => .conj 2 6 true
  | 174 => .conj 2 6 false
  | 175 => .conj 2 7 true
  | 176 => .conj 2 7 false
  | 177 => .conj 3 0 true
  | 178 => .conj 3 0 false
  | 179 => .conj 3 1 true
  | 180 => .conj 3 1 false
  | 181 => .conj 3 2 true
  | 182 => .conj 3 2 false
  | 183 => .conj 3 3 true
  | 184 => .conj 3 3 false
  | 185 => .conj 3 4 true
  | 186 => .conj 3 4 false
  | 187 => .conj 3 5 true
  | 188 => .conj 3 5 false
  | 189 => .conj 3 6 true
  | 190 => .conj 3 6 false
  | 191 => .conj 3 7 true
  | 192 => .conj 3 7 false
  | 193 => .conj 4 0 true
  | 194 => .conj 4 0 false
  | 195 => .conj 4 1 true
  | 196 => .conj 4 1 false
  | 197 => .conj 4 2 true
  | 198 => .conj 4 2 false
  | 199 => .conj 4 3 true
  | 200 => .conj 4 3 false
  | 201 => .conj 4 4 true
  | 202 => .conj 4 4 false
  | 203 => .conj 4 5 true
  | 204 => .conj 4 5 false
  | 205 => .conj 4 6 true
  | 206 => .conj 4 6 false
  | 207 => .conj 4 7 true
  | 208 => .conj 4 7 false
  | 209 => .conj 5 0 true
  | 210 => .conj 5 0 false
  | 211 => .conj 5 1 true
  | 212 => .conj 5 1 false
  | 213 => .conj 5 2 true
  | 214 => .conj 5 2 false
  | 215 => .conj 5 3 true
  | 216 => .conj 5 3 false
  | 217 => .conj 5 4 true
  | 218 => .conj 5 4 false
  | 219 => .conj 5 5 true
  | 220 => .conj 5 5 false
  | 221 => .conj 5 6 true
  | 222 => .conj 5 6 false
  | 223 => .conj 5 7 true
  | 224 => .conj 5 7 false
  | 225 => .conj 6 0 true
  | 226 => .conj 6 0 false
  | 227 => .conj 6 1 true
  | 228 => .conj 6 1 false
  | 229 => .conj 6 2 true
  | 230 => .conj 6 2 false
  | 231 => .conj 6 3 true
  | 232 => .conj 6 3 false
  | 233 => .conj 6 4 true
  | 234 => .conj 6 4 false
  | 235 => .conj 6 5 true
  | 236 => .conj 6 5 false
  | 237 => .conj 6 6 true
  | 238 => .conj 6 6 false
  | 239 => .conj 6 7 true
  | 240 => .conj 6 7 false
  | 241 => .conj 7 0 true
  | 242 => .conj 7 0 false
  | 243 => .conj 7 1 true
  | 244 => .conj 7 1 false
  | 245 => .conj 7 2 true
  | 246 => .conj 7 2 false
  | 247 => .conj 7 3 true
  | 248 => .conj 7 3 false
  | 249 => .conj 7 4 true
  | 250 => .conj 7 4 false
  | 251 => .conj 7 5 true
  | 252 => .conj 7 5 false
  | 253 => .conj 7 6 true
  | 254 => .conj 7 6 false
  | 255 => .conj 7 7 true
  | 256 => .conj 7 7 false
  | _ => .noop

inductive SacStep : ℕ → Presentation → Presentation → Prop where
  | stab {n : ℕ} (hn : n < 8) (R : Relators n) :
      SacStep 14 ⟨n, R⟩ ⟨n + 1, AC.stabilize R (Fin.last n) (Fin.last n)⟩
  | destab {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
      SacStep (15 + i.val) ⟨n + 1, AC.stabilize R g i⟩ ⟨n, R⟩
  | inv {n : ℕ} {m i : ℕ} (hm : m < 257) (hd : decodeRawSacOp m = .inv i)
      (hi : i < n) (R : Relators n) :
      SacStep m ⟨n, R⟩ ⟨n, update R ⟨i, hi⟩ (R ⟨i, hi⟩)⁻¹⟩
  | mulPos {n : ℕ} {m i j : ℕ} (hm : m < 257) (hd : decodeRawSacOp m = .mul i j false)
      (hi : i < n) (hj : j < n) (hne : i ≠ j) (R : Relators n) :
      SacStep m ⟨n, R⟩ ⟨n, update R ⟨i, hi⟩ (R ⟨i, hi⟩ * R ⟨j, hj⟩)⟩
  | mulInv {n : ℕ} {m i j : ℕ} (hm : m < 257) (hd : decodeRawSacOp m = .mul i j true)
      (hi : i < n) (hj : j < n) (hne : i ≠ j) (R : Relators n) :
      SacStep m ⟨n, R⟩ ⟨n, update R ⟨i, hi⟩ (R ⟨i, hi⟩ * (R ⟨j, hj⟩)⁻¹)⟩
  | conjPos {n : ℕ} {m i g : ℕ} (hm : m < 257) (hd : decodeRawSacOp m = .conj i g true)
      (hi : i < n) (hg : g < n) (R : Relators n) :
      SacStep m ⟨n, R⟩ ⟨n, update R ⟨i, hi⟩
        (FreeGroup.of ⟨g, hg⟩ * R ⟨i, hi⟩ * (FreeGroup.of ⟨g, hg⟩)⁻¹)⟩
  | conjNeg {n : ℕ} {m i g : ℕ} (hm : m < 257) (hd : decodeRawSacOp m = .conj i g false)
      (hi : i < n) (hg : g < n) (R : Relators n) :
      SacStep m ⟨n, R⟩ ⟨n, update R ⟨i, hi⟩
        ((FreeGroup.of ⟨g, hg⟩)⁻¹ * R ⟨i, hi⟩ * ((FreeGroup.of ⟨g, hg⟩)⁻¹)⁻¹)⟩

inductive SacWalk : List ℕ → Presentation → Presentation → Prop where
  | nil (P : Presentation) : SacWalk [] P P
  | cons {m : ℕ} {ms : List ℕ} {A B C : Presentation} :
      SacStep m A B → SacWalk ms B C → SacWalk (m :: ms) A C

/-- Expand only inverse-donor multiplications. Tag counts preserve the number of
positive or negative row multiplications in the original tape. -/
private def tags (m : ℕ) : List StableTag :=
  match decodeRawSacOp m with
  | .stabilize => [.stab]
  | .destabilize _ => [.destab]
  | .inv _ => [.inv]
  | .mul _ _ false => [.mul]
  | .mul _ _ true => [.inv, .mul, .inv]
  | .conj _ _ _ => [.conj]
  | .noop => []

def isMultiplication (m : ℕ) : Bool :=
  match decodeRawSacOp m with
  | .mul _ _ _ => true
  | _ => false

private theorem append_walk {a b : List StableTag} {P Q R : Presentation}
    (h : TaggedStableWalk a P Q) (k : TaggedStableWalk b Q R) :
    TaggedStableWalk (a ++ b) P R := by
  induction h with
  | nil => exact k
  | cons hs _ ih => exact .cons hs (ih k)

private theorem one_step {m : ℕ} {P Q : Presentation} (h : SacStep m P Q) (rank : P.1 ≤ 8) :
    TaggedStableWalk (tags m) P Q ∧ Q.1 ≤ 8 := by
  cases h with
  | stab hn R => exact ⟨.cons (.stab R _ _) (.nil _), Nat.succ_le_of_lt hn⟩
  | destab R g i =>
    have hdecode : ∀ k : Fin 8, tags (15 + k.val) = [.destab] := by decide
    have hi : i.val < 8 := Nat.lt_of_lt_of_le i.isLt rank
    rw [hdecode ⟨i.val,hi⟩]
    exact ⟨.cons (.destab R g i) (.nil _), Nat.le_trans (Nat.le_succ _) rank⟩
  | inv _ hd hi R =>
    simp only [tags, hd]
    exact ⟨.cons (.inv R ⟨_,hi⟩) (.nil _), rank⟩
  | mulPos _ hd hi hj ne R =>
    simp only [tags, hd]
    exact ⟨.cons (.mul R ⟨_,hi⟩ ⟨_,hj⟩ (fun e => ne (Fin.ext_iff.mp e))) (.nil _), rank⟩
  | mulInv _ hd hi hj ne R =>
    simp only [tags, hd]
    let i := (⟨_,hi⟩ : Fin _)
    let j := (⟨_,hj⟩ : Fin _)
    have hij : i ≠ j := fun e => ne (Fin.ext_iff.mp e)
    let T := update R j (R j)⁻¹
    let U := update T i (T i * T j)
    have heq : update U j (U j)⁻¹ = update R i (R i * (R j)⁻¹) := by
      funext k
      by_cases hk : k = j
      · subst k; simp [U, T, update_of_ne hij.symm]
      · by_cases hk' : k = i
        · subst k; simp [U, T, update_of_ne hij]
        · simp [U, T, update_of_ne hk, update_of_ne hk']
    refine ⟨?_, rank⟩
    rw [← heq]
    exact .cons (.inv R j) (.cons (.mul T i j hij) (.cons (.inv U j) (.nil _)))
  | conjPos _ hd hi hg R =>
    simp only [tags, hd]
    exact ⟨.cons (.conj R ⟨_,hi⟩ (FreeGroup.of ⟨_,hg⟩)) (.nil _), rank⟩
  | conjNeg _ hd hi hg R =>
    simp only [tags, hd]
    exact ⟨.cons (.conj R ⟨_,hi⟩ (FreeGroup.of ⟨_,hg⟩)⁻¹) (.nil _), rank⟩

private theorem tag_walk {ms : List ℕ} {P Q : Presentation} (hw : SacWalk ms P Q) (rank : P.1 ≤ 8) :
    TaggedStableWalk (ms.flatMap tags) P Q := by
  induction hw with
  | nil => exact .nil _
  | cons hs _ ih =>
    have h := one_step hs rank
    exact append_walk h.1 (ih h.2)

private theorem count_muls (ms : List ℕ) :
    (ms.flatMap tags).count .mul = (ms.filter isMultiplication).length := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.flatMap_cons, List.count_append, ih, List.filter_cons]
    cases h : decodeRawSacOp m with
    | mul i j inv => cases inv <;> simp [tags, isMultiplication, h, Nat.add_comm]
    | _ => simp [tags, isMultiplication, h]

theorem fibonacci_for_signed_tape {P : Presentation} {E : Relators 0} {ms : List ℕ}
    (hw : SacWalk ms P ⟨0,E⟩) (rank : P.1 ≤ 8) (i k : Fin P.1) :
    (Bluepug.expMatrix P.2 i k).natAbs ≤ Nat.fib ((ms.filter isMultiplication).length + 1) := by
  rw [← count_muls]
  exact S8_fibonacci_to_empty (tag_walk hw rank) i k

end FibonacciBound
