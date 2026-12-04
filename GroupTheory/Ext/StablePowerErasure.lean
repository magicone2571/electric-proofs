import Ext.RankedStableWalk
import HelperPowerBounds
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! Lower and upper bounds for erasing a power with stable moves. -/

namespace Ext.StablePowerErasure

open AC Bluepug Function Matrix HelperPowerBounds FibonacciBound
open Ext.RankedStableWalk

/-! ## Section 1: Unconditional `Ω(log N)` Lower Bound Across Arbitrary Rank -/

private theorem isReduced_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    ∀ {L : List (α × Bool)}, FreeGroup.IsReduced L →
      FreeGroup.IsReduced (L.map (fun p => (f p.1, p.2)))
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: t, hred => by
    obtain ⟨hab, htl⟩ := List.isChain_cons_cons.mp hred
    have htail : FreeGroup.IsReduced ((b :: t).map (fun p => (f p.1, p.2))) :=
      isReduced_map_of_injective hf htl
    refine List.isChain_cons_cons.mpr ⟨?_, htail⟩
    intro heq
    exact hab (hf heq)

theorem norm_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : FreeGroup α) :
    FreeGroup.norm (FreeGroup.map f w) = FreeGroup.norm w := by
  have hred : FreeGroup.IsReduced (w.toWord.map (fun p => (f p.1, p.2))) :=
    isReduced_map_of_injective hf FreeGroup.isReduced_toWord
  have hmap : FreeGroup.map f w = FreeGroup.mk (w.toWord.map (fun p => (f p.1, p.2))) := by
    conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
    rw [FreeGroup.map.eq_1]
    simp
  simp only [FreeGroup.norm, hmap, FreeGroup.toWord_mk, hred.reduce_eq, List.length_map]

theorem norm_conj_gen_le {n : ℕ} (g : Fin n) (w : Word n) :
    FreeGroup.norm (FreeGroup.of g * w * (FreeGroup.of g)⁻¹) ≤ FreeGroup.norm w + 2 := by
  calc FreeGroup.norm (FreeGroup.of g * w * (FreeGroup.of g)⁻¹)
      ≤ FreeGroup.norm (FreeGroup.of g * w) + FreeGroup.norm (FreeGroup.of g)⁻¹ :=
        FreeGroup.norm_mul_le _ _
    _ ≤ (FreeGroup.norm (FreeGroup.of g) + FreeGroup.norm w) + FreeGroup.norm (FreeGroup.of g) := by
        rw [FreeGroup.norm_inv_eq]
        exact Nat.add_le_add_right (FreeGroup.norm_mul_le _ _) _
    _ = FreeGroup.norm w + 2 := by simp [FreeGroup.norm_of]; omega

theorem norm_conj_gen_inv_le {n : ℕ} (g : Fin n) (w : Word n) :
    FreeGroup.norm ((FreeGroup.of g)⁻¹ * w * FreeGroup.of g) ≤ FreeGroup.norm w + 2 := by
  calc FreeGroup.norm ((FreeGroup.of g)⁻¹ * w * FreeGroup.of g)
      ≤ FreeGroup.norm ((FreeGroup.of g)⁻¹ * w) + FreeGroup.norm (FreeGroup.of g) :=
        FreeGroup.norm_mul_le _ _
    _ ≤ (FreeGroup.norm (FreeGroup.of g)⁻¹ + FreeGroup.norm w) + FreeGroup.norm (FreeGroup.of g) :=
        Nat.add_le_add_right (FreeGroup.norm_mul_le _ _) _
    _ = FreeGroup.norm w + 2 := by simp [FreeGroup.norm_inv_eq, FreeGroup.norm_of]; omega

private theorem norm_stabilize_apply {n : ℕ} (R : Relators n) (g i : Fin (n + 1)) :
    (∀ k : Fin (n + 1), ∀ B : ℕ, 1 ≤ B →
      (∀ j : Fin n, FreeGroup.norm (R j) ≤ B) →
      FreeGroup.norm (AC.stabilize R g i k) ≤ B) ∧
    (∀ j : Fin n,
      FreeGroup.norm (R j) = FreeGroup.norm (AC.stabilize R g i (i.succAbove j))) := by
  constructor
  · intro k B hB hR
    refine Fin.succAboveCases i ?_ ?_ k
    · simpa [AC.stabilize, FreeGroup.norm_of] using hB
    · intro j
      simp only [AC.stabilize, Fin.insertNth_apply_succAbove]
      rw [norm_map_of_injective Fin.succAbove_right_injective]
      exact hR j
  · intro j
    simp only [AC.stabilize, Fin.insertNth_apply_succAbove]
    rw [norm_map_of_injective Fin.succAbove_right_injective]

private theorem slStableWalk_wordLen_bound_aux {maxRank T : ℕ} {A B : Presentation}
    (hwalk : SLStableWalkRanked T maxRank A B) (hB0 : B.1 = 0) :
    ∀ i : Fin A.1, FreeGroup.norm (A.2 i) ≤ 2 ^ T - 1 := by
  induction hwalk with
  | @nil maxRank P hp =>
    intro i
    have h0 : P.fst = 0 := hB0
    rw [h0] at i
    exact Fin.elim0 i
  | @cons k maxRank A B C _ hs hw_tail ih =>
    have ihB := ih hB0
    rcases k with _ | k
    · have hB_rank0 : B.1 = 0 := by cases hw_tail; exact hB0
      cases hs with
      | inv R i =>
        dsimp at hB_rank0; rw [hB_rank0] at i; exact Fin.elim0 i
      | mulPos R i _ _ =>
        dsimp at hB_rank0; rw [hB_rank0] at i; exact Fin.elim0 i
      | mulInv R i _ _ =>
        dsimp at hB_rank0; rw [hB_rank0] at i; exact Fin.elim0 i
      | conjPos R i _ =>
        dsimp at hB_rank0; rw [hB_rank0] at i; exact Fin.elim0 i
      | conjNeg R i _ =>
        dsimp at hB_rank0; rw [hB_rank0] at i; exact Fin.elim0 i
      | stabLast R =>
        dsimp at hB_rank0; omega
      | @destab n R g i =>
        dsimp at hB_rank0
        subst hB_rank0
        intro x
        have hx : x = i := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt) |>.trans
          (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)
        rw [hx]
        simp [AC.stabilize, FreeGroup.norm_of]
    · have h2k : 2 ≤ 2 ^ (k + 1) := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.succ_pos k)
        simpa using this
      have hpow_step : 2 * (2 ^ (k + 1) - 1) ≤ 2 ^ (k + 2) - 1 := by
        have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      cases hs with
      | inv R i =>
        intro x
        by_cases hx : x = i
        · have hinv := ihB x
          dsimp only at hinv ⊢
          rw [hx, update_self, FreeGroup.norm_inv_eq] at hinv
          rw [hx]
          omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | mulPos R i j hij =>
        intro x
        by_cases hx : x = i
        · have hi := ihB i
          have hj := ihB j
          dsimp only at hi hj ⊢
          rw [update_self] at hi
          rw [update_of_ne hij.symm] at hj
          have hrec : R i = (R i * R j) * (R j)⁻¹ := by group
          have hle := FreeGroup.norm_mul_le (R i * R j) (R j)⁻¹
          rw [← hrec, FreeGroup.norm_inv_eq] at hle
          rw [hx]
          omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | mulInv R i j hij =>
        intro x
        by_cases hx : x = i
        · have hi := ihB i
          have hj := ihB j
          dsimp only at hi hj ⊢
          rw [update_self] at hi
          rw [update_of_ne hij.symm] at hj
          have hrec : R i = (R i * (R j)⁻¹) * R j := by group
          have hle := FreeGroup.norm_mul_le (R i * (R j)⁻¹) (R j)
          rw [← hrec] at hle
          rw [hx]
          omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | conjPos R i g =>
        intro x
        by_cases hx : x = i
        · have hi := ihB i
          dsimp only at hi ⊢
          rw [update_self] at hi
          have hrec : R i = (FreeGroup.of g)⁻¹ * (FreeGroup.of g * R i * (FreeGroup.of g)⁻¹) * FreeGroup.of g := by
            group
          have hle := norm_conj_gen_inv_le g (FreeGroup.of g * R i * (FreeGroup.of g)⁻¹)
          rw [← hrec] at hle
          have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hx]
          omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | conjNeg R i g =>
        intro x
        by_cases hx : x = i
        · have hi := ihB i
          dsimp only at hi ⊢
          rw [update_self] at hi
          have hrec : R i = FreeGroup.of g * ((FreeGroup.of g)⁻¹ * R i * FreeGroup.of g) * (FreeGroup.of g)⁻¹ := by
            group
          have hle := norm_conj_gen_le g ((FreeGroup.of g)⁻¹ * R i * FreeGroup.of g)
          rw [← hrec] at hle
          have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hx]
          omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | stabLast R =>
        intro x
        have heq := (norm_stabilize_apply R (Fin.last _) (Fin.last _)).2 x
        have hB := ihB ((Fin.last _).succAbove x)
        dsimp only at hB ⊢
        omega
      | destab R g i =>
        intro x
        have hst := (norm_stabilize_apply R g i).1 x (2 ^ (k + 2) - 1) (by omega)
        dsimp only at hst ⊢
        apply hst
        intro j
        have hB := ihB j
        dsimp only at hB
        omega

theorem slStableWalk_to_empty_wordLen_bound {T maxRank : ℕ} {P : Presentation}
    {E : Relators 0} (hw : SLStableWalkRanked T maxRank P ⟨0, E⟩) :
    ∀ i : Fin P.1, FreeGroup.norm (P.2 i) ≤ 2 ^ T - 1 :=
  slStableWalk_wordLen_bound_aux hw rfl

def shearPair (N : ℕ) : Relators 2 :=
  ![FreeGroup.of 0, FreeGroup.of 1 * (FreeGroup.of 0) ^ N]

theorem norm_shearPair_one (N : ℕ) :
    FreeGroup.norm (shearPair N 1) = N + 1 := by
  have hmul : FreeGroup.of (1 : Fin 2) * (FreeGroup.of 0) ^ N =
      FreeGroup.mk (((1 : Fin 2), true) :: List.replicate N ((0 : Fin 2), true)) := by
    have hpow : (FreeGroup.of (0 : Fin 2)) ^ N = FreeGroup.mk (List.replicate N ((0 : Fin 2), true)) := by
      rw [← FreeGroup.mk_toWord (x := (FreeGroup.of (0 : Fin 2)) ^ N), FreeGroup.toWord_of_pow]
    have hof : FreeGroup.of (1 : Fin 2) = FreeGroup.mk [((1 : Fin 2), true)] := rfl
    rw [hof, hpow, FreeGroup.mul_mk]
    rfl
  have hred : FreeGroup.IsReduced (((1 : Fin 2), true) :: List.replicate N ((0 : Fin 2), true)) := by
    cases N with
    | zero => exact List.isChain_singleton _
    | succ m =>
      apply List.isChain_cons_cons.mpr
      refine ⟨by decide, ?_⟩
      change FreeGroup.IsReduced (List.replicate (m + 1) ((0 : Fin 2), true))
      rw [FreeGroup.isReduced_iff_reduce_eq, FreeGroup.reduce_replicate]
  change FreeGroup.norm (FreeGroup.of (1 : Fin 2) * (FreeGroup.of 0) ^ N) = N + 1
  rw [hmul, FreeGroup.norm, FreeGroup.toWord_mk, hred.reduce_eq, List.length_cons, List.length_replicate]

/-- **Unconditional `Ω(log N)` Lower Bound Across Arbitrary Rank:**
every `SLStableWalkRanked` of length `T` from `(x, y * x^N)` to the empty presentation satisfies
`N + 2 ≤ 2 ^ T` (zero rank cap, zero word-length cap). -/
theorem shear_stable_lower_bound_all_rank {T maxRank : ℕ} {E : Relators 0}
    (N : ℕ) (hw : SLStableWalkRanked T maxRank ⟨2, shearPair N⟩ ⟨0, E⟩) :
    N + 2 ≤ 2 ^ T := by
  have hb := slStableWalk_to_empty_wordLen_bound hw 1
  rw [norm_shearPair_one] at hb
  have hpos : 1 ≤ 2 ^ T := Nat.one_le_pow T 2 (by decide)
  omega

/-- Corollary for walks ending at `⟨2, AC.standard 2⟩` in arbitrary rank. -/
theorem shear_stable_to_standard_lower_bound {T maxRank : ℕ}
    (N : ℕ) (hr : 2 ≤ maxRank)
    (hw : SLStableWalkRanked T maxRank ⟨2, shearPair N⟩ ⟨2, AC.standard 2⟩) :
    N + 2 ≤ 2 ^ (T + 2) := by
  have h2 : SLStableStep ⟨2, AC.standard 2⟩ ⟨1, AC.standard 1⟩ := by
    have hs : AC.stabilize (AC.standard 1) (1 : Fin 2) (1 : Fin 2) = AC.standard 2 := by
      funext i; fin_cases i <;> rfl
    rw [← hs]; exact .destab (AC.standard 1) 1 1
  have h1 : SLStableStep ⟨1, AC.standard 1⟩ ⟨0, AC.standard 0⟩ := by
    have hs : AC.stabilize (AC.standard 0) (0 : Fin 1) (0 : Fin 1) = AC.standard 1 := by
      funext i; fin_cases i; rfl
    rw [← hs]; exact .destab (AC.standard 0) 0 0
  have htail : SLStableWalkRanked 2 maxRank ⟨2, AC.standard 2⟩ ⟨0, AC.standard 0⟩ :=
    .cons hr h2 (.cons (show 1 ≤ maxRank by omega) h1 (.nil (Nat.zero_le maxRank)))
  exact shear_stable_lower_bound_all_rank N (slWalk_append hw htail)

private theorem sacWalk_wordLen_bound_aux {ms : List ℕ} {A B : Presentation}
    (hwalk : SacWalk ms A B) (hB0 : B.1 = 0) :
    ∀ i : Fin A.1, FreeGroup.norm (A.2 i) ≤ 2 ^ ms.length - 1 := by
  induction hwalk with
  | @nil P =>
    intro i; have h0 : P.fst = 0 := hB0; rw [h0] at i; exact Fin.elim0 i
  | @cons m ms A B C hs hw_tail ih =>
    have ihB := ih hB0
    rcases ms with _ | ⟨m2, ms'⟩
    · have hB_rank0 : B.1 = 0 := by cases hw_tail; exact hB0
      cases hs with
      | stab _ _ => dsimp at hB_rank0; omega
      | @destab n R g i =>
        dsimp at hB_rank0; subst hB_rank0
        intro x
        have hx : x = i := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp x.isLt) |>.trans
          (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm)
        rw [hx]; simp [AC.stabilize, FreeGroup.norm_of]
      | inv _ _ hi _ => dsimp at hB_rank0; omega
      | mulPos _ _ hi _ _ _ => dsimp at hB_rank0; omega
      | mulInv _ _ hi _ _ _ => dsimp at hB_rank0; omega
      | conjPos _ _ hi _ _ => dsimp at hB_rank0; omega
      | conjNeg _ _ hi _ _ => dsimp at hB_rank0; omega
    · set K := (m2 :: ms').length
      have hK_pos : 1 ≤ K := by simp [K]
      have h2k : 2 ≤ 2 ^ K := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hK_pos
      have hpow_step : 2 * (2 ^ K - 1) ≤ 2 ^ (K + 1) - 1 := by
        have : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
      have hlen_eq : (m :: m2 :: ms').length = K + 1 := rfl
      rw [hlen_eq]
      cases hs with
      | stab _ R =>
        intro x
        have heq := (norm_stabilize_apply R (Fin.last _) (Fin.last _)).2 x
        have hB := ihB ((Fin.last _).succAbove x)
        dsimp only at hB ⊢
        omega
      | destab R g i =>
        intro x
        have hst := (norm_stabilize_apply R g i).1 x (2 ^ (K + 1) - 1) (by omega)
        dsimp only at hst ⊢
        apply hst
        intro j
        have hB := ihB j
        dsimp only at hB
        omega
      | inv _ _ hi R =>
        intro x
        by_cases hx : x = ⟨_, hi⟩
        · have hinv := ihB x
          dsimp only at hinv ⊢
          rw [hx, update_self, FreeGroup.norm_inv_eq] at hinv
          rw [hx]; omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | mulPos _ _ hi hj hne R =>
        intro x
        by_cases hx : x = ⟨_, hi⟩
        · have hfin : (⟨_, hi⟩ : Fin _) ≠ ⟨_, hj⟩ := fun h => hne (Fin.ext_iff.mp h)
          have hiB := ihB ⟨_, hi⟩
          have hjB := ihB ⟨_, hj⟩
          dsimp only at hiB hjB ⊢
          rw [update_self] at hiB
          rw [update_of_ne hfin.symm] at hjB
          have hrec : R ⟨_, hi⟩ = (R ⟨_, hi⟩ * R ⟨_, hj⟩) * (R ⟨_, hj⟩)⁻¹ := by group
          have hle := FreeGroup.norm_mul_le (R ⟨_, hi⟩ * R ⟨_, hj⟩) (R ⟨_, hj⟩)⁻¹
          rw [← hrec, FreeGroup.norm_inv_eq] at hle
          rw [hx]; omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | mulInv _ _ hi hj hne R =>
        intro x
        by_cases hx : x = ⟨_, hi⟩
        · have hfin : (⟨_, hi⟩ : Fin _) ≠ ⟨_, hj⟩ := fun h => hne (Fin.ext_iff.mp h)
          have hiB := ihB ⟨_, hi⟩
          have hjB := ihB ⟨_, hj⟩
          dsimp only at hiB hjB ⊢
          rw [update_self] at hiB
          rw [update_of_ne hfin.symm] at hjB
          have hrec : R ⟨_, hi⟩ = (R ⟨_, hi⟩ * (R ⟨_, hj⟩)⁻¹) * R ⟨_, hj⟩ := by group
          have hle := FreeGroup.norm_mul_le (R ⟨_, hi⟩ * (R ⟨_, hj⟩)⁻¹) (R ⟨_, hj⟩)
          rw [← hrec] at hle
          rw [hx]; omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | conjPos _ _ hi hg R =>
        intro x
        by_cases hx : x = ⟨_, hi⟩
        · have hiB := ihB ⟨_, hi⟩
          dsimp only at hiB ⊢
          rw [update_self] at hiB
          have hrec : R ⟨_, hi⟩ = (FreeGroup.of ⟨_, hg⟩)⁻¹ *
              (FreeGroup.of ⟨_, hg⟩ * R ⟨_, hi⟩ * (FreeGroup.of ⟨_, hg⟩)⁻¹) * FreeGroup.of ⟨_, hg⟩ := by group
          have hle := norm_conj_gen_inv_le ⟨_, hg⟩ (FreeGroup.of ⟨_, hg⟩ * R ⟨_, hi⟩ * (FreeGroup.of ⟨_, hg⟩)⁻¹)
          rw [← hrec] at hle
          have : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hx]; omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega
      | conjNeg _ _ hi hg R =>
        intro x
        by_cases hx : x = ⟨_, hi⟩
        · have hiB := ihB ⟨_, hi⟩
          dsimp only at hiB ⊢
          rw [update_self] at hiB
          have hrec : R ⟨_, hi⟩ = FreeGroup.of ⟨_, hg⟩ *
              ((FreeGroup.of ⟨_, hg⟩)⁻¹ * R ⟨_, hi⟩ * ((FreeGroup.of ⟨_, hg⟩)⁻¹)⁻¹) * (FreeGroup.of ⟨_, hg⟩)⁻¹ := by group
          have hle := norm_conj_gen_le ⟨_, hg⟩ ((FreeGroup.of ⟨_, hg⟩)⁻¹ * R ⟨_, hi⟩ * ((FreeGroup.of ⟨_, hg⟩)⁻¹)⁻¹)
          rw [← hrec] at hle
          have : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [Nat.pow_succ, Nat.mul_comm]
          rw [hx]; omega
        · have hne := ihB x
          dsimp only at hne ⊢
          rw [update_of_ne hx] at hne
          omega

/-- `sac-r8-v1` `SacWalk` corollary: every official stable route for `(x, y x^N)` has `N + 2 ≤ 2 ^ ms.length`. -/
theorem shear_sac_lower_bound {ms : List ℕ} {E : Relators 0}
    (N : ℕ) (hw : SacWalk ms ⟨2, shearPair N⟩ ⟨0, E⟩) :
    N + 2 ≤ 2 ^ ms.length := by
  have hb := sacWalk_wordLen_bound_aux hw rfl 1
  rw [norm_shearPair_one] at hb
  have hpos : 1 ≤ 2 ^ ms.length := Nat.one_le_pow ms.length 2 (by decide)
  omega

/-! ## Section 2: `SL₃(ℤ)` Distortion Barrier (`O(log N)` Elementary Matrix Word Length) -/

def E3 (i j : Fin 3) (v : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun r c => (if r = c then 1 else 0) + (if r = i ∧ c = j then v else 0)

inductive SL3ElemWalk : ℕ → Matrix (Fin 3) (Fin 3) ℤ → Prop where
  | one : SL3ElemWalk 0 1
  | mulPos {k : ℕ} {M : Matrix (Fin 3) (Fin 3) ℤ} {i j : Fin 3} (hij : i ≠ j) :
      SL3ElemWalk k M → SL3ElemWalk (k + 1) (M * E3 i j 1)
  | mulNeg {k : ℕ} {M : Matrix (Fin 3) (Fin 3) ℤ} {i j : Fin 3} (hij : i ≠ j) :
      SL3ElemWalk k M → SL3ElemWalk (k + 1) (M * E3 i j (-1))

theorem sl3ElemWalk_mul {k1 k2 : ℕ} {M1 M2 : Matrix (Fin 3) (Fin 3) ℤ}
    (h1 : SL3ElemWalk k1 M1) (h2 : SL3ElemWalk k2 M2) :
    SL3ElemWalk (k1 + k2) (M1 * M2) := by
  induction h2 with
  | one => simpa using h1
  | @mulPos k M i j hij _ ih =>
    rw [← Matrix.mul_assoc, ← Nat.add_assoc]
    exact .mulPos hij ih
  | @mulNeg k M i j hij _ ih =>
    rw [← Matrix.mul_assoc, ← Nat.add_assoc]
    exact .mulNeg hij ih

def fib3 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib3 (n + 1) + fib3 n

private theorem fib3_add2 (n : ℕ) : fib3 (n + 2) = fib3 (n + 1) + fib3 n := rfl

theorem fib3_ge_pow (k : ℕ) (hk : 1 ≤ k) : 2 ^ (k - 1) ≤ fib3 (2 * k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have hih : 2 ^ m ≤ fib3 (2 * m + 2) := ih (by omega)
      have ha : fib3 (2 * m + 4) = fib3 (2 * m + 3) + fib3 (2 * m + 2) := fib3_add2 (2 * m + 2)
      have hb : fib3 (2 * m + 3) = fib3 (2 * m + 2) + fib3 (2 * m + 1) := fib3_add2 (2 * m + 1)
      have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
      have heq1 : 2 * (m + 1 + 1) = 2 * m + 4 := by omega
      have heq2 : m + 1 + 1 - 1 = m + 1 := by omega
      rw [heq1, heq2, ha, hb, hp]
      omega

def A3Step : Matrix (Fin 3) (Fin 3) ℤ := E3 0 2 1 * E3 2 0 1
def A3InvStep : Matrix (Fin 3) (Fin 3) ℤ := E3 2 0 (-1) * E3 0 2 (-1)

theorem A3Step_mul_A3InvStep : A3Step * A3InvStep = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

theorem A3InvStep_mul_A3Step : A3InvStep * A3Step = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

def A3Pow (k : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := A3Step ^ k
def A3InvPow (k : ℕ) : Matrix (Fin 3) (Fin 3) ℤ := A3InvStep ^ k

theorem sl3_A3Pow (k : ℕ) : SL3ElemWalk (2 * k) (A3Pow k) := by
  induction k with
  | zero => exact .one
  | succ k ih =>
    have h1 : SL3ElemWalk 1 (E3 0 2 1) := by simpa using SL3ElemWalk.mulPos (by decide : (0 : Fin 3) ≠ 2) .one
    have hstep : SL3ElemWalk 2 A3Step := by simpa [A3Step] using SL3ElemWalk.mulPos (by decide : (2 : Fin 3) ≠ 0) h1
    have hmul := sl3ElemWalk_mul ih hstep
    simpa [A3Pow, pow_succ, Nat.mul_succ] using hmul

theorem sl3_A3InvPow (k : ℕ) : SL3ElemWalk (2 * k) (A3InvPow k) := by
  induction k with
  | zero => exact .one
  | succ k ih =>
    have h1 : SL3ElemWalk 1 (E3 2 0 (-1)) := by simpa using SL3ElemWalk.mulNeg (by decide : (2 : Fin 3) ≠ 0) .one
    have hstep : SL3ElemWalk 2 A3InvStep := by simpa [A3InvStep] using SL3ElemWalk.mulNeg (by decide : (0 : Fin 3) ≠ 2) h1
    have hmul := sl3ElemWalk_mul ih hstep
    simpa [A3InvPow, pow_succ, Nat.mul_succ] using hmul

private def mat3 (a b c d : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => a
    | 0, 2 => b
    | 1, 1 => 1
    | 2, 0 => c
    | 2, 2 => d
    | _, _ => 0

private theorem A3Pow_eq_mat3 (k : ℕ) :
    A3Pow k = mat3 (fib3 (2 * k + 1) : ℤ) (fib3 (2 * k) : ℤ) (fib3 (2 * k) : ℤ)
      (if k = 0 then 1 else (fib3 (2 * k - 1) : ℤ)) := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> decide
  | succ k ih =>
    rw [A3Pow, pow_succ]
    change A3Pow k * A3Step = _
    rw [ih]
    cases k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> decide
    | succ m =>
      have hf1 : fib3 (2 * m + 5) = 2 * fib3 (2 * m + 3) + fib3 (2 * m + 2) := by
        have h1 := fib3_add2 (2 * m + 3)
        have h2 := fib3_add2 (2 * m + 2)
        have e1 : 2 * m + 5 = 2 * m + 3 + 2 := by omega
        have e2 : 2 * m + 3 + 1 = 2 * m + 2 + 2 := by omega
        have e3 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
        rw [e1, h1, e2, h2, e3]; omega
      have hf2 : fib3 (2 * m + 4) = fib3 (2 * m + 3) + fib3 (2 * m + 2) := fib3_add2 (2 * m + 2)
      have hf3 : fib3 (2 * m + 3) = fib3 (2 * m + 2) + fib3 (2 * m + 1) := fib3_add2 (2 * m + 1)
      have heq1 : 2 * (m + 1 + 1) + 1 = 2 * m + 5 := by omega
      have heq2 : 2 * (m + 1 + 1) = 2 * m + 4 := by omega
      have heq3 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      have heq4 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have heq5 : 2 * (m + 1) = 2 * m + 2 := by omega
      have heq6 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [heq1, heq3, heq2, heq4, heq6, heq5]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3, A3Step, E3, Matrix.mul_apply, Fin.sum_univ_three] <;> omega

private theorem A3InvPow_mul_A3Pow (k : ℕ) : A3InvPow k * A3Pow k = 1 := by
  induction k with
  | zero => simp [A3InvPow, A3Pow]
  | succ k ih =>
    calc A3InvPow (k + 1) * A3Pow (k + 1)
        = (A3InvStep ^ k * A3InvStep) * (A3Step * A3Step ^ k) := by
          rw [A3InvPow, pow_succ, A3Pow, pow_succ']
      _ = A3InvStep ^ k * (A3InvStep * A3Step) * A3Step ^ k := by simp [Matrix.mul_assoc]
      _ = A3InvPow k * A3Pow k := by rw [A3InvStep_mul_A3Step, Matrix.mul_one]; rfl
      _ = 1 := ih

private theorem A3_fib_det (k : ℕ) :
    (fib3 (2 * k + 1) : ℤ) * (if k = 0 then 1 else (fib3 (2 * k - 1) : ℤ)) -
      (fib3 (2 * k) : ℤ) * (fib3 (2 * k) : ℤ) = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ m =>
      have ha : fib3 (2 * m + 5) = 2 * fib3 (2 * m + 3) + fib3 (2 * m + 2) := by
        have h1 := fib3_add2 (2 * m + 3)
        have h2 := fib3_add2 (2 * m + 2)
        have e1 : 2 * m + 5 = 2 * m + 3 + 2 := by omega
        have e2 : 2 * m + 3 + 1 = 2 * m + 2 + 2 := by omega
        have e3 : 2 * m + 2 + 1 = 2 * m + 3 := by omega
        rw [e1, h1, e2, h2, e3]; omega
      have hb : fib3 (2 * m + 4) = fib3 (2 * m + 3) + fib3 (2 * m + 2) := fib3_add2 (2 * m + 2)
      have hc : fib3 (2 * m + 3) = fib3 (2 * m + 2) + fib3 (2 * m + 1) := fib3_add2 (2 * m + 1)
      have heq1 : 2 * (m + 1 + 1) + 1 = 2 * m + 5 := by omega
      have heq2 : 2 * (m + 1 + 1) = 2 * m + 4 := by omega
      have heq3 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
      have heq4 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have heq5 : 2 * (m + 1) = 2 * m + 2 := by omega
      have heq6 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at ih ⊢
      rw [heq4, heq6, heq5] at ih
      rw [heq1, heq3, heq2]
      have haz : (fib3 (2 * m + 5) : ℤ) = 2 * (fib3 (2 * m + 3) : ℤ) + (fib3 (2 * m + 2) : ℤ) := by exact_mod_cast ha
      have hbz : (fib3 (2 * m + 4) : ℤ) = (fib3 (2 * m + 3) : ℤ) + (fib3 (2 * m + 2) : ℤ) := by exact_mod_cast hb
      have hcz : (fib3 (2 * m + 3) : ℤ) = (fib3 (2 * m + 2) : ℤ) + (fib3 (2 * m + 1) : ℤ) := by exact_mod_cast hc
      rw [haz, hbz]
      nlinarith

private theorem A3InvPow_eq_mat3 (k : ℕ) :
    A3InvPow k = mat3 (if k = 0 then 1 else (fib3 (2 * k - 1) : ℤ)) (-(fib3 (2 * k) : ℤ))
      (-(fib3 (2 * k) : ℤ)) (fib3 (2 * k + 1) : ℤ) := by
  let N := mat3 (if k = 0 then 1 else (fib3 (2 * k - 1) : ℤ)) (-(fib3 (2 * k) : ℤ))
      (-(fib3 (2 * k) : ℤ)) (fib3 (2 * k + 1) : ℤ)
  have hprod : A3Pow k * N = 1 := by
    rw [A3Pow_eq_mat3]
    have hd := A3_fib_det k
    by_cases hk0 : k = 0
    · subst hk0; ext i j; fin_cases i <;> fin_cases j <;> decide
    · simp only [N, if_neg hk0] at hd ⊢
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3, Matrix.mul_apply, Fin.sum_univ_three] <;> linarith
  calc A3InvPow k
      = A3InvPow k * 1 := (Matrix.mul_one _).symm
    _ = A3InvPow k * (A3Pow k * N) := by rw [hprod]
    _ = (A3InvPow k * A3Pow k) * N := (Matrix.mul_assoc _ _ _).symm
    _ = N := by rw [A3InvPow_mul_A3Pow, Matrix.one_mul]

private def uMat3 (a b : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 1, 0 => a
    | 1, 1 => 1
    | 1, 2 => b
    | 2, 2 => 1
    | _, _ => 0

/-- **`SL₃(ℤ)` Shear Matrix Has Word Length `≤ 8k + 4` for `fib(2k)` (`O(log N)`):** -/
theorem SL3_shear_fibonacci_log_length (k : ℕ) :
    let U := A3InvPow k * E3 1 0 1 * A3Pow k
    let Uinv := A3InvPow k * E3 1 0 (-1) * A3Pow k
    let C := U * E3 2 0 1 * Uinv * E3 2 0 (-1)
    C = E3 1 0 (fib3 (2 * k) : ℤ) ∧ SL3ElemWalk (8 * k + 4) C := by
  intro U Uinv C
  constructor
  · change (A3InvPow k * E3 1 0 1 * A3Pow k) * E3 2 0 1 *
        (A3InvPow k * E3 1 0 (-1) * A3Pow k) * E3 2 0 (-1) = E3 1 0 (fib3 (2 * k) : ℤ)
    rw [A3InvPow_eq_mat3, A3Pow_eq_mat3]
    have hd := A3_fib_det k
    set a := (fib3 (2 * k + 1) : ℤ)
    set b := (fib3 (2 * k) : ℤ)
    set d := if k = 0 then (1 : ℤ) else (fib3 (2 * k - 1) : ℤ)
    have hU : mat3 d (-b) (-b) a * E3 1 0 1 * mat3 a b b d = uMat3 a b := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3, uMat3, E3, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
    have hUinv : mat3 d (-b) (-b) a * E3 1 0 (-1) * mat3 a b b d = uMat3 (-a) (-b) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mat3, uMat3, E3, Matrix.mul_apply, Fin.sum_univ_three] <;> nlinarith
    rw [hU, hUinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [uMat3, E3, Matrix.mul_apply, Fin.sum_univ_three]
  · have hA := sl3_A3Pow k
    have hAi := sl3_A3InvPow k
    have hE10p : SL3ElemWalk 1 (E3 1 0 1) := by simpa using SL3ElemWalk.mulPos (by decide : (1 : Fin 3) ≠ 0) .one
    have hE10n : SL3ElemWalk 1 (E3 1 0 (-1)) := by simpa using SL3ElemWalk.mulNeg (by decide : (1 : Fin 3) ≠ 0) .one
    have hE20p : SL3ElemWalk 1 (E3 2 0 1) := by simpa using SL3ElemWalk.mulPos (by decide : (2 : Fin 3) ≠ 0) .one
    have hE20n : SL3ElemWalk 1 (E3 2 0 (-1)) := by simpa using SL3ElemWalk.mulNeg (by decide : (2 : Fin 3) ≠ 0) .one
    have hU : SL3ElemWalk (2 * k + 1 + 2 * k) U :=
      sl3ElemWalk_mul (sl3ElemWalk_mul hAi hE10p) hA
    have hUinv : SL3ElemWalk (2 * k + 1 + 2 * k) Uinv :=
      sl3ElemWalk_mul (sl3ElemWalk_mul hAi hE10n) hA
    have hC := sl3ElemWalk_mul (sl3ElemWalk_mul (sl3ElemWalk_mul hU hE20p) hUinv) hE20n
    have hlen : 2 * k + 1 + 2 * k + 1 + (2 * k + 1 + 2 * k) + 1 = 8 * k + 4 := by omega
    rwa [hlen] at hC

/-! ## Section 3: Constructive All-`h`, All-`N` `SLStableWalkRanked` Realization of `S2` (`fRec`) -/

private theorem sl_rep_mulRight {r : ℕ} (i j : Fin r) (hij : i ≠ j) (s : Bool) (n : ℕ)
    (R : Relators r) :
    SLStableWalkRanked n r ⟨r, R⟩
      ⟨r, update R i (R i * (if s then R j else (R j)⁻¹) ^ n)⟩ := by
  induction n generalizing R with
  | zero =>
    simpa [update_eq_self] using SLStableWalkRanked.nil (P := ⟨r, R⟩) (le_refl r)
  | succ n ih =>
    let D := if s then R j else (R j)⁻¹
    have h1 : SLStableWalkRanked 1 r ⟨r, R⟩ ⟨r, update R i (R i * D)⟩ := by
      cases s
      · exact .cons (le_refl r) (.mulInv R i j hij) (.nil (le_refl r))
      · exact .cons (le_refl r) (.mulPos R i j hij) (.nil (le_refl r))
    have hrest := ih (update R i (R i * D))
    have hDj : update R i (R i * D) j = R j := update_of_ne hij.symm _ _
    have hupdate : update (update R i (R i * D)) i
        (update R i (R i * D) i * (if s then update R i (R i * D) j else (update R i (R i * D) j)⁻¹) ^ n) =
        update R i (R i * D ^ (n + 1)) := by
      funext x
      by_cases hx : x = i
      · rw [hx, update_self, update_self, update_self, hDj]
        dsimp only [D]
        rw [pow_succ', mul_assoc]
      · rw [update_of_ne hx, update_of_ne hx, update_of_ne hx]
    rw [hupdate] at hrest
    have happ := slWalk_append h1 hrest
    rwa [Nat.add_comm 1 n] at happ

private theorem sl_rep_mulInv_conjNeg {r : ℕ} (i z : Fin r) (hiz : i ≠ z)
    (q : ℕ) (D : Word r) (R : Relators r) (hRz : R z = FreeGroup.of z * D⁻¹) :
    SLStableWalkRanked (2 * q) r ⟨r, R⟩
      ⟨r, update R i ((FreeGroup.of z)⁻¹ ^ q * R i * D ^ q)⟩ := by
  induction q generalizing R with
  | zero =>
    simpa [update_eq_self] using SLStableWalkRanked.nil (P := ⟨r, R⟩) (le_refl r)
  | succ q ih =>
    have hs1 : SLStableWalkRanked 1 r ⟨r, R⟩ ⟨r, update R i (R i * (R z)⁻¹)⟩ :=
      .cons (le_refl r) (.mulInv R i z hiz) (.nil (le_refl r))
    have hs2 : SLStableWalkRanked 1 r ⟨r, update R i (R i * (R z)⁻¹)⟩
        ⟨r, update R i ((FreeGroup.of z)⁻¹ * R i * D)⟩ := by
      have heq : update (update R i (R i * (R z)⁻¹)) i
          ((FreeGroup.of z)⁻¹ * update R i (R i * (R z)⁻¹) i * FreeGroup.of z) =
          update R i ((FreeGroup.of z)⁻¹ * R i * D) := by
        funext x
        by_cases hx : x = i
        · rw [hx, update_self, update_self, update_self, hRz, mul_inv_rev, inv_inv]
          group
        · rw [update_of_ne hx, update_of_ne hx, update_of_ne hx]
      rw [← heq]
      exact .cons (le_refl r) (.conjNeg _ i z) (.nil (le_refl r))
    have hstep : SLStableWalkRanked 2 r ⟨r, R⟩
        ⟨r, update R i ((FreeGroup.of z)⁻¹ * R i * D)⟩ :=
      slWalk_append hs1 hs2
    have hRz' : update R i ((FreeGroup.of z)⁻¹ * R i * D) z = FreeGroup.of z * D⁻¹ := by
      rw [update_of_ne hiz.symm, hRz]
    have hrest := ih (update R i ((FreeGroup.of z)⁻¹ * R i * D)) hRz'
    have hup : update (update R i ((FreeGroup.of z)⁻¹ * R i * D)) i
        ((FreeGroup.of z)⁻¹ ^ q * update R i ((FreeGroup.of z)⁻¹ * R i * D) i * D ^ q) =
        update R i ((FreeGroup.of z)⁻¹ ^ (q + 1) * R i * D ^ (q + 1)) := by
      funext x
      by_cases hx : x = i
      · rw [hx, update_self, update_self, update_self]
        calc (FreeGroup.of z)⁻¹ ^ q * ((FreeGroup.of z)⁻¹ * R i * D) * D ^ q
            = ((FreeGroup.of z)⁻¹ ^ q * (FreeGroup.of z)⁻¹) * R i * (D * D ^ q) := by
              simp only [mul_assoc]
          _ = (FreeGroup.of z)⁻¹ ^ (q + 1) * R i * D ^ (q + 1) := by
              rw [← pow_succ, ← pow_succ']
      · rw [update_of_ne hx, update_of_ne hx, update_of_ne hx]
    rw [hup] at hrest
    simpa [Nat.mul_succ, Nat.add_comm] using slWalk_append hstep hrest

private theorem foldl_min_eq_init_or_mem (init : ℕ) (xs : List ℕ) :
    xs.foldl min init = init ∨ ∃ y ∈ xs, xs.foldl min init = y := by
  induction xs generalizing init with
  | nil => left; rfl
  | cons x xs ih =>
    rcases ih (min init x) with h0 | ⟨y, hy, heq⟩
    · by_cases hix : init ≤ x
      · left; rw [List.foldl_cons, h0, Nat.min_eq_left hix]
      · right; exact ⟨x, by simp, by rw [List.foldl_cons, h0, Nat.min_eq_right (by omega)]⟩
    · right; exact ⟨y, by simp [hy], heq⟩

private theorem stabilize_last_update {r : ℕ} (R : Relators r) (i : Fin r) (w : Word r) :
    AC.stabilize (update R i w) (Fin.last r) (Fin.last r) =
      update (AC.stabilize R (Fin.last r) (Fin.last r)) ((Fin.last r).succAbove i)
        (FreeGroup.map (Fin.last r).succAbove w) := by
  funext x
  refine Fin.succAboveCases (Fin.last r) ?_ ?_ x
  · have hne : Fin.last r ≠ (Fin.last r).succAbove i := (Fin.succAbove_ne (Fin.last r) i).symm
    simp [AC.stabilize, update_of_ne hne]
  · intro k
    simp only [AC.stabilize]
    by_cases hk : k = i
    · rw [hk, Fin.insertNth_apply_succAbove, update_self, update_self]
    · have hne : (Fin.last r).succAbove k ≠ (Fin.last r).succAbove i :=
        fun h => hk (Fin.succAbove_right_injective h)
      rw [Fin.insertNth_apply_succAbove, update_of_ne hk, update_of_ne hne, Fin.insertNth_apply_succAbove]

/-- Shared 7-stage macro division assembler for `N = q * m + rem`. -/
private theorem macro_step_assemble {r maxRank m q rem s1 s2 s3 s4 : ℕ}
    (hrank : r + 1 ≤ maxRank) (R : Relators r) (i j : Fin r) (hij : i ≠ j) (s : Bool)
    (w1 : let z := Fin.last r
          let R1 := AC.stabilize R z z
          let j1 := z.succAbove j
          let D1 := if s then R1 j1 else (R1 j1)⁻¹
          SLStableWalkRanked s1 maxRank ⟨r + 1, R1⟩ ⟨r + 1, update R1 z (FreeGroup.of z * D1⁻¹ ^ m)⟩)
    (w2 : let z := Fin.last r
          let i1 := z.succAbove i
          let j1 := z.succAbove j
          let R1 := AC.stabilize R z z
          let D1 := if s then R1 j1 else (R1 j1)⁻¹
          let R2 := update R1 z (FreeGroup.of z * D1⁻¹ ^ m)
          let R3 := update R2 i1 ((FreeGroup.of z)⁻¹ ^ q * R2 i1 * (D1 ^ m) ^ q)
          SLStableWalkRanked s2 maxRank ⟨r + 1, R3⟩
            ⟨r + 1, update R3 i1 (R3 i1 * (if s then R3 j1 else (R3 j1)⁻¹) ^ rem)⟩)
    (w3 : let z := Fin.last r
          let i1 := z.succAbove i
          let j1 := z.succAbove j
          let R1 := AC.stabilize R z z
          let D1 := if s then R1 j1 else (R1 j1)⁻¹
          let R2 := update R1 z (FreeGroup.of z * D1⁻¹ ^ m)
          let R3 := update R2 i1 ((FreeGroup.of z)⁻¹ ^ q * R2 i1 * (D1 ^ m) ^ q)
          let R4 := update R3 i1 (R3 i1 * (if s then R3 j1 else (R3 j1)⁻¹) ^ rem)
          SLStableWalkRanked s3 maxRank ⟨r + 1, R4⟩
            ⟨r + 1, update R4 z (R4 z * (if s then R4 j1 else (R4 j1)⁻¹) ^ m)⟩)
    (w4 : let z := Fin.last r
          let i1 := z.succAbove i
          let j1 := z.succAbove j
          let R1 := AC.stabilize R z z
          let D1 := if s then R1 j1 else (R1 j1)⁻¹
          let R2 := update R1 z (FreeGroup.of z * D1⁻¹ ^ m)
          let R3 := update R2 i1 ((FreeGroup.of z)⁻¹ ^ q * R2 i1 * (D1 ^ m) ^ q)
          let R4 := update R3 i1 (R3 i1 * (if s then R3 j1 else (R3 j1)⁻¹) ^ rem)
          let R5 := update R4 z (R4 z * (if s then R4 j1 else (R4 j1)⁻¹) ^ m)
          let R6 := update R5 i1 (R5 i1)⁻¹
          SLStableWalkRanked s4 maxRank ⟨r + 1, R6⟩
            ⟨r + 1, update R6 i1 (R6 i1 * (R6 z)⁻¹ ^ q)⟩) :
    SLStableWalkRanked (1 + (s1 + (2 * q + (s2 + (s3 + (1 + (s4 + (1 + 1)))))))) maxRank ⟨r, R⟩
      ⟨r, update R i (R i * (if s then R j else (R j)⁻¹) ^ (q * m + rem))⟩ := by
  let z := Fin.last r
  let i1 := z.succAbove i
  let j1 := z.succAbove j
  have hij1 : i1 ≠ j1 := fun h => hij (Fin.succAbove_right_injective h)
  have hiz : i1 ≠ z := Fin.succAbove_ne z i
  have hjz : j1 ≠ z := Fin.succAbove_ne z j
  let R1 := AC.stabilize R z z
  let D1 := if s then R1 j1 else (R1 j1)⁻¹
  let R2 := update R1 z (FreeGroup.of z * D1⁻¹ ^ m)
  let R3 := update R2 i1 ((FreeGroup.of z)⁻¹ ^ q * R2 i1 * (D1 ^ m) ^ q)
  let R4 := update R3 i1 (R3 i1 * (if s then R3 j1 else (R3 j1)⁻¹) ^ rem)
  let R5 := update R4 z (R4 z * (if s then R4 j1 else (R4 j1)⁻¹) ^ m)
  let R6 := update R5 i1 (R5 i1)⁻¹
  let R7 := update R6 i1 (R6 i1 * (R6 z)⁻¹ ^ q)
  let R8 := update R7 i1 (R7 i1)⁻¹
  let D0 := if s then R j else (R j)⁻¹
  let Rfin := update R i (R i * D0 ^ (q * m + rem))
  have hr0 : r ≤ maxRank := Nat.le_trans (Nat.le_succ r) hrank
  have w0 : SLStableWalkRanked 1 maxRank ⟨r, R⟩ ⟨r + 1, R1⟩ :=
    .cons hr0 (.stabLast R) (.nil hrank)
  have w_loop : SLStableWalkRanked (2 * q) maxRank ⟨r + 1, R2⟩ ⟨r + 1, R3⟩ := by
    have hR2z : R2 z = FreeGroup.of z * (D1 ^ m)⁻¹ := by simp [R2, D1, inv_pow]
    exact slWalk_mono_rank hrank (sl_rep_mulInv_conjNeg i1 z hiz q (D1 ^ m) R2 hR2z)
  have hR2j : R2 j1 = R1 j1 := update_of_ne hjz _ _
  have hR3j : R3 j1 = R1 j1 := (update_of_ne hij1.symm _ _).trans hR2j
  have hR4j : R4 j1 = R1 j1 := (update_of_ne hij1.symm _ _).trans hR3j
  have hR3i : R3 i1 = (FreeGroup.of z)⁻¹ ^ q * R1 i1 * (D1 ^ m) ^ q := by
    dsimp only [R3]; rw [update_self]; exact congrArg (fun t => (FreeGroup.of z)⁻¹ ^ q * t * (D1 ^ m) ^ q) (update_of_ne hiz _ _)
  have hR4i : R4 i1 = (FreeGroup.of z)⁻¹ ^ q * R1 i1 * D1 ^ (q * m + rem) := by
    dsimp only [R4]; rw [update_self, hR3i, hR3j]
    change _ * D1 ^ rem = _
    rw [← pow_mul, mul_comm m q, mul_assoc ((FreeGroup.of z)⁻¹ ^ q * R1 i1), ← pow_add]
  have hR4z : R4 z = FreeGroup.of z * D1⁻¹ ^ m := by
    have h43 : R4 z = R3 z := update_of_ne hiz.symm _ _
    have h32 : R3 z = R2 z := update_of_ne hiz.symm _ _
    rw [h43, h32]; exact update_self z _ R1
  have hR5z : R5 z = FreeGroup.of z := by
    dsimp only [R5]; rw [update_self, hR4z, hR4j]
    change FreeGroup.of z * D1⁻¹ ^ m * D1 ^ m = FreeGroup.of z
    rw [inv_pow, mul_assoc, inv_mul_cancel, mul_one]
  have w5 : SLStableWalkRanked 1 maxRank ⟨r + 1, R5⟩ ⟨r + 1, R6⟩ :=
    .cons hrank (.inv R5 i1) (.nil hrank)
  have hR6z : R6 z = FreeGroup.of z := (update_of_ne hiz.symm _ _).trans hR5z
  have w7 : SLStableWalkRanked 1 maxRank ⟨r + 1, R7⟩ ⟨r + 1, R8⟩ :=
    .cons hrank (.inv R7 i1) (.nil hrank)
  have hD1 : D1 = FreeGroup.map z.succAbove D0 := by
    cases s <;> simp [D1, D0, R1, j1, AC.stabilize, map_inv]
  have hR8_eq : R8 = AC.stabilize Rfin z z := by
    rw [stabilize_last_update]
    funext x
    by_cases hx : x = i1
    · rw [hx]
      have hRi1 : R1 i1 = FreeGroup.map z.succAbove (R i) := by simp [R1, i1, AC.stabilize]
      have hR5i : R5 i1 = R4 i1 := update_of_ne hiz _ _
      have hR6i : R6 i1 = (R4 i1)⁻¹ := by dsimp only [R6]; rw [update_self, hR5i]
      have hR7i : R7 i1 = (R4 i1)⁻¹ * (FreeGroup.of z)⁻¹ ^ q := by
        dsimp only [R7]; rw [update_self, hR6i, hR6z]
      have hR8i : R8 i1 = ((R4 i1)⁻¹ * (FreeGroup.of z)⁻¹ ^ q)⁻¹ := by
        dsimp only [R8]; rw [update_self, hR7i]
      rw [hR8i, hR4i, update_self]
      have hinv_cancel : ((FreeGroup.of z)⁻¹ ^ q * R1 i1 * D1 ^ (q * m + rem))⁻¹ * (FreeGroup.of z)⁻¹ ^ q =
          (R1 i1 * D1 ^ (q * m + rem))⁻¹ := by
        rw [mul_inv_rev, mul_inv_rev, inv_pow, inv_inv, mul_assoc, mul_assoc, ← inv_pow]
        simp
      rw [hinv_cancel, inv_inv, map_mul, map_pow, ← hRi1, ← hD1]
    · by_cases hxz : x = z
      · rw [hxz]
        have h87 : R8 z = R7 z := update_of_ne hiz.symm _ _
        have h76 : R7 z = R6 z := update_of_ne hiz.symm _ _
        rw [h87, h76, hR6z, update_of_ne hiz.symm]
        simp [AC.stabilize, z]
      · have h87 : R8 x = R7 x := update_of_ne hx _ _
        have h76 : R7 x = R6 x := update_of_ne hx _ _
        have h65 : R6 x = R5 x := update_of_ne hx _ _
        have h54 : R5 x = R4 x := update_of_ne hxz _ _
        have h43 : R4 x = R3 x := update_of_ne hx _ _
        have h32 : R3 x = R2 x := update_of_ne hx _ _
        have h21 : R2 x = R1 x := update_of_ne hxz _ _
        rw [h87, h76, h65, h54, h43, h32, h21, update_of_ne hx]
  have w8 : SLStableWalkRanked 1 maxRank ⟨r + 1, R8⟩ ⟨r, Rfin⟩ := by
    rw [hR8_eq]
    exact .cons hrank (.destab Rfin z z) (.nil hr0)
  exact slWalk_append w0 (slWalk_append w1 (slWalk_append w_loop
    (slWalk_append w2 (slWalk_append w3 (slWalk_append w5 (slWalk_append w4 (slWalk_append w7 w8)))))))

/-- **Constructive `S2` Realization:** for every `h, N, r : ℕ`, `i ≠ j : Fin r`, and `s : Bool`,
there is an explicit `SLStableWalkRanked` of length `≤ fRec h N` at peak rank `r + h`. -/
theorem powerShift_fRec_realized :
    ∀ (h N r : ℕ) (R : Relators r) (i j : Fin r) (_ : i ≠ j) (s : Bool),
      ∃ steps : ℕ, steps ≤ fRec h N ∧
        SLStableWalkRanked steps (r + h) ⟨r, R⟩
          ⟨r, update R i (R i * (if s then R j else (R j)⁻¹) ^ N)⟩
  | 0, N, r, R, i, j, hij, s =>
    ⟨N, le_refl N, sl_rep_mulRight i j hij s N R⟩
  | h + 1, 0, r, R, i, j, _, _ =>
    ⟨0, Nat.zero_le _, by simpa [update_eq_self] using SLStableWalkRanked.nil (P := ⟨r, R⟩) (Nat.le_add_right r (h + 1))⟩
  | h + 1, N + 1, r, R, i, j, hij, s => by
    let xs := (List.range N).map (fun k =>
      let m := k + 1
      let q := (N + 1) / m
      let rem := (N + 1) % m
      2 * fRec h m + 2 * q + fRec h q + fRec h rem + 4)
    have hdef : fRec (h + 1) (N + 1) = xs.foldl min (N + 1) := rfl
    rcases foldl_min_eq_init_or_mem (N + 1) xs with h0 | ⟨y, hy, heq⟩
    · have hdir := sl_rep_mulRight i j hij s (N + 1) R
      refine ⟨N + 1, by rw [hdef, h0], slWalk_mono_rank (Nat.le_add_right r (h + 1)) hdir⟩
    · rw [List.mem_map] at hy
      obtain ⟨k, _, rfl⟩ := hy
      let m := k + 1
      let q := (N + 1) / m
      let rem := (N + 1) % m
      have hdiv : q * m + rem = N + 1 := by
        have hdm := Nat.div_add_mod (N + 1) m
        dsimp [q, rem]
        rw [mul_comm] at hdm
        exact hdm
      let z := Fin.last r
      let i1 := z.succAbove i
      let j1 := z.succAbove j
      have hij1 : i1 ≠ j1 := fun h => hij (Fin.succAbove_right_injective h)
      have hiz : i1 ≠ z := Fin.succAbove_ne z i
      have hjz : j1 ≠ z := Fin.succAbove_ne z j
      have hzj : z ≠ j1 := hjz.symm
      let R1 := AC.stabilize R z z
      let D1 := if s then R1 j1 else (R1 j1)⁻¹
      obtain ⟨s1, hs1, w1⟩ := powerShift_fRec_realized h m (r + 1) R1 z j1 hzj (!s)
      have w1' : SLStableWalkRanked s1 (r + (h + 1)) ⟨r + 1, R1⟩
          ⟨r + 1, update R1 z (FreeGroup.of z * D1⁻¹ ^ m)⟩ := by
        have hR1z : R1 z = FreeGroup.of z := by simp [R1, z, AC.stabilize]
        have hsbool : (if !s then R1 j1 else (R1 j1)⁻¹) ^ m = D1⁻¹ ^ m := by
          cases s <;> simp [D1, inv_pow]
        have w1r := slWalk_mono_rank (show r + 1 + h ≤ r + (h + 1) by omega) w1
        rw [hR1z, hsbool] at w1r
        exact w1r
      let R2 := update R1 z (FreeGroup.of z * D1⁻¹ ^ m)
      let R3 := update R2 i1 ((FreeGroup.of z)⁻¹ ^ q * R2 i1 * (D1 ^ m) ^ q)
      obtain ⟨s2, hs2, w2⟩ := powerShift_fRec_realized h rem (r + 1) R3 i1 j1 hij1 s
      have w2' := slWalk_mono_rank (show r + 1 + h ≤ r + (h + 1) by omega) w2
      let R4 := update R3 i1 (R3 i1 * (if s then R3 j1 else (R3 j1)⁻¹) ^ rem)
      obtain ⟨s3, hs3, w3⟩ := powerShift_fRec_realized h m (r + 1) R4 z j1 hzj s
      have w3' := slWalk_mono_rank (show r + 1 + h ≤ r + (h + 1) by omega) w3
      let R5 := update R4 z (R4 z * (if s then R4 j1 else (R4 j1)⁻¹) ^ m)
      let R6 := update R5 i1 (R5 i1)⁻¹
      obtain ⟨s4, hs4, w4⟩ := powerShift_fRec_realized h q (r + 1) R6 i1 z hiz false
      have w4' : SLStableWalkRanked s4 (r + (h + 1)) ⟨r + 1, R6⟩
          ⟨r + 1, update R6 i1 (R6 i1 * (R6 z)⁻¹ ^ q)⟩ :=
        slWalk_mono_rank (show r + 1 + h ≤ r + (h + 1) by omega) w4
      have wfull := macro_step_assemble (show r + 1 ≤ r + (h + 1) by omega) R i j hij s w1' w2' w3' w4'
      rw [hdiv] at wfull
      refine ⟨1 + (s1 + (2 * q + (s2 + (s3 + (1 + (s4 + (1 + 1))))))), ?_, wfull⟩
      rw [hdef, heq]
      dsimp only [m, q, rem] at hs1 hs2 hs3 hs4 ⊢
      omega

theorem shear_fRec_realized (h N : ℕ) :
    ∃ steps : ℕ, steps ≤ fRec h N + 2 ∧
      SLStableWalkRanked steps (2 + h) ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩ := by
  obtain ⟨s, hs, hw⟩ := powerShift_fRec_realized h N 2 (shearPair N) 1 0 (by decide) false
  have hfin : update (shearPair N) 1
      (shearPair N 1 * (if false then shearPair N 0 else (shearPair N 0)⁻¹) ^ N) = AC.standard 2 := by
    funext k
    fin_cases k <;> simp [shearPair, AC.standard, mul_assoc]
  rw [hfin] at hw
  have hd1 : SLStableStep ⟨2, AC.standard 2⟩ ⟨1, AC.standard 1⟩ := by
    have hs1 : AC.stabilize (AC.standard 1) (1 : Fin 2) (1 : Fin 2) = AC.standard 2 := by
      funext k; fin_cases k <;> rfl
    rw [← hs1]; exact .destab (AC.standard 1) 1 1
  have hd0 : SLStableStep ⟨1, AC.standard 1⟩ ⟨0, AC.standard 0⟩ := by
    have hs0 : AC.stabilize (AC.standard 0) (0 : Fin 1) (0 : Fin 1) = AC.standard 1 := by
      funext k; fin_cases k; rfl
    rw [← hs0]; exact .destab (AC.standard 0) 0 0
  have htail : SLStableWalkRanked 2 (2 + h) ⟨2, AC.standard 2⟩ ⟨0, AC.standard 0⟩ :=
    .cons (show 2 ≤ 2 + h by omega) hd1
      (.cons (show 1 ≤ 2 + h by omega) hd0 (.nil (Nat.zero_le (2 + h))))
  exact ⟨s + 2, by omega, slWalk_append hw htail⟩

theorem shear_sac_r8_v1_h6_realized (h : ℕ) (hh : h ≤ 6) (N : ℕ) :
    ∃ ms : List ℕ, ms.length ≤ fRec h N + 2 ∧
      SacWalk ms ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩ := by
  obtain ⟨s, hs, hw⟩ := shear_fRec_realized h N
  obtain ⟨ms, hlen, hsac⟩ := sacWalk_of_slWalk_le8 (by omega) hw
  exact ⟨ms, by omega, hsac⟩

/-! ## Section 4: Base-`B` Horner Construction (`O(2^h · N^{1/(h+1)})`) & `2^{O(√log N)}` Upper Bound -/

def loadPowCost : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, B => B
  | k + 2, B => 2 * loadPowCost (k + 1) B + 3 * B + 4

theorem loadPowCost_bound (k B : ℕ) (hk : 1 ≤ k) :
    loadPowCost k B + 3 * B + 4 ≤ 2 ^ (k + 1) * (B + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp [loadPowCost]
      omega
    | succ m =>
      have ih1 := ih (by omega)
      change loadPowCost (m + 1) B + 3 * B + 4 ≤ 2 ^ (m + 2) * (B + 1) at ih1
      change 2 * loadPowCost (m + 1) B + 3 * B + 4 + 3 * B + 4 ≤ 2 ^ (m + 3) * (B + 1)
      have hmul2 : 2 ^ (m + 3) * (B + 1) = 2 * (2 ^ (m + 2) * (B + 1)) := by
        rw [show m + 3 = (m + 2) + 1 by omega, Nat.pow_succ]; ring
      omega

/-- Exact Base-`B` power macro: shifts `R i` by `D^{s · B^k}` for `k ≥ 1` at peak rank
`r + (k - 1)` in at most `loadPowCost k B` moves. -/
theorem powerShift_powB_realized :
    ∀ (k B r : ℕ) (_ : 1 ≤ k) (R : Relators r) (i j : Fin r) (_ : i ≠ j) (s : Bool),
      ∃ steps : ℕ, steps ≤ loadPowCost k B ∧
        SLStableWalkRanked steps (r + (k - 1)) ⟨r, R⟩
          ⟨r, update R i (R i * (if s then R j else (R j)⁻¹) ^ (B ^ k))⟩
  | 0, _, _, hk, _, _, _, _, _ => by omega
  | 1, B, r, _, R, i, j, hij, s => by
    rw [pow_one]
    exact ⟨B, le_refl B, sl_rep_mulRight i j hij s B R⟩
  | k + 2, B, r, _, R, i, j, hij, s => by
    let z := Fin.last r
    let i1 := z.succAbove i
    let j1 := z.succAbove j
    have hij1 : i1 ≠ j1 := fun h => hij (Fin.succAbove_right_injective h)
    have hiz : i1 ≠ z := Fin.succAbove_ne z i
    have hjz : j1 ≠ z := Fin.succAbove_ne z j
    have hzj : z ≠ j1 := hjz.symm
    let R1 := AC.stabilize R z z
    let D1 := if s then R1 j1 else (R1 j1)⁻¹
    let P := B ^ (k + 1)
    obtain ⟨s1, hs1, w1⟩ := powerShift_powB_realized (k + 1) B (r + 1) (by omega) R1 z j1 hzj (!s)
    have w1' : SLStableWalkRanked s1 (r + (k + 1)) ⟨r + 1, R1⟩
        ⟨r + 1, update R1 z (FreeGroup.of z * D1⁻¹ ^ P)⟩ := by
      have hR1z : R1 z = FreeGroup.of z := by simp [R1, z, AC.stabilize]
      have hsbool : (if !s then R1 j1 else (R1 j1)⁻¹) ^ P = D1⁻¹ ^ P := by
        cases s <;> simp [D1, inv_pow]
      have w1r := slWalk_mono_rank (show r + 1 + (k + 1 - 1) ≤ r + (k + 1) by omega) w1
      rw [hR1z, hsbool] at w1r
      exact w1r
    let R2 := update R1 z (FreeGroup.of z * D1⁻¹ ^ P)
    let R3 := update R2 i1 ((FreeGroup.of z)⁻¹ ^ B * R2 i1 * (D1 ^ P) ^ B)
    let R4 := update R3 i1 (R3 i1 * (if s then R3 j1 else (R3 j1)⁻¹) ^ 0)
    have hR4_eq : R4 = R3 := by simp [R4, update_eq_self]
    have w2' : SLStableWalkRanked 0 (r + (k + 1)) ⟨r + 1, R3⟩ ⟨r + 1, R4⟩ := by
      rw [hR4_eq]
      exact .nil (show r + 1 ≤ r + (k + 1) by omega)
    obtain ⟨s3, hs3, w3⟩ := powerShift_powB_realized (k + 1) B (r + 1) (by omega) R4 z j1 hzj s
    have w3' := slWalk_mono_rank (show r + 1 + (k + 1 - 1) ≤ r + (k + 1) by omega) w3
    let R5 := update R4 z (R4 z * (if s then R4 j1 else (R4 j1)⁻¹) ^ P)
    let R6 := update R5 i1 (R5 i1)⁻¹
    have w4' : SLStableWalkRanked B (r + (k + 1)) ⟨r + 1, R6⟩
        ⟨r + 1, update R6 i1 (R6 i1 * (R6 z)⁻¹ ^ B)⟩ := by
      have hw := sl_rep_mulRight i1 z hiz false B R6
      simpa using slWalk_mono_rank (show r + 1 ≤ r + (k + 1) by omega) hw
    have wfull := macro_step_assemble (show r + 1 ≤ r + (k + 1) by omega) R i j hij s w1' w2' w3' w4'
    have hpow_eq : B * P + 0 = B ^ (k + 2) := by
      dsimp only [P]; rw [add_zero, ← pow_succ']
    rw [hpow_eq] at wfull
    have hrank_eq : r + (k + 2 - 1) = r + (k + 1) := by omega
    rw [hrank_eq]
    refine ⟨1 + (s1 + (2 * B + (0 + (s3 + (1 + (B + (1 + 1))))))), ?_, wfull⟩
    have hL : loadPowCost (k + 2) B = 2 * loadPowCost (k + 1) B + 3 * B + 4 := rfl
    omega

/-- **Horner Base-`B` Power-Shift (`O(2^h · B)` moves for all `N < B^(h+1)`):**
improves the `S2` constant from `3 * 5^h - 2` down to `2^(h + 3) * (B + 1)`. -/
theorem horner_powerShift_realized :
    ∀ (h B N r : ℕ) (_ : 1 ≤ B) (_ : N < B ^ (h + 1)) (R : Relators r) (i j : Fin r)
      (_ : i ≠ j) (s : Bool),
      ∃ steps : ℕ, steps ≤ 2 ^ (h + 3) * (B + 1) ∧
        SLStableWalkRanked steps (r + h) ⟨r, R⟩
          ⟨r, update R i (R i * (if s then R j else (R j)⁻¹) ^ N)⟩
  | 0, B, N, r, _, hN, R, i, j, hij, s => by
    have hN1 : N ≤ 2 ^ 3 * (B + 1) := by
      have : N < B := by simpa using hN
      omega
    exact ⟨N, hN1, sl_rep_mulRight i j hij s N R⟩
  | h + 1, B, N, r, hB, hN, R, i, j, hij, s => by
    let P := B ^ (h + 1)
    have hPpos : 0 < P := Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))
    let q := N / P
    let rem := N % P
    have hq_lt : q < B := by
      have : N < B * P := by simpa [P, pow_succ'] using hN
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm] at this)
    have hrem_lt : rem < B ^ (h + 1) := Nat.mod_lt N hPpos
    have hdiv : q * P + rem = N := by
      have hdm := Nat.div_add_mod N P
      dsimp [q, rem]
      rw [mul_comm] at hdm
      exact hdm
    let z := Fin.last r
    let i1 := z.succAbove i
    let j1 := z.succAbove j
    have hij1 : i1 ≠ j1 := fun h => hij (Fin.succAbove_right_injective h)
    have hiz : i1 ≠ z := Fin.succAbove_ne z i
    have hjz : j1 ≠ z := Fin.succAbove_ne z j
    have hzj : z ≠ j1 := hjz.symm
    let R1 := AC.stabilize R z z
    let D1 := if s then R1 j1 else (R1 j1)⁻¹
    obtain ⟨s1, hs1, w1⟩ := powerShift_powB_realized (h + 1) B (r + 1) (by omega) R1 z j1 hzj (!s)
    have w1' : SLStableWalkRanked s1 (r + (h + 1)) ⟨r + 1, R1⟩
        ⟨r + 1, update R1 z (FreeGroup.of z * D1⁻¹ ^ P)⟩ := by
      have hR1z : R1 z = FreeGroup.of z := by simp [R1, z, AC.stabilize]
      have hsbool : (if !s then R1 j1 else (R1 j1)⁻¹) ^ P = D1⁻¹ ^ P := by
        cases s <;> simp [D1, inv_pow]
      have w1r := slWalk_mono_rank (show r + 1 + (h + 1 - 1) ≤ r + (h + 1) by omega) w1
      rw [hR1z, hsbool] at w1r
      exact w1r
    let R2 := update R1 z (FreeGroup.of z * D1⁻¹ ^ P)
    let R3 := update R2 i1 ((FreeGroup.of z)⁻¹ ^ q * R2 i1 * (D1 ^ P) ^ q)
    obtain ⟨s_rem, hs_rem, w_rem⟩ :=
      horner_powerShift_realized h B rem (r + 1) hB hrem_lt R3 i1 j1 hij1 s
    have w2' := slWalk_mono_rank (show r + 1 + h ≤ r + (h + 1) by omega) w_rem
    let R4 := update R3 i1 (R3 i1 * (if s then R3 j1 else (R3 j1)⁻¹) ^ rem)
    obtain ⟨s3, hs3, w3⟩ := powerShift_powB_realized (h + 1) B (r + 1) (by omega) R4 z j1 hzj s
    have w3' := slWalk_mono_rank (show r + 1 + (h + 1 - 1) ≤ r + (h + 1) by omega) w3
    let R5 := update R4 z (R4 z * (if s then R4 j1 else (R4 j1)⁻¹) ^ P)
    let R6 := update R5 i1 (R5 i1)⁻¹
    have w4' : SLStableWalkRanked q (r + (h + 1)) ⟨r + 1, R6⟩
        ⟨r + 1, update R6 i1 (R6 i1 * (R6 z)⁻¹ ^ q)⟩ :=
      slWalk_mono_rank (show r + 1 ≤ r + (h + 1) by omega) (sl_rep_mulRight i1 z hiz false q R6)
    have wfull := macro_step_assemble (show r + 1 ≤ r + (h + 1) by omega) R i j hij s w1' w2' w3' w4'
    rw [hdiv] at wfull
    have hL : loadPowCost (h + 1) B + 3 * B + 4 ≤ 2 ^ (h + 2) * (B + 1) :=
      loadPowCost_bound (h + 1) B (by omega)
    have hpow2 : 2 * (2 ^ (h + 2) * (B + 1)) = 2 ^ (h + 3) * (B + 1) := by
      rw [Nat.pow_succ]; ring
    have hpow3 : 2 ^ (h + 4) * (B + 1) = 2 * (2 ^ (h + 3) * (B + 1)) := by
      rw [Nat.pow_succ]; ring
    refine ⟨1 + (s1 + (2 * q + (s_rem + (s3 + (1 + (q + (1 + 1))))))), ?_, wfull⟩
    have hq_le : 3 * q ≤ 3 * B := by omega
    have hs13 : s1 + s3 ≤ 2 * loadPowCost (h + 1) B := by omega
    have h13_bound : s1 + s3 + 3 * q + 4 ≤ 2 ^ (h + 3) * (B + 1) := by omega
    calc 1 + (s1 + (2 * q + (s_rem + (s3 + (1 + (q + (1 + 1)))))))
        = (s1 + s3 + 3 * q + 4) + s_rem := by ring
      _ ≤ 2 ^ (h + 3) * (B + 1) + 2 ^ (h + 3) * (B + 1) := Nat.add_le_add h13_bound hs_rem
      _ = 2 ^ (h + 4) * (B + 1) := by omega

/-- **First Sub-Polynomial Unbounded-Rank Upper Bound:**
For every `N ≥ 4`, choosing `h = √(log₂ N)` and `B = 2^(⌊log₂ N / (h+1)⌋ + 1)` gives a legal
stable walk from `(x, y · x^N)` to empty of length `≤ 2 ^ (2 * √(log₂ N) + 6)` at peak rank
`√(log₂ N) + 2`. -/
theorem shear_subpolynomial_upper_bound (N : ℕ) (hN : 4 ≤ N) :
    ∃ steps maxRank : ℕ,
      maxRank ≤ Nat.sqrt (Nat.log 2 N) + 2 ∧
      steps ≤ 2 ^ (2 * Nat.sqrt (Nat.log 2 N) + 6) ∧
      SLStableWalkRanked steps maxRank ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩ := by
  have _ : 0 < N := by omega
  let L := Nat.log 2 N
  let h := Nat.sqrt L
  let t := L / (h + 1) + 1
  let B := 2 ^ t
  have hB : 1 ≤ B := Nat.one_le_pow t 2 (by decide)
  have hlt_exp : L + 1 ≤ t * (h + 1) := by
    have hm := Nat.div_add_mod L (h + 1)
    have hmod : L % (h + 1) < h + 1 := Nat.mod_lt L (by omega)
    dsimp [t]
    nlinarith
  have hN_lt_B : N < B ^ (h + 1) := by
    have hlog : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
    have hp : 2 ^ (L + 1) ≤ (2 ^ t) ^ (h + 1) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) hlt_exp
    exact lt_of_lt_of_le hlog hp
  obtain ⟨s, hs, hw⟩ := horner_powerShift_realized h B N 2 hB hN_lt_B (shearPair N) 1 0 (by decide) false
  have hfin : update (shearPair N) 1
      (shearPair N 1 * (if false then shearPair N 0 else (shearPair N 0)⁻¹) ^ N) = AC.standard 2 := by
    funext k; fin_cases k <;> simp [shearPair, AC.standard, mul_assoc]
  rw [hfin] at hw
  have hd1 : SLStableStep ⟨2, AC.standard 2⟩ ⟨1, AC.standard 1⟩ := by
    have hs1 : AC.stabilize (AC.standard 1) (1 : Fin 2) (1 : Fin 2) = AC.standard 2 := by
      funext k; fin_cases k <;> rfl
    rw [← hs1]; exact .destab (AC.standard 1) 1 1
  have hd0 : SLStableStep ⟨1, AC.standard 1⟩ ⟨0, AC.standard 0⟩ := by
    have hs0 : AC.stabilize (AC.standard 0) (0 : Fin 1) (0 : Fin 1) = AC.standard 1 := by
      funext k; fin_cases k; rfl
    rw [← hs0]; exact .destab (AC.standard 0) 0 0
  have htail : SLStableWalkRanked 2 (2 + h) ⟨2, AC.standard 2⟩ ⟨0, AC.standard 0⟩ :=
    .cons (show 2 ≤ 2 + h by omega) hd1
      (.cons (show 1 ≤ 2 + h by omega) hd0 (.nil (Nat.zero_le (2 + h))))
  have ht_le : t ≤ h + 1 := by
    have hsq : L < (h + 1) * (h + 1) := Nat.lt_succ_sqrt L
    have hd : L / (h + 1) < h + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hsq)
    dsimp [t]; omega
  have hB1 : B + 1 ≤ 2 ^ (h + 2) := by
    have h1 : B ≤ 2 ^ (h + 1) := Nat.pow_le_pow_right (by decide) ht_le
    have h2 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by decide)
    have h3 : 2 ^ (h + 2) = 2 ^ (h + 1) + 2 ^ (h + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    omega
  have hbound : s + 2 ≤ 2 ^ (2 * h + 6) := by
    have hmul : 2 ^ (h + 3) * (B + 1) ≤ 2 ^ (h + 3) * 2 ^ (h + 2) :=
      Nat.mul_le_mul_left _ hB1
    have hadd : 2 ^ (h + 3) * 2 ^ (h + 2) = 2 ^ (2 * h + 5) := by
      rw [← pow_add]; congr 1; omega
    have h6 : 2 ^ (2 * h + 6) = 2 ^ (2 * h + 5) + 2 ^ (2 * h + 5) := by
      rw [Nat.pow_succ, Nat.mul_two]
    have hge2 : 2 ≤ 2 ^ (2 * h + 5) := by
      calc (2 : ℕ) = 2 ^ 1 := rfl
        _ ≤ 2 ^ (2 * h + 5) := Nat.pow_le_pow_right (by decide) (by omega)
    calc s + 2 ≤ 2 ^ (h + 3) * (B + 1) + 2 := Nat.add_le_add_right hs 2
      _ ≤ 2 ^ (2 * h + 5) + 2 := Nat.add_le_add_right (hmul.trans_eq hadd) 2
      _ ≤ 2 ^ (2 * h + 6) := by omega
  refine ⟨s + 2, 2 + h, by dsimp only [h, L]; omega, hbound, slWalk_append hw htail⟩

/-- **Sub-polynomial asymptotic dominance:**
For every fixed integer `d ≥ 1` and all `N ≥ 2 ^ ((4 * d + 8) ^ 2)`, the unbounded-rank
stable walk length satisfies `steps ^ d < N`, strictly beating every `O(N^{1/d})` fixed-rank bound. -/
theorem subpoly_beats_any_root (d : ℕ) (hd : 1 ≤ d) (N : ℕ)
    (hN : 2 ^ ((4 * d + 8) ^ 2) ≤ N) :
    ∃ steps maxRank : ℕ,
      steps ^ d < N ∧
      SLStableWalkRanked steps maxRank ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩ := by
  have hN4 : 4 ≤ N := by
    have h1 : 2 ≤ (4 * d + 8) ^ 2 := by nlinarith
    have h2 : 4 ≤ 2 ^ ((4 * d + 8) ^ 2) :=
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ ((4 * d + 8) ^ 2) := Nat.pow_le_pow_right (by decide) h1
    omega
  obtain ⟨steps, maxRank, _, hsteps, hw⟩ := shear_subpolynomial_upper_bound N hN4
  have hL : (4 * d + 8) ^ 2 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide) hN
  have hs : 4 * d + 8 ≤ Nat.sqrt (Nat.log 2 N) := by
    have := Nat.sqrt_le_sqrt hL
    rwa [Nat.pow_two, Nat.sqrt_eq] at this
  have hsq : Nat.sqrt (Nat.log 2 N) * Nat.sqrt (Nat.log 2 N) ≤ Nat.log 2 N :=
    Nat.sqrt_le (Nat.log 2 N)
  have hexp_lt : d * (2 * Nat.sqrt (Nat.log 2 N) + 6) < Nat.log 2 N := by
    have hmul : d * (2 * Nat.sqrt (Nat.log 2 N) + 6) < Nat.sqrt (Nat.log 2 N) * Nat.sqrt (Nat.log 2 N) := by
      nlinarith
    omega
  have hpow_lt : steps ^ d < N := by
    calc steps ^ d
        ≤ (2 ^ (2 * Nat.sqrt (Nat.log 2 N) + 6)) ^ d := Nat.pow_le_pow_left hsteps d
      _ = 2 ^ ((2 * Nat.sqrt (Nat.log 2 N) + 6) * d) := (pow_mul _ _ _).symm
      _ < 2 ^ (Nat.log 2 N) := Nat.pow_lt_pow_right (by decide) (by rw [mul_comm]; exact hexp_lt)
      _ ≤ N := Nat.pow_log_le_self 2 (by omega)
  exact ⟨steps, maxRank, hpow_lt, hw⟩

end Ext.StablePowerErasure
