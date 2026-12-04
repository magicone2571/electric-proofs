import AKnCoatReductionAllN

/-! AKnC2C3CoatReductionAllN · Akbulut–Kirby presentations. -/

set_option maxHeartbeats 1600000

namespace AKnC2C3CoatReductionAllN

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj)
open TheoremBAllN
open AKnTwoTAllN
open AKnThreeTAnalysis
open AKnZnQuotient
open AKnZnBridgeObstruction
open AKnThreeTDualObstruction
open AKnTwoRObstructionAndFourMul
open AKnCoatReductionAllN

-- ============================================================================
-- Section 1: `baseNeck`, `IsRotEqv ↔ IsRot1`, and 4-Boolean Window Obstruction (`∀ n ≥ 3`)
-- ============================================================================

def baseNeck (n : ℕ) (b_sign : Bool) : List Bool :=
  if b_sign then List.replicate n true ++ List.replicate (n + 1) false
  else List.replicate (n + 1) true ++ List.replicate n false

theorem baseNeck_length (n : ℕ) (b_sign : Bool) :
    (baseNeck n b_sign).length = 2 * n + 1 := by
  cases b_sign <;> (simp [baseNeck]; omega)

theorem dualNecklace_baseNeck (n : ℕ) (b_sign : Bool) :
    dualNecklace (baseNeck n b_sign) = baseNeck n (!b_sign) := by
  cases b_sign <;> simp [baseNeck, dualNecklace_rep_append]

theorem isRotEqv_to_isRot1 {α : Type*} {u v : List α} (h : IsRotEqv u v) : IsRot1 u v := by
  induction h with
  | rel _ _ hr => exact hr
  | refl x => exact IsRot1.refl x
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem adjTTChain_ge_of_infix_pair (u v : List Bool) :
    1 ≤ adjTTChain (u ++ [true, true] ++ v) := by
  induction u with
  | nil => simp [adjTTChain]
  | cons a us ih =>
      rcases us with _ | ⟨b, us'⟩
      · cases a <;> simp [adjTTChain]
      · cases a <;> cases b <;> simp only [List.cons_append, adjTTChain] at ih ⊢ <;> omega

theorem cycAdjTT_pos_of_pair (u v : List Bool) :
    1 ≤ cycAdjTT (u ++ [true, true] ++ v) := by
  rcases hL : u ++ [true, true] ++ v with _ | ⟨a, rest⟩
  · have hl := congrArg List.length hL; simp at hl
  · rw [cycAdjTT, ← hL]
    simpa [List.append_assoc] using adjTTChain_ge_of_infix_pair u (v ++ [a])

def HasWindow4Bad (w : List Bool) : Prop :=
  (∃ u v, w = u ++ [true, true] ++ v) ∨ (∃ u v, w = u ++ [false, false, false] ++ v)

theorem HasWindow4Bad.infix_obstruction {w : List Bool} (hw : HasWindow4Bad w)
    (pre suf : List Bool) :
    1 ≤ cycAdjTT (pre ++ w ++ suf) ∨ 1 ≤ cycRun3 (pre ++ w ++ suf) := by
  rcases hw with ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩
  · left
    simpa [List.append_assoc] using cycAdjTT_pos_of_pair (pre ++ u) (v ++ suf)
  · right
    simpa [List.append_assoc] using cycRun3_pos_of_triple (pre ++ u) (v ++ suf) false

theorem rot_rep_window4_bad {a b : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    {E pre suf : List Bool} {x₀ x₁ x₂ x₃ : Bool}
    (hrot : IsRot1 E (List.replicate a true ++ List.replicate b false))
    (hE : E = pre ++ [x₀, x₁, x₂, x₃] ++ suf) :
    HasWindow4Bad [x₀, x₁, x₂, x₃] := by
  let st := pre.length
  have hlenE : st + 4 + suf.length = a + b := by
    have hl := hrot.length_eq
    rw [hE] at hl
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate] at hl
    dsimp [st]; omega
  have hE_app : E = pre ++ (x₀ :: x₁ :: x₂ :: x₃ :: suf) := by
    simpa [List.append_assoc] using hE
  have hx0 : x₀ = atB E st := by
    rw [hE_app, atB_append pre, if_neg (by dsimp [st]; omega), show st - pre.length = 0 from Nat.sub_self _]
    rfl
  have hx1 : x₁ = atB E (st + 1) := by
    rw [hE_app, atB_append pre, if_neg (by dsimp [st]; omega), show st + 1 - pre.length = 1 by dsimp [st]; omega]
    rfl
  have hx2 : x₂ = atB E (st + 2) := by
    rw [hE_app, atB_append pre, if_neg (by dsimp [st]; omega), show st + 2 - pre.length = 2 by dsimp [st]; omega]
    rfl
  have hx3 : x₃ = atB E (st + 3) := by
    rw [hE_app, atB_append pre, if_neg (by dsimp [st]; omega), show st + 3 - pre.length = 3 by dsimp [st]; omega]
    rfl
  rcases isRot1_rep_two_forms (by omega) (by omega) hrot with ⟨p, _, hp_le, heqE⟩ | ⟨q, _, hq_le, heqE⟩
  · -- `E = true^p ++ false^b ++ true^(a - p)` (`b ≥ 3`)
    by_cases h1 : st + 1 < p
    · have v0 : x₀ = true := by rw [hx0, heqE, atB_rep3, if_pos (by omega)]
      have v1 : x₁ = true := by rw [hx1, heqE, atB_rep3, if_pos h1]
      exact Or.inl ⟨[], [x₂, x₃], by simp [v0, v1]⟩
    · by_cases h2 : st + 1 = p
      · have v1 : x₁ = false := by rw [hx1, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
        have v2 : x₂ = false := by rw [hx2, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
        have v3 : x₃ = false := by rw [hx3, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
        exact Or.inr ⟨[x₀], [], by simp [v1, v2, v3]⟩
      · have hp_st : p ≤ st := by omega
        by_cases h3 : st + 2 < p + b
        · have v0 : x₀ = false := by rw [hx0, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
          have v1 : x₁ = false := by rw [hx1, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
          have v2 : x₂ = false := by rw [hx2, heqE, atB_rep3, if_neg (by omega), if_pos h3]
          exact Or.inr ⟨[], [x₃], by simp [v0, v1, v2]⟩
        · have v2 : x₂ = true := by
            rw [hx2, heqE, atB_rep3, if_neg (by omega), if_neg h3, if_pos (by omega)]
          have v3 : x₃ = true := by
            rw [hx3, heqE, atB_rep3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact Or.inl ⟨[x₀, x₁], [], by simp [v2, v3]⟩
  · -- `E = false^q ++ true^a ++ false^(b - q)` (`a ≥ 3`)
    by_cases h1 : st + 2 < q
    · have v0 : x₀ = false := by rw [hx0, heqE, atB_rep3, if_pos (by omega)]
      have v1 : x₁ = false := by rw [hx1, heqE, atB_rep3, if_pos (by omega)]
      have v2 : x₂ = false := by rw [hx2, heqE, atB_rep3, if_pos h1]
      exact Or.inr ⟨[], [x₃], by simp [v0, v1, v2]⟩
    · by_cases h2 : st + 2 = q
      · have v2 : x₂ = true := by rw [hx2, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
        have v3 : x₃ = true := by rw [hx3, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
        exact Or.inl ⟨[x₀, x₁], [], by simp [v2, v3]⟩
      · have hq_st1 : q ≤ st + 1 := by omega
        by_cases h3 : st + 2 < q + a
        · have v1 : x₁ = true := by rw [hx1, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
          have v2 : x₂ = true := by rw [hx2, heqE, atB_rep3, if_neg (by omega), if_pos h3]
          exact Or.inl ⟨[x₀], [x₃], by simp [v1, v2]⟩
        · by_cases h4 : q + a ≤ st + 1
          · have v1 : x₁ = false := by
              rw [hx1, heqE, atB_rep3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have v2 : x₂ = false := by
              rw [hx2, heqE, atB_rep3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            have v3 : x₃ = false := by
              rw [hx3, heqE, atB_rep3, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            exact Or.inr ⟨[x₀], [], by simp [v1, v2, v3]⟩
          · -- `q + a = st + 2`, so since `a ≥ 3`, `q < st < st + 1 < q + a`!
            have v0 : x₀ = true := by rw [hx0, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
            have v1 : x₁ = true := by rw [hx1, heqE, atB_rep3, if_neg (by omega), if_pos (by omega)]
            exact Or.inl ⟨[], [x₂, x₃], by simp [v0, v1]⟩

theorem baseNeck_window4_bad {n : ℕ} (hn : 3 ≤ n) {b_sign : Bool}
    {E pre suf : List Bool} {x₀ x₁ x₂ x₃ : Bool}
    (hrot : IsRot1 E (baseNeck n b_sign))
    (hE : E = pre ++ [x₀, x₁, x₂, x₃] ++ suf) :
    HasWindow4Bad [x₀, x₁, x₂, x₃] := by
  cases b_sign
  · exact rot_rep_window4_bad (by omega) hn hrot hE
  · exact rot_rep_window4_bad hn (by omega) hrot hE

-- ============================================================================
-- Section 2: `C₂ * C₃` Syllable Algebra, Seam Cancellation & `InnerMinC2C3` Normal Form
-- ============================================================================

abbrev HC2C3 : Subgroup (Equiv.Perm RedC2C3) :=
  Subgroup.closure ({actA, actC} : Set (Equiv.Perm RedC2C3))

private theorem bool_ne_pair_c {x y u v : Bool} (hxy : x ≠ y) (huv : u ≠ v) (hxu : x = u) :
    y = v := by
  cases x <;> cases y <;> cases u <;> cases v <;> cases hxu <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl huv

private theorem bool_three_pigeonhole_c {x y z : Bool} (hxy : x ≠ y) (hyz : y ≠ z) :
    z = x := by
  cases x <;> cases y <;> cases z <;>
    first | rfl | exact absurd rfl hxy | exact absurd rfl hyz

private theorem getLastD_concat_c {α : Type} (d a : α) :
    ∀ (L : List α), (L ++ [a]).getLastD d = a
  | [] => rfl
  | _ :: xs => by
      have ih := getLastD_concat_c d a xs
      rcases h : xs ++ [a] with _ | ⟨y, ys⟩
      · simp at h
      · rw [List.cons_append, h]; rw [h] at ih; exact ih

private theorem getLastD_append_ne_nil_c {α : Type} (d : α) :
    ∀ (A B : List α), B ≠ [] → (A ++ B).getLastD d = B.getLastD d
  | [], _, _ => rfl
  | _ :: as, B, hB => by
      have ih := getLastD_append_ne_nil_c d as B hB
      rcases h : as ++ B with _ | ⟨b, bs⟩
      · exact absurd (List.append_eq_nil_iff.mp h).2 hB
      · rw [List.cons_append, h]; rw [h] at ih; exact ih

private theorem headD_append_ne_nil_c {α : Type} (d : α) {A : List α} (B : List α)
    (hA : A ≠ []) : (A ++ B).headD d = A.headD d := by
  rcases A with _ | _
  · exact absurd rfl hA
  · rfl

private theorem append_prefix_le_c {α : Type} :
    ∀ {A B X Y : List α}, A ++ B = X ++ Y → A.length ≤ X.length →
      ∃ M : List α, X = A ++ M ∧ M ++ Y = B
  | [], B, X, _, h, _ => ⟨X, rfl, h.symm⟩
  | _ :: _, _, [], _, _, hle => by simp at hle
  | _ :: _, _, _ :: _, _, h, hle => by
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htl⟩
      obtain ⟨M, rfl, hm⟩ := append_prefix_le_c htl (by simp at hle; exact hle)
      exact ⟨M, rfl, hm⟩

private theorem revInvList_length (L : List C2C3Syl) :
    (revInvList L).length = L.length := by
  simp [revInvList]

private theorem isRedC2C3_tail {x : C2C3Syl} {tl : List C2C3Syl}
    (h : isRedC2C3 (x :: tl) = true) : isRedC2C3 tl = true := by
  rcases tl with _ | ⟨y, rs⟩
  · rfl
  · simp only [isRedC2C3, Bool.and_eq_true] at h; exact h.2

private theorem isRedC2C3_append_iff :
    ∀ (A B : List C2C3Syl),
      isRedC2C3 (A ++ B) =
        (isRedC2C3 A && isRedC2C3 B &&
          match A.getLast?, B.head? with
          | some sa, some sb => isASyl sa != isASyl sb
          | _, _ => true)
  | [], B => by simp [isRedC2C3]
  | [sa], [] => by simp [isRedC2C3]
  | [sa], sb :: bs => by
      simp only [List.singleton_append, isRedC2C3, List.getLast?_singleton, List.head?_cons]
      cases isASyl sa <;> cases isASyl sb <;> cases isRedC2C3 (sb :: bs) <;> rfl
  | a₁ :: a₂ :: as, B => by
      have ih := isRedC2C3_append_iff (a₂ :: as) B
      have hlast : (a₁ :: a₂ :: as).getLast? = (a₂ :: as).getLast? := by simp
      have hcons : (a₁ :: a₂ :: as) ++ B = a₁ :: (a₂ :: (as ++ B)) := rfl
      have hcons2 : (a₂ :: as) ++ B = a₂ :: (as ++ B) := rfl
      rw [hcons, isRedC2C3, ← hcons2, ih, isRedC2C3, hlast]
      cases (isASyl a₁ != isASyl a₂) <;> simp [Bool.and_assoc]

private theorem isRedC2C3_reverse :
    ∀ {L : List C2C3Syl}, isRedC2C3 L = true → isRedC2C3 L.reverse = true
  | [], _ => rfl
  | [_], _ => rfl
  | s₁ :: s₂ :: tl, h => by
      simp only [isRedC2C3, Bool.and_eq_true] at h
      have ih := isRedC2C3_reverse h.2
      rw [List.reverse_cons, isRedC2C3_append_singleton]
      have hlast_rev : (s₂ :: tl).reverse.getLast? = some s₂ := by
        rw [List.getLast?_reverse]; rfl
      rw [ih, hlast_rev]
      simp [bne_iff_ne, (bne_iff_ne.mp h.1).symm]

private theorem evalWord_isRedC2C3 (u : Equiv.Perm RedC2C3) :
    isRedC2C3 (evalWord u) = true :=
  (u emptyRed).2

private theorem evalList_of_isRedC2C3 {L : List C2C3Syl} (hL : isRedC2C3 L = true) :
    evalList L = L := by
  rw [← evalWord_evalSyl_eq_evalList, evalWord_evalSyl hL]

private theorem actAList_len_le (L : List C2C3Syl) :
    (actAList L).length ≤ L.length + 1 := by
  (rcases L with _ | ⟨_ | _ | _, _⟩ <;> simp [actAList]); omega

private theorem actCList_len_le (L : List C2C3Syl) :
    (actCList L).length ≤ L.length + 1 := by
  (rcases L with _ | ⟨_ | _ | _, _⟩ <;> simp [actCList]); omega

private theorem actC2List_len_le (L : List C2C3Syl) :
    (actCList (actCList L)).length ≤ L.length + 1 := by
  (rcases L with _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _⟩⟩ <;> simp [actCList]); all_goals omega

private theorem evalList_len_le :
    ∀ (L : List C2C3Syl), (evalList L).length ≤ L.length
  | [] => Nat.le_refl 0
  | .a :: xs => (actAList_len_le (evalList xs)).trans (Nat.succ_le_succ (evalList_len_le xs))
  | .c1 :: xs => (actCList_len_le (evalList xs)).trans (Nat.succ_le_succ (evalList_len_le xs))
  | .c2 :: xs => (actC2List_len_le (evalList xs)).trans (Nat.succ_le_succ (evalList_len_le xs))

private theorem evalWord_evalSyl_len_le (L : List C2C3Syl) :
    (evalWord (evalSyl L)).length ≤ L.length := by
  rw [evalWord_evalSyl_eq_evalList]
  exact evalList_len_le L

private theorem evalWord_inv_eq_revInvList {u : Equiv.Perm RedC2C3} (hu : u ∈ HC2C3) :
    evalWord u⁻¹ = revInvList (evalWord u) := by
  let L := evalWord u
  have hred : isRedC2C3 (revInvList L) = true := by
    rw [isRedC2C3_revInvList]; exact evalWord_isRedC2C3 u
  have hev : evalSyl (revInvList L) = u⁻¹ := by
    rw [evalSyl_revInvList, evalSyl_evalWord hu]
  rw [← hev, evalWord_evalSyl hred]

private theorem evalWord_conj_syl_len_le {u : Equiv.Perm RedC2C3}
    (hu : u ∈ HC2C3) (s : C2C3Syl) :
    (evalWord (sylPerm s * u * (sylPerm s)⁻¹)).length ≤ (evalWord u).length + 2 := by
  have heq : sylPerm s * u * (sylPerm s)⁻¹ = evalSyl ([s] ++ evalWord u ++ [revInvSyl s]) := by
    rw [evalSyl_append, evalSyl_append, evalSyl_evalWord hu, ← sylPerm_revInvSyl]
    simp [evalSyl, mul_assoc]
  rw [heq]
  exact (evalWord_evalSyl_len_le _).trans (by simp)

private theorem evalList_append_merge_len_le {A B : List C2C3Syl}
    (hA_ne : A ≠ []) (hB_ne : B ≠ [])
    (hmatch : isASyl (A.getLastD .a) = isASyl (B.headD .c1)) :
    (evalList (A ++ B)).length ≤ A.length + B.length - 1 := by
  obtain ⟨A_init, sa, _, rfl⟩ := splitSnoc_spec A hA_ne
  rcases B with _ | ⟨sb, bs⟩
  · exact absurd rfl hB_ne
  · rw [getLastD_concat_c] at hmatch
    simp only [List.headD_cons] at hmatch
    rw [← evalWord_evalSyl_eq_evalList]
    cases sa <;> cases sb
    · -- `(.a, .a)`: cancels to `1`
      have hev : evalSyl ((A_init ++ [.a]) ++ (.a :: bs)) = evalSyl (A_init ++ bs) := by
        simp only [evalSyl_append, evalSyl, sylPerm, mul_one]
        calc (evalSyl A_init * actA) * (actA * evalSyl bs)
            = evalSyl A_init * (actA * actA) * evalSyl bs := by group
          _ = evalSyl A_init * evalSyl bs := by rw [actA_sq, mul_one]
      rw [hev]
      exact (evalWord_evalSyl_len_le _).trans (by simp)
    · cases hmatch
    · cases hmatch
    · cases hmatch
    · -- `(.c1, .c1)`: merges to `.c2`
      have hev : evalSyl ((A_init ++ [.c1]) ++ (.c1 :: bs)) = evalSyl (A_init ++ [.c2] ++ bs) := by
        simp only [evalSyl_append, evalSyl, sylPerm, mul_one]
        calc (evalSyl A_init * actC) * (actC * evalSyl bs)
            = evalSyl A_init * (actC * actC) * evalSyl bs := by group
          _ = evalSyl A_init * (actC ^ 2) * evalSyl bs := by rw [actC_mul_actC]
      rw [hev]
      exact (evalWord_evalSyl_len_le _).trans (by simp; omega)
    · -- `(.c1, .c2)`: cancels to `1`
      have hev : evalSyl ((A_init ++ [.c1]) ++ (.c2 :: bs)) = evalSyl (A_init ++ bs) := by
        simp only [evalSyl_append, evalSyl, sylPerm, mul_one]
        calc (evalSyl A_init * actC) * (actC ^ 2 * evalSyl bs)
            = evalSyl A_init * (actC * actC ^ 2) * evalSyl bs := by group
          _ = evalSyl A_init * evalSyl bs := by rw [actC_mul_actC2, mul_one]
      rw [hev]
      exact (evalWord_evalSyl_len_le _).trans (by simp)
    · cases hmatch
    · -- `(.c2, .c1)`: cancels to `1`
      have hev : evalSyl ((A_init ++ [.c2]) ++ (.c1 :: bs)) = evalSyl (A_init ++ bs) := by
        simp only [evalSyl_append, evalSyl, sylPerm, mul_one]
        calc (evalSyl A_init * actC ^ 2) * (actC * evalSyl bs)
            = evalSyl A_init * (actC ^ 2 * actC) * evalSyl bs := by group
          _ = evalSyl A_init * evalSyl bs := by rw [actC2_mul_actC, mul_one]
      rw [hev]
      exact (evalWord_evalSyl_len_le _).trans (by simp)
    · -- `(.c2, .c2)`: merges to `.c1`
      have hev : evalSyl ((A_init ++ [.c2]) ++ (.c2 :: bs)) = evalSyl (A_init ++ [.c1] ++ bs) := by
        simp only [evalSyl_append, evalSyl, sylPerm, mul_one]
        calc (evalSyl A_init * actC ^ 2) * (actC ^ 2 * evalSyl bs)
            = evalSyl A_init * (actC ^ 2 * actC ^ 2) * evalSyl bs := by group
          _ = evalSyl A_init * actC * evalSyl bs := by rw [actC2_mul_actC2]
      rw [hev]
      exact (evalWord_evalSyl_len_le _).trans (by simp; omega)

private theorem sylPerm_mul_revInvSyl (y : C2C3Syl) :
    sylPerm (revInvSyl y) * sylPerm y = 1 := by
  rw [sylPerm_revInvSyl, inv_mul_cancel]

private theorem sylPerm_mul_self_c {x : C2C3Syl} (hx : isASyl x = false) :
    sylPerm x * sylPerm x = sylPerm (revInvSyl x) := by
  cases x
  · cases hx
  · exact actC_mul_actC
  · exact actC2_mul_actC2

private theorem cancelSeamC2C3_aux :
    ∀ (X_rev Y : List C2C3Syl),
      isRedC2C3 X_rev = true → isRedC2C3 Y = true →
      ∃ (X_keep D_Y Y_keep : List C2C3Syl),
        isRedC2C3 D_Y = true ∧
        isRedC2C3 X_keep = true ∧
        isRedC2C3 Y_keep = true ∧
        Y = D_Y ++ Y_keep ∧
        X_rev.reverse = X_keep ++ revInvList D_Y ∧
        ((evalList (X_rev.reverse ++ Y) = X_keep ++ Y_keep ∧
          isRedC2C3 (X_keep ++ Y_keep) = true) ∨
         ∃ (X_base Y_base : List C2C3Syl) (x : C2C3Syl),
           X_keep = X_base ++ [x] ∧ Y_keep = x :: Y_base ∧
           isASyl x = false ∧
           evalList (X_rev.reverse ++ Y) = X_base ++ [revInvSyl x] ++ Y_base ∧
           isRedC2C3 (X_base ++ [revInvSyl x] ++ Y_base) = true)
  | [], Y, _, hY =>
      ⟨[], [], Y, rfl, rfl, hY, rfl, rfl, Or.inl ⟨evalList_of_isRedC2C3 hY, hY⟩⟩
  | X_rev, [], hX, _ => by
      have hXr : isRedC2C3 X_rev.reverse = true := isRedC2C3_reverse hX
      exact ⟨X_rev.reverse, [], [], rfl, hXr, rfl, rfl, by simp [revInvList],
        Or.inl ⟨by rw [List.append_nil]; exact evalList_of_isRedC2C3 hXr, by simpa using hXr⟩⟩
  | x :: xs, y :: ys, hX, hY => by
      have hxs_red : isRedC2C3 xs = true := isRedC2C3_tail hX
      have hys_red : isRedC2C3 ys = true := isRedC2C3_tail hY
      have hX_full : isRedC2C3 (xs.reverse ++ [x]) = true := by
        simpa using isRedC2C3_reverse hX
      by_cases hxy : isASyl x = isASyl y
      · by_cases hcancel : x = revInvSyl y
        · obtain ⟨Xk, DY, Yk, hDY, hXk, hYk, hY_sp, hX_sp, hres⟩ :=
            cancelSeamC2C3_aux xs ys hxs_red hys_red
          have hy_DY_red : isRedC2C3 (y :: DY) = true := by
            rcases DY with _ | ⟨d₀, dtl⟩
            · rfl
            · rw [hY_sp] at hY
              simp only [List.cons_append, isRedC2C3, Bool.and_eq_true] at hY ⊢
              exact ⟨hY.1, hDY⟩
          have hred_eq : evalList ((x :: xs).reverse ++ (y :: ys)) = evalList (xs.reverse ++ ys) := by
            rw [← evalWord_evalSyl_eq_evalList, ← evalWord_evalSyl_eq_evalList]
            congr 1
            rw [List.reverse_cons, evalSyl_append, evalSyl_append, evalSyl_append]
            simp only [evalSyl, mul_one, hcancel]
            calc (evalSyl xs.reverse * sylPerm (revInvSyl y)) * (sylPerm y * evalSyl ys)
                = evalSyl xs.reverse * (sylPerm (revInvSyl y) * sylPerm y) * evalSyl ys := by group
              _ = evalSyl xs.reverse * evalSyl ys := by rw [sylPerm_mul_revInvSyl, mul_one]
          refine ⟨Xk, y :: DY, Yk, hy_DY_red, hXk, hYk,
            by simp [hY_sp], ?_, ?_⟩
          · rw [List.reverse_cons, hX_sp, hcancel]
            simp [revInvList, List.append_assoc]
          · rwa [hred_eq]
        · -- `isASyl x = isASyl y` and `x ≠ revInvSyl y`, so `y = x` and `isASyl x = false`!
          have hyx : y = x ∧ isASyl x = false := by
            cases x <;> cases y <;> simp [isASyl, revInvSyl] at hxy hcancel ⊢
          rcases hyx with ⟨hy_eq, hx_c⟩
          subst y
          have hxs_sep : ∀ z, xs.reverse.getLast? = some z → isASyl z ≠ isASyl (revInvSyl x) := by
            rw [isRedC2C3_append_singleton] at hX_full
            simp only [Bool.and_eq_true] at hX_full
            intro z hz; rw [hz] at hX_full
            rw [isASyl_revInvSyl]
            exact bne_iff_ne.mp hX_full.2
          have hys_sep : ∀ w, ys.head? = some w → isASyl (revInvSyl x) ≠ isASyl w := by
            rcases ys with _ | ⟨w₀, wtl⟩
            · intro _ hw; cases hw
            · simp only [isRedC2C3, Bool.and_eq_true] at hY
              intro w hw; simp at hw; subst hw
              rw [isASyl_revInvSyl]
              exact bne_iff_ne.mp hY.1
          have hm_red : isRedC2C3 (xs.reverse ++ [revInvSyl x] ++ ys) = true := by
            rw [isRedC2C3_append_iff, isRedC2C3_append_iff]
            have hgl2 : (xs.reverse ++ [revInvSyl x]).getLast? = some (revInvSyl x) :=
              List.getLast?_concat
            have h1_red : isRedC2C3 [revInvSyl x] = true := rfl
            rw [isRedC2C3_reverse hxs_red, h1_red, hys_red, hgl2]
            rcases hgl : xs.reverse.getLast? with _ | ⟨z⟩ <;>
              rcases hhd : ys.head? with _ | ⟨w⟩
            · rfl
            · dsimp only; rw [bne_iff_ne.mpr (hys_sep w hhd)]; rfl
            · dsimp only [List.head?_cons]; rw [bne_iff_ne.mpr (hxs_sep z hgl)]; rfl
            · dsimp only [List.head?_cons]
              rw [bne_iff_ne.mpr (hxs_sep z hgl), bne_iff_ne.mpr (hys_sep w hhd)]; rfl
          have hred_eq : evalList ((x :: xs).reverse ++ (x :: ys)) =
              xs.reverse ++ [revInvSyl x] ++ ys := by
            rw [← evalWord_evalSyl_eq_evalList]
            have hev : evalSyl ((x :: xs).reverse ++ (x :: ys)) =
                evalSyl (xs.reverse ++ [revInvSyl x] ++ ys) := by
              rw [List.reverse_cons, evalSyl_append, evalSyl_append, evalSyl_append, evalSyl_append]
              simp only [evalSyl, mul_one]
              calc (evalSyl xs.reverse * sylPerm x) * (sylPerm x * evalSyl ys)
                  = evalSyl xs.reverse * (sylPerm x * sylPerm x) * evalSyl ys := by group
                _ = _ := by rw [sylPerm_mul_self_c hx_c]
            rw [hev, evalWord_evalSyl hm_red]
          exact ⟨xs.reverse ++ [x], [], x :: ys, rfl, hX_full, hY, rfl,
            by simp [revInvList], Or.inr ⟨xs.reverse, ys, x, rfl, rfl, hx_c, hred_eq, hm_red⟩⟩
      · have hcat_red : isRedC2C3 ((x :: xs).reverse ++ (y :: ys)) = true := by
          rw [List.reverse_cons, isRedC2C3_append_iff, List.getLast?_concat]
          simp [hX_full, hY, bne_iff_ne, hxy]
        exact ⟨(x :: xs).reverse, [], y :: ys, rfl, isRedC2C3_reverse hX, hY, rfl,
          by simp [revInvList], Or.inl ⟨evalList_of_isRedC2C3 hcat_red, hcat_red⟩⟩

private theorem cancelSeamC2C3_spec {X Y : List C2C3Syl}
    (hX : isRedC2C3 X = true) (hY : isRedC2C3 Y = true) :
    ∃ (X_keep D_Y Y_keep : List C2C3Syl),
      isRedC2C3 D_Y = true ∧
      isRedC2C3 X_keep = true ∧
      isRedC2C3 Y_keep = true ∧
      Y = D_Y ++ Y_keep ∧
      X = X_keep ++ revInvList D_Y ∧
      ((evalList (X ++ Y) = X_keep ++ Y_keep ∧
        isRedC2C3 (X_keep ++ Y_keep) = true) ∨
       ∃ (X_base Y_base : List C2C3Syl) (x : C2C3Syl),
         X_keep = X_base ++ [x] ∧ Y_keep = x :: Y_base ∧
         isASyl x = false ∧
         evalList (X ++ Y) = X_base ++ [revInvSyl x] ++ Y_base ∧
         isRedC2C3 (X_base ++ [revInvSyl x] ++ Y_base) = true) := by
  have h := cancelSeamC2C3_aux X.reverse Y (isRedC2C3_reverse hX) hY
  rwa [List.reverse_reverse] at h

private theorem cycRedC2C3_conj_cancel_prefix :
    ∀ (D W : List C2C3Syl),
      cycRedC2C3 ((D ++ W) ++ revInvList D) = cycRedC2C3 W
  | [], W => by simp [revInvList]
  | d :: ds, W => by
      have hrev : revInvList (d :: ds) = revInvList ds ++ [revInvSyl d] := by simp [revInvList]
      have hshape : ((d :: ds) ++ W) ++ revInvList (d :: ds) =
          d :: (((ds ++ W) ++ revInvList ds) ++ [revInvSyl d]) := by
        rw [hrev]; simp [List.append_assoc]
      have hstep : cycStepC2C3 (d :: (((ds ++ W) ++ revInvList ds) ++ [revInvSyl d])) =
          some ((ds ++ W) ++ revInvList ds) := by
        rw [cycStepC2C3_snoc]
        cases d <;> rfl
      rw [hshape, cycRedC2C3_step_some hstep]
      exact cycRedC2C3_conj_cancel_prefix ds W

private theorem cycRedC2C3_of_ends_ne {L : List C2C3Syl}
    (h1 : isASyl (L.headD .a) ≠ isASyl (L.getLastD .a)) :
    cycRedC2C3 L = cResidues L := by
  rcases L with _ | ⟨s₁, _ | ⟨s₂, tl⟩⟩
  · rfl
  · exact absurd rfl h1
  · obtain ⟨mid, last, _, hsp⟩ := splitSnoc_spec (s₂ :: tl) (by simp)
    have hlt_eq : ((s₁ :: s₂ :: tl).getLastD .a) = last := by
      have hc : s₁ :: s₂ :: tl = (s₁ :: mid) ++ [last] := by simp [hsp]
      rw [hc, getLastD_concat_c]
    simp only [List.headD_cons, hlt_eq] at h1
    apply cycRedC2C3_step_none
    rw [hsp, cycStepC2C3_snoc]
    cases s₁ <;> cases last <;> first | rfl | exact absurd rfl h1

-- `IsTConjC2C3`, `InnerMinC2C3`, and `innerMinC2C3_normal_form`

def IsTConjC2C3 (n : ℕ) (F : Equiv.Perm RedC2C3) : Prop :=
  ∃ (C : List C2C3Syl) (p b_sign : Bool) (E : List Bool),
    isRedC2C3 C = true ∧
    IsRot1 E (baseNeck n b_sign) ∧
    F = evalSyl C * evalAlt p E * (evalSyl C)⁻¹

theorem IsTConjC2C3.mem_closure {n : ℕ} {F : Equiv.Perm RedC2C3} (h : IsTConjC2C3 n F) :
    F ∈ HC2C3 := by
  obtain ⟨C, p, _, E, _, _, rfl⟩ := h
  exact HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure C) (evalAlt_mem_closure p E))
    (HC2C3.inv_mem (evalSyl_mem_closure C))

theorem IsTConjC2C3.conj {n : ℕ} {F g : Equiv.Perm RedC2C3}
    (hF : IsTConjC2C3 n F) (hg : g ∈ HC2C3) :
    IsTConjC2C3 n (g * F * g⁻¹) := by
  obtain ⟨C, p, b_sign, E, _, hrot, rfl⟩ := hF
  let C' := evalWord (g * evalSyl C)
  have hmem : g * evalSyl C ∈ HC2C3 := HC2C3.mul_mem hg (evalSyl_mem_closure C)
  refine ⟨C', p, b_sign, E, evalWord_isRedC2C3 _, hrot, ?_⟩
  dsimp [C']
  rw [evalSyl_evalWord hmem]
  group

theorem IsTConjC2C3.inv {n : ℕ} {F : Equiv.Perm RedC2C3} (hF : IsTConjC2C3 n F) :
    IsTConjC2C3 n F⁻¹ := by
  obtain ⟨C, p, b_sign, E, hC, hrot, rfl⟩ := hF
  have hrot' : IsRot1 (dualNecklace E) (baseNeck n (!b_sign)) := by
    have h1 := hrot.dualNecklace_rot
    rwa [dualNecklace_baseNeck] at h1
  refine ⟨C, !p, !b_sign, dualNecklace E, hC, hrot', ?_⟩
  have halt_inv : (evalAlt p E)⁻¹ = evalAlt (!p) (dualNecklace E) := by
    cases p
    · dsimp [evalAlt]
      have h1 := actA_conj_wordB (dualNecklace E)
      rw [dualNecklace_involutive] at h1
      exact h1.symm
    · dsimp [evalAlt]
      have h1 := actA_conj_wordB E
      rw [h1, inv_inv]
  calc (evalSyl C * evalAlt p E * (evalSyl C)⁻¹)⁻¹
      = evalSyl C * (evalAlt p E)⁻¹ * (evalSyl C)⁻¹ := by group
    _ = evalSyl C * evalAlt (!p) (dualNecklace E) * (evalSyl C)⁻¹ := by rw [halt_inv]

theorem sConj_TnWord_isTConjC2C3 (n : ℕ) (bS : Bool) (d : Word 2) :
    IsTConjC2C3 n (rhoC2C3 (sConj (TnWord n) bS d)) := by
  have hd : rhoC2C3 d ∈ HC2C3 := rhoC2C3_mem_closure d
  cases bS
  · have hinv : IsTConjC2C3 n (rhoC2C3 (TnWord n)⁻¹) := by
      refine ⟨[], true, false, baseNeck n false, rfl, IsRot1.refl _, ?_⟩
      dsimp [evalAlt, baseNeck]
      simp only [evalSyl, one_mul, inv_one, mul_one, map_inv]
      exact rhoC2C3_TnWord_inv_wordB n
    simpa [sConj, zpowBool, map_mul, map_inv] using hinv.conj hd
  · have hpos : IsTConjC2C3 n (rhoC2C3 (TnWord n)) := by
      refine ⟨[], false, true, baseNeck n true, rfl, IsRot1.refl _, ?_⟩
      dsimp [evalAlt, baseNeck]
      simp only [evalSyl, one_mul, inv_one, mul_one]
      exact rhoC2C3_TnWord_wordB n
    simpa [sConj, zpowBool, map_mul, map_inv] using hpos.conj hd


theorem sConj_tCount_one_isTConjC2C3 (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    (bS : Bool) (d : Word 2) :
    IsTConjC2C3 n (rhoC2C3 (sConj S₀ bS d)) := by
  rcases hfilt : E_S0.filter (fun f => f.isT) with _ | ⟨f₀, _ | _⟩
  · unfold tCount at ht1; rw [hfilt] at ht1; cases ht1
  · have hf₀_T : f₀.isT = true := by
      have hm : f₀ ∈ E_S0.filter (fun f => f.isT) := by rw [hfilt]; simp
      simpa using (List.mem_filter.mp hm).2
    have hrho_S0 : rhoC2C3 S₀ = rhoC2C3 (sConj (TnWord n) f₀.pos f₀.conj) := by
      rw [← hS0, rhoC2C3_evalColored_filter_T, hfilt]
      cases hp : f₀.pos <;> simp [hp, evalColored, evalFactor, baseRelator, hf₀_T, sConj, zpowBool, map_mul, map_inv]
    have hS0_tc : IsTConjC2C3 n (rhoC2C3 S₀) := by
      rw [hrho_S0]; exact sConj_TnWord_isTConjC2C3 n f₀.pos f₀.conj
    have hd : rhoC2C3 d ∈ HC2C3 := rhoC2C3_mem_closure d
    cases bS
    · have hinv := hS0_tc.inv.conj hd
      simpa [sConj, zpowBool, map_mul, map_inv] using hinv
    · simpa [sConj, zpowBool, map_mul, map_inv] using hS0_tc.conj hd
  · unfold tCount at ht1; rw [hfilt] at ht1; simp at ht1

def InnerMinC2C3 (C : List C2C3Syl) (p : Bool) (E : List Bool) : Prop :=
  ∀ (Cout : List C2C3Syl) (s : C2C3Syl), C = Cout ++ [s] → rotStepRight p E s = none

private theorem exists_innerMinC2C3_aux :
    ∀ (k : ℕ) (C : List C2C3Syl) (p : Bool) (E : List Bool),
      C.length ≤ k → isRedC2C3 C = true → E ≠ [] →
      ∃ (C' : List C2C3Syl) (p' : Bool) (E' : List Bool),
        C'.length ≤ C.length ∧
        isRedC2C3 C' = true ∧
        InnerMinC2C3 C' p' E' ∧
        IsRot1 E' E ∧
        evalSyl C * evalAlt p E * (evalSyl C)⁻¹ =
          evalSyl C' * evalAlt p' E' * (evalSyl C')⁻¹
  | 0, C, p, E, hle, _, _ => by
      have hnil : C = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨[], p, E, Nat.le_refl 0, rfl, fun _ _ h => by simp at h, IsRot1.refl E, rfl⟩
  | k + 1, C, p, E, hle, hC, hE_ne => by
      by_cases hC_nil : C = []
      · subst hC_nil
        exact ⟨[], p, E, Nat.le_refl 0, rfl, fun _ _ h => by simp at h, IsRot1.refl E, rfl⟩
      · obtain ⟨Cout, s, _, hC_eq⟩ := splitSnoc_spec C hC_nil
        cases hstep : rotStepRight p E s with
        | none =>
            refine ⟨C, p, E, Nat.le_refl _, hC, ?_, IsRot1.refl E, rfl⟩
            intro D t hDt
            have heq : D ++ [t] = Cout ++ [s] := hDt.symm.trans hC_eq
            have ht : t = s := by simpa using List.append_inj_right' heq rfl
            subst ht; exact hstep
        | some pE' =>
            rcases pE' with ⟨p', E'⟩
            obtain ⟨hrot1, hE'_ne, hconj_s⟩ := rotStepRight_some hE_ne hstep
            have hCout_red : isRedC2C3 Cout = true := by
              rw [hC_eq, isRedC2C3_append_singleton] at hC
              simp only [Bool.and_eq_true] at hC; exact hC.1
            have hCout_len : Cout.length ≤ k := by
              rw [hC_eq, List.length_append, List.length_singleton] at hle; omega
            obtain ⟨C', p'', E'', hlen', hred', hmin', hrot2, heq'⟩ :=
              exists_innerMinC2C3_aux k Cout p' E' hCout_len hCout_red hE'_ne
            have hstep_eq : evalSyl C * evalAlt p E * (evalSyl C)⁻¹ =
                evalSyl Cout * evalAlt p' E' * (evalSyl Cout)⁻¹ := by
              rw [hC_eq, evalSyl_append]
              simp only [evalSyl, mul_one]
              calc (evalSyl Cout * sylPerm s) * evalAlt p E * (evalSyl Cout * sylPerm s)⁻¹
                  = evalSyl Cout * (sylPerm s * evalAlt p E * (sylPerm s)⁻¹) *
                      (evalSyl Cout)⁻¹ := by group
                _ = _ := by rw [hconj_s]
            refine ⟨C', p'', E'', ?_, hred', hmin', hrot2.trans hrot1, hstep_eq.trans heq'⟩
            rw [hC_eq, List.length_append, List.length_singleton]; omega

theorem exists_innerMinC2C3 {n : ℕ} {F : Equiv.Perm RedC2C3} (hF : IsTConjC2C3 n F) :
    ∃ (C : List C2C3Syl) (p b_sign : Bool) (E : List Bool),
      isRedC2C3 C = true ∧
      InnerMinC2C3 C p E ∧
      IsRot1 E (baseNeck n b_sign) ∧
      F = evalSyl C * evalAlt p E * (evalSyl C)⁻¹ := by
  obtain ⟨C₀, p₀, b_sign, E₀, hC₀, hrot₀, rfl⟩ := hF
  have hE₀_ne : E₀ ≠ [] := by
    have hl := hrot₀.length_eq
    rw [baseNeck_length] at hl
    exact List.ne_nil_of_length_pos (by omega)
  obtain ⟨C', p', E', _, hred', hmin', hrot', heq'⟩ :=
    exists_innerMinC2C3_aux C₀.length C₀ p₀ E₀ (Nat.le_refl _) hC₀ hE₀_ne
  exact ⟨C', p', b_sign, E', hred', hmin', hrot'.trans hrot₀, heq'⟩

private theorem wordB_length : ∀ (E : List Bool), (wordB E).length = 2 * E.length
  | [] => rfl
  | _ :: bs => by simp only [wordB, List.length_cons, wordB_length bs]; omega

private theorem wordB_cons_snoc_c (b₀ : Bool) (bs : List Bool) :
    ∃ mid, wordB (b₀ :: bs) = cSyl b₀ :: (mid ++ [.a]) := by
  induction bs generalizing b₀ with
  | nil => exact ⟨[], rfl⟩
  | cons b₁ bs' ih =>
      obtain ⟨m', hm'⟩ := ih b₁
      refine ⟨.a :: cSyl b₁ :: m', ?_⟩
      simp only [wordB] at hm' ⊢
      rw [hm']; simp

private theorem evalAlt_normal_word {n : ℕ} (p : Bool) {b_sign : Bool} {E : List Bool}
    (hrot : IsRot1 E (baseNeck n b_sign)) :
    let L := evalWord (evalAlt p E)
    L.length = 4 * n + 2 ∧
    isASyl (L.headD .a) = p ∧
    isASyl (L.getLastD .a) = !p ∧
    cycStepC2C3 L = none := by
  intro L
  have hE_len : E.length = 2 * n + 1 := hrot.length_eq.trans (baseNeck_length n b_sign)
  have hE_ne : E ≠ [] := List.ne_nil_of_length_pos (by omega)
  cases p
  · -- `p = false`: `L = wordB E`
    have hL_eq : L = wordB E := by
      dsimp [L, evalAlt]
      exact evalWord_evalSyl (isRedC2C3_wordB E)
    rcases E with _ | ⟨e₀, bs⟩
    · exact absurd rfl hE_ne
    · obtain ⟨mid, hmid⟩ := wordB_cons_snoc_c e₀ bs
      rw [hL_eq]
      refine ⟨by rw [wordB_length, hE_len]; omega, ?_, ?_, ?_⟩
      · rw [hmid]; cases e₀ <;> rfl
      · have hc : wordB (e₀ :: bs) = (cSyl e₀ :: mid) ++ [.a] := by simp [hmid]
        rw [hc, getLastD_concat_c]; rfl
      · rw [hmid, cycStepC2C3_snoc]; cases e₀ <;> rfl
  · -- `p = true`: `E = init ++ [e_last]`, `L = [.a] ++ wordB init ++ [cSyl e_last]`
    obtain ⟨init, e_last, _, hE_sp⟩ := splitSnoc_spec E hE_ne
    have hinit_len : init.length = 2 * n := by
      rw [hE_sp, List.length_append, List.length_singleton] at hE_len; omega
    let Lt := [.a] ++ wordB init ++ [cSyl e_last]
    have hLt_red : isRedC2C3 Lt = true := by
      rcases hinit_c : init with _ | ⟨i₀, itl⟩
      · dsimp [Lt]; rw [hinit_c]; cases e_last <;> rfl
      · obtain ⟨imid, himid⟩ := wordB_cons_snoc_c i₀ itl
        have hw_red : isRedC2C3 (wordB (i₀ :: itl)) = true := isRedC2C3_wordB (i₀ :: itl)
        have ha_w : isRedC2C3 ([.a] ++ wordB (i₀ :: itl)) = true := by
          apply isRedC2C3_append_of_ends rfl hw_red
          intro x y hx hy
          rw [himid] at hy
          simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq] at hx hy
          subst hx; subst hy; cases i₀ <;> decide
        change isRedC2C3 (([.a] ++ wordB init) ++ [cSyl e_last]) = true
        rw [hinit_c]
        apply isRedC2C3_append_of_ends ha_w rfl
        intro x y hx hy
        have hcat : [.a] ++ wordB (i₀ :: itl) = (.a :: cSyl i₀ :: imid) ++ [.a] := by
          simp [himid]
        rw [hcat, List.getLast?_concat] at hx
        simp only [List.head?_singleton, Option.some.injEq] at hx hy
        subst hx; subst hy; cases e_last <;> decide
    have hLt_eval : evalAlt true E = evalSyl Lt := by
      dsimp [evalAlt]
      change _ = evalSyl (([.a] ++ wordB init) ++ [cSyl e_last])
      rw [hE_sp, wordB_append, evalSyl_append, evalSyl_append, evalSyl_append]
      simp only [wordB, evalSyl, sylPerm_a, actA_inv_eq, mul_one]
      calc actA * (evalSyl (wordB init) * (sylPerm (cSyl e_last) * actA)) * actA
          = actA * evalSyl (wordB init) * sylPerm (cSyl e_last) * (actA * actA) := by group
        _ = actA * evalSyl (wordB init) * sylPerm (cSyl e_last) := by rw [actA_sq, mul_one]
    have hL_eq : L = Lt := by dsimp [L]; rw [hLt_eval, evalWord_evalSyl hLt_red]
    rw [hL_eq]
    refine ⟨?_, rfl, ?_, ?_⟩
    · dsimp [Lt]
      simp only [List.length_append, List.length_singleton, wordB_length, hinit_len]
      omega
    · have hcat_lt : Lt = (.a :: wordB init) ++ [cSyl e_last] := by simp [Lt]
      rw [hcat_lt, getLastD_concat_c]; cases e_last <;> rfl
    · have hsnoc : Lt = .a :: (wordB init ++ [cSyl e_last]) := rfl
      rw [hsnoc, cycStepC2C3_snoc]
      cases e_last <;> rfl

theorem innerMinC2C3_le1_mem_c {C : List C2C3Syl} {p : Bool} {E : List Bool}
    (hmin : InnerMinC2C3 C p E) (hle : C.length ≤ 1) :
    C = [] ∨ C = [.c1] ∨ C = [.c2] := by
  rcases C with _ | ⟨s, _ | _⟩
  · exact Or.inl rfl
  · have hnone := hmin [] s rfl
    cases s
    · simp [rotStepRight] at hnone
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · simp at hle

private theorem list_len_ge4_prefix {α : Type} {L : List α} (h : 4 ≤ L.length) :
    ∃ x₀ x₁ x₂ x₃ rest, L = [x₀, x₁, x₂, x₃] ++ rest ∧ rest.length + 4 = L.length := by
  rcases L with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, rest⟩⟩⟩⟩ <;> simp at h
  exact ⟨x₀, x₁, x₂, x₃, rest, rfl, by simp⟩

private theorem list_len_ge4_suffix {α : Type} {L : List α} (h : 4 ≤ L.length) :
    ∃ init y₀ y₁ y₂ y₃, L = init ++ [y₀, y₁, y₂, y₃] ∧ init.length + 4 = L.length := by
  have hr : 4 ≤ L.reverse.length := by simpa using h
  obtain ⟨r₃, r₂, r₁, r₀, r_rest, heq, hlen⟩ := list_len_ge4_prefix hr
  refine ⟨r_rest.reverse, r₀, r₁, r₂, r₃, ?_, by simp at hlen ⊢; omega⟩
  have h1 := congrArg List.reverse heq
  simpa [List.append_assoc] using h1

private theorem innerMinC2C3_normal_form {n : ℕ} (hn : 3 ≤ n)
    {C : List C2C3Syl} {p b_sign : Bool} {E : List Bool}
    (hC : isRedC2C3 C = true) (hmin : InnerMinC2C3 C p E)
    (hrot : IsRot1 E (baseNeck n b_sign)) :
    let F := evalSyl C * evalAlt p E * (evalSyl C)⁻¹
    (C = [] →
      (evalWord F).length = 4 * n + 2 ∧
      isASyl ((evalWord F).headD .a) = p ∧
      isASyl ((evalWord F).getLastD .a) = !p ∧
      cycStepC2C3 (evalWord F) = none) ∧
    (C ≠ [] →
      (evalWord F).length = 2 * C.length + 4 * n + 1 ∧
      isASyl ((evalWord F).headD .a) = isASyl (C.headD .a) ∧
      isASyl ((evalWord F).getLastD .a) = isASyl (C.headD .a) ∧
      (∃ (Cout Inner : List C2C3Syl) (s : C2C3Syl),
        C = Cout ++ [s] ∧ isASyl s = false ∧
        isRedC2C3 Cout = true ∧ isRedC2C3 Inner = true ∧
        Inner.length = 4 * n + 3 ∧
        isASyl (Inner.headD .a) = false ∧
        isASyl (Inner.getLastD .a) = false ∧
        evalWord F = Cout ++ Inner ++ revInvList Cout) ∧
      (∃ (P_L W_L S_L P_R W_R S_R : List C2C3Syl),
        evalWord F = P_L ++ W_L ++ S_L ∧
        P_L.length = C.length + 1 ∧
        W_L.length = 7 ∧
        S_L.length = C.length + 4 * n - 7 ∧
        (cResidues W_L).length = 4 ∧
        HasWindow4Bad (cResidues W_L) ∧
        evalWord F = P_R ++ W_R ++ S_R ∧
        P_R.length = C.length + 4 * n - 7 ∧
        W_R.length = 7 ∧
        S_R.length = C.length + 1 ∧
        (cResidues W_R).length = 4 ∧
        HasWindow4Bad (cResidues W_R) ∧
        (∀ p₀ T, C = p₀ :: T → T ≠ [] → InnerMinC2C3 T p E))) := by
  intro F
  have hE_len : E.length = 2 * n + 1 := hrot.length_eq.trans (baseNeck_length n b_sign)
  have hE_ne : E ≠ [] := List.ne_nil_of_length_pos (by omega)
  refine ⟨?_, ?_⟩
  · intro hnil
    subst hnil
    have hF_eq : F = evalAlt p E := by simp [F, evalSyl]
    rw [hF_eq]
    exact evalAlt_normal_word p hrot
  · intro hC_ne
    obtain ⟨Cout, s, _, hC_eq⟩ := splitSnoc_spec C hC_ne
    have hnone := hmin Cout s hC_eq
    have hs_not_a : s ≠ .a := by
      intro ha; subst ha; simp [rotStepRight] at hnone
    obtain ⟨bg, hs_bg⟩ : ∃ bg : Bool, s = cSyl bg := by
      cases s
      · exact absurd rfl hs_not_a
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    have hs_c : isASyl s = false := by rw [hs_bg]; cases bg <;> rfl
    have hCout_red : isRedC2C3 Cout = true := by
      rw [hC_eq, isRedC2C3_append_singleton] at hC
      simp only [Bool.and_eq_true] at hC; exact hC.1
    have hCout_sep : ∀ z, Cout.getLast? = some z → isASyl z = true := by
      have hCr := hC
      rw [hC_eq, isRedC2C3_append_singleton] at hCr
      simp only [Bool.and_eq_true] at hCr
      intro z hz; rw [hz, hs_c] at hCr
      have hne := bne_iff_ne.mp hCr.2
      cases hzb : isASyl z
      · exact absurd hzb hne
      · rfl
    have hrev_sep : ∀ y, (revInvList Cout).head? = some y → isASyl y = true := by
      rcases hCo : Cout with _ | ⟨z₀, ztl⟩
      · intro _ hy; simp [revInvList] at hy
      · obtain ⟨zi, zl, _, hzeq⟩ := splitSnoc_spec (z₀ :: ztl) (by simp)
        have hgl : Cout.getLast? = some zl := by rw [hCo, hzeq, List.getLast?_concat]
        have hzl_a := hCout_sep zl hgl
        have hrev_hd : (revInvList (z₀ :: ztl)).head? = some (revInvSyl zl) := by
          rw [hzeq, revInvList_append]; rfl
        intro y hy; rw [hrev_hd, Option.some.injEq] at hy; subst hy
        rw [isASyl_revInvSyl]; exact hzl_a
    have hCore : ∃ (b_m b_d : Bool) (E_sub : List Bool),
        (E = b_d :: E_sub ∨ E = E_sub ++ [b_d]) ∧
        sylPerm s * evalAlt p E * (sylPerm s)⁻¹ =
          evalSyl ([cSyl b_m, .a] ++ wordB E_sub ++ [cSyl b_m]) := by
      rw [hs_bg] at hnone ⊢
      cases p
      · obtain ⟨erest, heq, hc⟩ := rotStepRight_none_false hE_ne hnone
        exact ⟨!bg, bg, erest, Or.inl heq, hc⟩
      · obtain ⟨init, heq, hc⟩ := rotStepRight_none_true hE_ne hnone
        exact ⟨bg, !bg, init, Or.inr heq, hc⟩
    obtain ⟨b_m, b_d, E_sub, hE_sub, hc_eval⟩ := hCore
    have hEsub_len : E_sub.length = 2 * n := by
      rcases hE_sub with h | h <;> (rw [h] at hE_len; simp at hE_len; omega)
    let Inner := [cSyl b_m, .a] ++ wordB E_sub ++ [cSyl b_m]
    have hIn_core : isRedC2C3 Inner = true ∧
        Inner.head? = some (cSyl b_m) ∧ Inner.getLast? = some (cSyl b_m) := by
      have h1 : [cSyl b_m, .a] ++ wordB E_sub = wordB (b_m :: E_sub) := rfl
      refine ⟨?_, by simp [Inner], ?_⟩
      · change isRedC2C3 (([cSyl b_m, .a] ++ wordB E_sub) ++ [cSyl b_m]) = true
        rw [h1]
        apply isRedC2C3_append_of_ends (isRedC2C3_wordB (b_m :: E_sub)) rfl
        intro x y hx hy
        obtain ⟨mid, hm⟩ := wordB_cons_snoc_c b_m E_sub
        have hcat : wordB (b_m :: E_sub) = (cSyl b_m :: mid) ++ [.a] := by simp [hm]
        rw [hcat, List.getLast?_concat] at hx
        simp only [Option.some.injEq, List.head?_cons] at hx hy
        subst hx; subst hy; cases b_m <;> decide
      · change (([cSyl b_m, .a] ++ wordB E_sub) ++ [cSyl b_m]).getLast? = some (cSyl b_m)
        exact List.getLast?_concat
    have hIn_len : Inner.length = 4 * n + 3 := by
      dsimp [Inner]; simp only [List.length_append, List.length_cons, List.length_nil,
        wordB_length, hEsub_len]; omega
    have hIn_hd : isASyl (Inner.headD .a) = false := by
      dsimp [Inner]; cases b_m <;> rfl
    have hIn_lt : isASyl (Inner.getLastD .a) = false := by
      change isASyl ((([cSyl b_m, .a] ++ wordB E_sub) ++ [cSyl b_m]).getLastD .a) = false
      rw [getLastD_concat_c]; cases b_m <;> rfl
    let L_full := Cout ++ Inner ++ revInvList Cout
    have hL_red : isRedC2C3 L_full = true := by
      dsimp [L_full]
      rw [isRedC2C3_append_iff, isRedC2C3_append_iff]
      have hgl_ci : (Cout ++ Inner).getLast? = some (cSyl b_m) := by
        rw [List.getLast?_append_of_ne_nil _ (by simp [Inner])]; exact hIn_core.2.2
      have hrev_r : isRedC2C3 (revInvList Cout) = true := by
        rw [isRedC2C3_revInvList]; exact hCout_red
      rw [hCout_red, hIn_core.1, hrev_r, hIn_core.2.1, hgl_ci]
      have hc_bm : isASyl (cSyl b_m) = false := by cases b_m <;> rfl
      rcases hgl : Cout.getLast? with _ | ⟨x⟩ <;>
        rcases hhd : (revInvList Cout).head? with _ | ⟨y⟩
      · rfl
      · dsimp only; rw [hc_bm, hrev_sep y hhd]; rfl
      · dsimp only; rw [hCout_sep x hgl, hc_bm]; rfl
      · dsimp only; rw [hCout_sep x hgl, hc_bm, hrev_sep y hhd]; rfl
    have hF_eval : F = evalSyl L_full := by
      dsimp [F, L_full]
      rw [hC_eq, evalSyl_append, evalSyl_append, evalSyl_append, evalSyl_revInvList]
      simp only [evalSyl, mul_one]
      calc (evalSyl Cout * sylPerm s) * evalAlt p E * (evalSyl Cout * sylPerm s)⁻¹
          = evalSyl Cout * (sylPerm s * evalAlt p E * (sylPerm s)⁻¹) * (evalSyl Cout)⁻¹ := by group
        _ = evalSyl Cout * evalSyl Inner * (evalSyl Cout)⁻¹ := by rw [hc_eval]
    have hF_word : evalWord F = L_full := by rw [hF_eval, evalWord_evalSyl hL_red]
    have hCout_len : Cout.length + 1 = C.length := by rw [hC_eq, List.length_append]; rfl
    have hlenF : L_full.length = 2 * C.length + 4 * n + 1 := by
      dsimp [L_full]
      rw [List.length_append, List.length_append, revInvList_length, hIn_len]
      omega
    have hhd_eq : isASyl (L_full.headD .a) = isASyl (C.headD .a) := by
      rw [hC_eq]; dsimp [L_full]
      rcases Cout with _ | ⟨c₀, _⟩
      · simp [Inner, hs_c, show isASyl (cSyl b_m) = false by cases b_m <;> rfl]
      · rfl
    have hlt_eq : isASyl (L_full.getLastD .a) = isASyl (C.headD .a) := by
      rw [hC_eq]; dsimp [L_full]
      rcases Cout with _ | ⟨c₀, ctl⟩
      · simp only [List.nil_append, List.headD_cons, revInvList, List.map_nil, List.reverse_nil,
          List.append_nil, hIn_lt, hs_c]
      · have hrev : revInvList (c₀ :: ctl) = revInvList ctl ++ [revInvSyl c₀] := by
          simp [revInvList]
        rw [hrev, ← List.append_assoc, getLastD_concat_c, isASyl_revInvSyl]
        rfl
    -- Leftmost & rightmost 4-boolean windows of `E_sub` (`E_sub.length = 2 * n ≥ 6 ≥ 4`):
    obtain ⟨x₀, x₁, x₂, x₃, E_r, hE_pre, hEr_len⟩ := list_len_ge4_prefix (L := E_sub) (by omega)
    obtain ⟨E_l, y₀, y₁, y₂, y₃, hE_suf, hEl_len⟩ := list_len_ge4_suffix (L := E_sub) (by omega)
    let W_L : List C2C3Syl := [cSyl x₀, .a, cSyl x₁, .a, cSyl x₂, .a, cSyl x₃]
    let P_L : List C2C3Syl := Cout ++ [cSyl b_m, .a]
    let S_L : List C2C3Syl := [.a] ++ wordB E_r ++ [cSyl b_m] ++ revInvList Cout
    let W_R : List C2C3Syl := [cSyl y₀, .a, cSyl y₁, .a, cSyl y₂, .a, cSyl y₃]
    let P_R : List C2C3Syl := Cout ++ [cSyl b_m, .a] ++ wordB E_l
    let S_R : List C2C3Syl := [.a, cSyl b_m] ++ revInvList Cout
    have hWL_c : cResidues W_L = [x₀, x₁, x₂, x₃] := by
      cases x₀ <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> rfl
    have hWR_c : cResidues W_R = [y₀, y₁, y₂, y₃] := by
      cases y₀ <;> cases y₁ <;> cases y₂ <;> cases y₃ <;> rfl
    have hWL_bad : HasWindow4Bad (cResidues W_L) := by
      rw [hWL_c]
      rcases hE_sub with h1 | h2
      · exact baseNeck_window4_bad hn hrot (pre := [b_d]) (suf := E_r)
          (by rw [h1, hE_pre]; simp)
      · exact baseNeck_window4_bad hn hrot (pre := []) (suf := E_r ++ [b_d])
          (by rw [h2, hE_pre]; simp)
    have hWR_bad : HasWindow4Bad (cResidues W_R) := by
      rw [hWR_c]
      rcases hE_sub with h1 | h2
      · exact baseNeck_window4_bad hn hrot (pre := b_d :: E_l) (suf := [])
          (by rw [h1, hE_suf]; simp)
      · exact baseNeck_window4_bad hn hrot (pre := E_l) (suf := [b_d])
          (by rw [h2, hE_suf])
    have hL_spL : L_full = P_L ++ W_L ++ S_L := by
      dsimp [L_full, Inner, P_L, W_L, S_L]
      rw [hE_pre, wordB_append]
      simp [wordB, List.append_assoc]
    have hL_spR : L_full = P_R ++ W_R ++ S_R := by
      dsimp [L_full, Inner, P_R, W_R, S_R]
      rw [hE_suf, wordB_append]
      simp [wordB, List.append_assoc]
    rw [hF_word]
    refine ⟨hlenF, hhd_eq, hlt_eq,
      ⟨Cout, Inner, s, hC_eq, hs_c, hCout_red, hIn_core.1, hIn_len, hIn_hd, hIn_lt, rfl⟩,
      P_L, W_L, S_L, P_R, W_R, S_R,
      hL_spL,
      by dsimp [P_L]; simp; omega,
      rfl,
      by dsimp [S_L]; simp [wordB_length, revInvList_length]; omega,
      by rw [hWL_c]; rfl,
      hWL_bad,
      hL_spR,
      by dsimp [P_R]; simp [wordB_length]; omega,
      rfl,
      by dsimp [S_R]; simp [revInvList_length]; omega,
      by rw [hWR_c]; rfl,
      hWR_bad,
      ?_⟩
    intro p₀ T hpT _ D t hDt
    exact hmin (p₀ :: D) t (by rw [hpT, hDt]; rfl)

private theorem any_coat_len_le_c2c3 {n : ℕ} (hn : 3 ≤ n)
    {D : List C2C3Syl} {p b_sign : Bool} {E : List Bool}
    (hD : isRedC2C3 D = true) (hrot : IsRot1 E (baseNeck n b_sign)) :
    let F := evalSyl D * evalAlt p E * (evalSyl D)⁻¹
    (D = [] → (evalWord F).length = 4 * n + 2) ∧
    (D ≠ [] → (evalWord F).length ≤ 2 * D.length + 4 * n + 1) := by
  intro F
  have hE_ne : E ≠ [] := by
    have hl := hrot.length_eq; rw [baseNeck_length] at hl
    exact List.ne_nil_of_length_pos (by omega)
  obtain ⟨C', p', E', hlen, hred', hmin', hrot', heq⟩ :=
    exists_innerMinC2C3_aux D.length D p E (Nat.le_refl _) hD hE_ne
  have hnf := innerMinC2C3_normal_form hn hred' hmin' (hrot'.trans hrot)
  dsimp only at hnf
  refine ⟨?_, ?_⟩
  · intro hnil
    subst hnil
    have hC'0 : C' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    dsimp [F]; rw [heq]; exact (hnf.1 hC'0).1
  · intro hne
    have hD_pos : 1 ≤ D.length := List.length_pos_iff.mpr hne
    dsimp [F]; rw [heq]
    by_cases hC'0 : C' = []
    · rw [(hnf.1 hC'0).1]; omega
    · rw [(hnf.2 hC'0).1]; omega

private theorem conj_inv_syl_len_c2c3 {n : ℕ} (hn : 3 ≤ n)
    {C : List C2C3Syl} {p b_sign : Bool} {E : List Bool}
    (hC : isRedC2C3 C = true) (hmin : InnerMinC2C3 C p E)
    (hrot : IsRot1 E (baseNeck n b_sign)) (q : C2C3Syl) :
    let F := evalSyl C * evalAlt p E * (evalSyl C)⁻¹
    let F' := (sylPerm q)⁻¹ * F * sylPerm q
    (C = [] → (evalWord F').length ≤ 4 * n + 3) ∧
    (∀ tail, C = q :: tail → tail = [] → (evalWord F').length = 4 * n + 2) ∧
    (∀ tail, C = q :: tail → tail ≠ [] → (evalWord F').length = (evalWord F).length - 2) ∧
    (∀ p₀ tail, C = p₀ :: tail → isASyl p₀ = isASyl q →
      (evalWord F').length ≤ (evalWord F).length) ∧
    (evalWord F').length ≤ (evalWord F).length + 2 := by
  intro F F'
  have hF_mem : F ∈ HC2C3 := IsTConjC2C3.mem_closure ⟨C, p, b_sign, E, hC, hrot, rfl⟩
  have hgen_le : (evalWord F').length ≤ (evalWord F).length + 2 := by
    have hrew : F' = sylPerm (revInvSyl q) * F * (sylPerm (revInvSyl q))⁻¹ := by
      dsimp [F']; rw [sylPerm_revInvSyl, inv_inv]
    rw [hrew]; exact evalWord_conj_syl_len_le hF_mem (revInvSyl q)
  have hnf := innerMinC2C3_normal_form hn hC hmin hrot
  dsimp only at hnf
  refine ⟨?_, ?_, ?_, ?_, hgen_le⟩
  · intro hnil
    subst hnil
    have hrew : F' = evalSyl [revInvSyl q] * evalAlt p E * (evalSyl [revInvSyl q])⁻¹ := by
      dsimp [F', F]; simp only [evalSyl, one_mul, mul_one, inv_one, sylPerm_revInvSyl]; group
    rw [hrew]
    have hb := (any_coat_len_le_c2c3 hn (D := [revInvSyl q]) (p := p) rfl hrot).2 (by simp)
    simp at hb; omega
  · intro tail hCt htnil
    subst htnil; subst hCt
    have hrew : F' = evalAlt p E := by dsimp [F', F]; simp [evalSyl]; group
    rw [hrew]
    exact (evalAlt_normal_word p hrot).1
  · intro tail hCt htne
    have hCne : C ≠ [] := by rw [hCt]; simp
    have hlenF := (hnf.2 hCne).1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsub⟩ := (hnf.2 hCne).2.2.2.2
    have hT_min := hsub q tail hCt htne
    have htail_red : isRedC2C3 tail = true := by rw [hCt] at hC; exact isRedC2C3_tail hC
    have hrew : F' = evalSyl tail * evalAlt p E * (evalSyl tail)⁻¹ := by
      dsimp [F', F]; rw [hCt]; simp only [evalSyl]; group
    have hnf_t := (innerMinC2C3_normal_form hn htail_red hT_min hrot).2 htne
    rw [hrew, hnf_t.1, hlenF, hCt]
    simp; omega
  · intro p₀ tail hCt hp0_b
    have hCne : C ≠ [] := by rw [hCt]; simp
    have hlenF : (evalWord F).length = 2 * C.length + 4 * n + 1 := (hnf.2 hCne).1
    have htail_red : isRedC2C3 tail = true := by rw [hCt] at hC; exact isRedC2C3_tail hC
    by_cases hqp0 : p₀ = q
    · subst hqp0
      have hrew : F' = evalSyl tail * evalAlt p E * (evalSyl tail)⁻¹ := by
        dsimp [F', F]; rw [hCt]; simp only [evalSyl]; group
      rw [hrew]
      by_cases htnil : tail = []
      · rw [(any_coat_len_le_c2c3 hn (p := p) htail_red hrot).1 htnil, hlenF, hCt, htnil]; simp
      · have hb := (any_coat_len_le_c2c3 hn (p := p) htail_red hrot).2 htnil
        rw [hlenF, hCt]; simp at hb ⊢; omega
    · -- `isASyl p₀ = isASyl q` and `p₀ ≠ q`, so `(q, p₀)` is `(.c1, .c2)` or `(.c2, .c1)`!
      have hmul_q : ∃ m : C2C3Syl, isASyl m = false ∧ (sylPerm q)⁻¹ * sylPerm p₀ = sylPerm m := by
        cases q <;> cases p₀ <;> simp [isASyl] at hp0_b hqp0
        · exact ⟨.c1, rfl, by simp only [sylPerm, actC_inv_eq]; exact actC2_mul_actC2⟩
        · exact ⟨.c2, rfl, by simp only [sylPerm, actC2_inv_eq]; exact actC_mul_actC⟩
      obtain ⟨m, hm_c, hmul⟩ := hmul_q
      have hp0_c : isASyl p₀ = false := by
        cases p₀ <;> cases q <;> simp [isASyl] at hp0_b hqp0 ⊢
      have hm_red : isRedC2C3 (m :: tail) = true := by
        rcases tail with _ | ⟨t₀, ts⟩
        · rfl
        · rw [hCt] at hC
          simp only [isRedC2C3, Bool.and_eq_true] at hC ⊢
          rw [hm_c]; rw [hp0_c] at hC
          exact hC
      have hrew : F' = evalSyl (m :: tail) * evalAlt p E * (evalSyl (m :: tail))⁻¹ := by
        dsimp [F', F]; rw [hCt]; simp only [evalSyl]
        calc (sylPerm q)⁻¹ * ((sylPerm p₀ * evalSyl tail) * evalAlt p E *
              (sylPerm p₀ * evalSyl tail)⁻¹) * sylPerm q
            = (((sylPerm q)⁻¹ * sylPerm p₀) * evalSyl tail) * evalAlt p E *
                (((sylPerm q)⁻¹ * sylPerm p₀) * evalSyl tail)⁻¹ := by group
          _ = _ := by rw [hmul]
      rw [hrew]
      have hb := (any_coat_len_le_c2c3 hn (p := p) hm_red hrot).2 (by simp)
      rw [hlenF, hCt]; simpa using hb

private theorem strip_prefix_len_c2c3 {n : ℕ} (hn : 3 ≤ n)
    {C : List C2C3Syl} {p b_sign : Bool} {E : List Bool}
    (hC : isRedC2C3 C = true) (hmin : InnerMinC2C3 C p E)
    (hrot : IsRot1 E (baseNeck n b_sign)) (hC_ne : C ≠ [])
    {D L_rem : List C2C3Syl}
    (hsplit : evalWord (evalSyl C * evalAlt p E * (evalSyl C)⁻¹) = D ++ L_rem)
    (hD_pos : 1 ≤ D.length) (hD_le : D.length ≤ 4 * n + 2) :
    let F := evalSyl C * evalAlt p E * (evalSyl C)⁻¹
    let F' := (evalSyl D)⁻¹ * F * evalSyl D
    (D.length < C.length → (evalWord F').length = (evalWord F).length - 2 * D.length) ∧
    (C.length ≤ D.length → (evalWord F').length ≤ 4 * n + 2) := by
  intro F F'
  have hnf := (innerMinC2C3_normal_form hn hC hmin hrot).2 hC_ne
  obtain ⟨hlenF, _, _, ⟨Cout, Inner, s, hC_eq, _, _, _, hIn_len, hIn_hd, hIn_lt, hF_word⟩, _⟩ := hnf
  have hCout_len : Cout.length + 1 = C.length := by rw [hC_eq, List.length_append]; rfl
  refine ⟨?_, ?_⟩
  · intro hlt
    have heq_words : D ++ L_rem = Cout ++ (Inner ++ revInvList Cout) := by
      change D ++ L_rem = _; rw [← hsplit, hF_word, List.append_assoc]
    obtain ⟨C_mid, hCout_sp, _⟩ := append_prefix_le_c heq_words (by omega)
    let C_rem := C_mid ++ [s]
    have hC_sp : C = D ++ C_rem := by rw [hC_eq, hCout_sp, List.append_assoc]
    have hCrem_ne : C_rem ≠ [] := by simp [C_rem]
    have hCrem_red : isRedC2C3 C_rem = true := by
      rw [hC_sp, isRedC2C3_append_iff] at hC
      simp only [Bool.and_eq_true] at hC; exact hC.1.2
    have hCrem_min : InnerMinC2C3 C_rem p E := by
      intro Dc t hDt
      exact hmin (D ++ Dc) t (by rw [hC_sp, hDt, List.append_assoc])
    have hF'_eq : F' = evalSyl C_rem * evalAlt p E * (evalSyl C_rem)⁻¹ := by
      dsimp [F', F]; rw [hC_sp, evalSyl_append]; group
    have hlen_rem := ((innerMinC2C3_normal_form hn hCrem_red hCrem_min hrot).2 hCrem_ne).1
    have hC_len : C.length = D.length + C_rem.length := by rw [hC_sp, List.length_append]
    rw [hF'_eq, hlen_rem, hlenF, hC_len]; omega
  · intro hge
    have heq_words : Cout ++ (Inner ++ revInvList Cout) = D ++ L_rem := by
      rw [← List.append_assoc, ← hF_word]; exact hsplit
    obtain ⟨I_pre, hD_sp, hI_rest⟩ := append_prefix_le_c heq_words (by omega)
    have hD_len : D.length = Cout.length + I_pre.length := by rw [hD_sp, List.length_append]
    have hIpre_pos : 1 ≤ I_pre.length := by omega
    have hIpre_le : I_pre.length ≤ 4 * n + 2 := by omega
    obtain ⟨I_suf, hIn_sp, hLrem_sp⟩ := append_prefix_le_c hI_rest (by omega)
    have hIn_sum : I_pre.length + I_suf.length = 4 * n + 3 := by
      rw [← hIn_len, hIn_sp, List.length_append]
    have hIpre_ne : I_pre ≠ [] := List.ne_nil_of_length_pos hIpre_pos
    have hIsuf_ne : I_suf ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hF_mem : F ∈ HC2C3 := IsTConjC2C3.mem_closure ⟨C, p, b_sign, E, hC, hrot, rfl⟩
    have hF_ev : F = evalSyl (D ++ L_rem) := by
      dsimp [F] at hsplit ⊢; rw [← hsplit, evalSyl_evalWord hF_mem]
    have hF'_ev : F' = evalSyl (I_suf ++ I_pre) := by
      dsimp [F']; rw [hF_ev, evalSyl_append]
      have hlr : evalSyl L_rem = evalSyl I_suf * (evalSyl Cout)⁻¹ := by
        rw [← hLrem_sp, evalSyl_append, evalSyl_revInvList]
      have hd : evalSyl D = evalSyl Cout * evalSyl I_pre := by
        rw [hD_sp, evalSyl_append]
      calc (evalSyl D)⁻¹ * (evalSyl D * evalSyl L_rem) * evalSyl D
          = evalSyl L_rem * evalSyl D := by group
        _ = (evalSyl I_suf * (evalSyl Cout)⁻¹) * (evalSyl Cout * evalSyl I_pre) := by rw [hlr, hd]
        _ = evalSyl I_suf * evalSyl I_pre := by group
        _ = evalSyl (I_suf ++ I_pre) := (evalSyl_append I_suf I_pre).symm
    have hmatch : isASyl (I_suf.getLastD .a) = isASyl (I_pre.headD .c1) := by
      have h1 : isASyl (Inner.getLastD .a) = isASyl (I_suf.getLastD .a) := by
        rw [hIn_sp, getLastD_append_ne_nil_c _ I_pre I_suf hIsuf_ne]
      have h2 : isASyl (Inner.headD .a) = isASyl (I_pre.headD .c1) := by
        rcases I_pre with _ | ⟨x, _⟩
        · exact absurd rfl hIpre_ne
        · rw [hIn_sp]; rfl
      rw [← h1, ← h2, hIn_lt, hIn_hd]
    rw [hF'_ev, evalWord_evalSyl_eq_evalList]
    have hb := evalList_append_merge_len_le hIsuf_ne hIpre_ne hmatch
    omega

private theorem strip_suffix_len_c2c3 {n : ℕ} (hn : 3 ≤ n)
    {C : List C2C3Syl} {p b_sign : Bool} {E : List Bool}
    (hC : isRedC2C3 C = true) (hmin : InnerMinC2C3 C p E)
    (hrot : IsRot1 E (baseNeck n b_sign)) (hC_ne : C ≠ [])
    {L_keep D : List C2C3Syl}
    (hsplit : evalWord (evalSyl C * evalAlt p E * (evalSyl C)⁻¹) = L_keep ++ D)
    (hD_pos : 1 ≤ D.length) (hD_le : D.length ≤ 4 * n + 2) :
    let F := evalSyl C * evalAlt p E * (evalSyl C)⁻¹
    let F' := evalSyl D * F * (evalSyl D)⁻¹
    (D.length < C.length → (evalWord F').length = (evalWord F).length - 2 * D.length) ∧
    (C.length ≤ D.length → (evalWord F').length ≤ 4 * n + 2) := by
  intro F F'
  have hF_tc : IsTConjC2C3 n F := ⟨C, p, b_sign, E, hC, hrot, rfl⟩
  obtain ⟨C_i, p_i, bs_i, E_i, hCi_red, hCi_min, hrot_i, hFi_eq⟩ :=
    exists_innerMinC2C3 hF_tc.inv
  have hlenF : (evalWord F).length = 2 * C.length + 4 * n + 1 :=
    ((innerMinC2C3_normal_form hn hC hmin hrot).2 hC_ne).1
  have hFi_word : evalWord F⁻¹ = revInvList D ++ revInvList L_keep := by
    rw [evalWord_inv_eq_revInvList hF_tc.mem_closure, hsplit, revInvList_append]
  have hlenFi : (evalWord F⁻¹).length = 2 * C.length + 4 * n + 1 := by
    rw [evalWord_inv_eq_revInvList hF_tc.mem_closure, revInvList_length, hlenF]
  have hCi_ne : C_i ≠ [] := by
    intro hnil
    have h0 := ((innerMinC2C3_normal_form hn hCi_red hCi_min hrot_i).1 hnil).1
    rw [← hFi_eq, hlenFi] at h0
    have : 1 ≤ C.length := List.length_pos_iff.mpr hC_ne
    omega
  have hCi_len : C_i.length = C.length := by
    have hlen_i := ((innerMinC2C3_normal_form hn hCi_red hCi_min hrot_i).2 hCi_ne).1
    rw [← hFi_eq, hlenFi] at hlen_i
    omega
  let Dr := revInvList D
  have hDr_len : Dr.length = D.length := revInvList_length D
  have hFi_sp : evalWord (evalSyl C_i * evalAlt p_i E_i * (evalSyl C_i)⁻¹) =
      Dr ++ revInvList L_keep := by
    rw [← hFi_eq, hFi_word]
  have hpre := strip_prefix_len_c2c3 hn hCi_red hCi_min hrot_i hCi_ne hFi_sp
    (by omega) (by omega)
  dsimp only at hpre
  rw [← hFi_eq, hlenFi, ← hlenF, hDr_len, hCi_len] at hpre
  have hF'_inv_eq : (evalSyl Dr)⁻¹ * F⁻¹ * evalSyl Dr = F'⁻¹ := by
    dsimp [Dr, F']; rw [evalSyl_revInvList]; group
  have hF'_mem : F' ∈ HC2C3 :=
    HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure D) hF_tc.mem_closure)
      (HC2C3.inv_mem (evalSyl_mem_closure D))
  have hF'_len_eq :
      (evalWord ((evalSyl Dr)⁻¹ * F⁻¹ * evalSyl Dr)).length = (evalWord F').length := by
    rw [hF'_inv_eq, evalWord_inv_eq_revInvList hF'_mem, revInvList_length]
  rw [hF'_len_eq] at hpre
  exact hpre

-- ============================================================================
-- Section 3: `(Ψ, Φ₂)`-Minimal Split-Slide Coat-Reduction in `C₂ * C₃` (`∀ n ≥ 3`)
-- ============================================================================

private def c2c3Measure (F₁ F₂ F₃ : Equiv.Perm RedC2C3) : ℕ :=
  let a := (evalWord F₁).length
  let b := (evalWord F₂).length
  let c := (evalWord F₃).length
  4 * (a + b + c + 1) ^ 3 + (a ^ 2 + b ^ 2 + c ^ 2)

private theorem c2c3Measure_lt_of_psi {F₁' F₂' F₃' F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    (h : (evalWord F₁').length + (evalWord F₂').length + (evalWord F₃').length <
         (evalWord F₁).length + (evalWord F₂).length + (evalWord F₃).length) :
    c2c3Measure F₁' F₂' F₃' < c2c3Measure F₁ F₂ F₃ := by
  dsimp only [c2c3Measure]
  set a := (evalWord F₁').length
  set b := (evalWord F₂').length
  set c := (evalWord F₃').length
  set s' := a + b + c
  set s := (evalWord F₁).length + (evalWord F₂).length + (evalWord F₃).length
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 ≤ s' ^ 2 := by
    have hid : s' ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2) + (2 * a * b + 2 * a * c + 2 * b * c) := by
      dsimp [s']; ring
    omega
  have hds : s = s' + 1 + (s - (s' + 1)) := by omega
  have hpow : 4 * (s' + 1) ^ 3 + s' ^ 2 < 4 * (s + 1) ^ 3 := by
    rw [hds]
    generalize s - (s' + 1) = d
    have hid : 4 * (s' + 1 + d + 1) ^ 3 =
        4 * (s' + 1) ^ 3 + s' ^ 2 +
          (11 * s' ^ 2 + 36 * s' + 28 +
            (12 * (s' + 2) ^ 2 * d + 12 * (s' + 2) * d ^ 2 + 4 * d ^ 3)) := by ring
    omega
  omega

private theorem phi_drop_two_zeros {n d : ℕ} (hd : 4 * n + 3 ≤ d) :
    (4 * n + 3) ^ 2 + (4 * n + 3) ^ 2 + d ^ 2 <
      (4 * n + 2) ^ 2 + (4 * n + 2) ^ 2 + (d + 2) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = 4 * n + 3 + k := ⟨d - (4 * n + 3), by omega⟩
  have hid : (4 * n + 2) ^ 2 + (4 * n + 2) ^ 2 + (4 * n + 3 + k + 2) ^ 2 =
      (4 * n + 3) ^ 2 + (4 * n + 3) ^ 2 + (4 * n + 3 + k) ^ 2 + (4 * k + 6) := by ring
  rw [hid]; omega

private theorem c2c3Measure_lt_of_phi {F₁' F₂' F₃' F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    (hpsi : (evalWord F₁').length + (evalWord F₂').length + (evalWord F₃').length =
            (evalWord F₁).length + (evalWord F₂).length + (evalWord F₃).length)
    (hphi : (evalWord F₁').length ^ 2 + (evalWord F₂').length ^ 2 +
              (evalWord F₃').length ^ 2 <
            (evalWord F₁).length ^ 2 + (evalWord F₂).length ^ 2 +
              (evalWord F₃).length ^ 2) :
    c2c3Measure F₁' F₂' F₃' < c2c3Measure F₁ F₂ F₃ := by
  dsimp only [c2c3Measure]
  rw [hpsi]
  omega

private theorem c2c3Measure_rot (F₁ F₂ F₃ : Equiv.Perm RedC2C3) :
    c2c3Measure F₂ F₃ F₁ = c2c3Measure F₁ F₂ F₃ := by
  dsimp only [c2c3Measure]; ring

def C2C3ObstructionOrCore (n : ℕ) (W : Equiv.Perm RedC2C3) : Prop :=
  (2 ≤ (cycRedC2C3 (evalWord W)).length ∧
    (1 ≤ cycAdjTT (cycRedC2C3 (evalWord W)) ∨ 1 ≤ cycRun3 (cycRedC2C3 (evalWord W)))) ∨
  ∃ (G₁ G₂ : List C2C3Syl) (p₁ p₂ p₃ bs₁ bs₂ bs₃ : Bool) (E₁ E₂ E₃ : List Bool),
    ((G₁ = [] ∧ G₂ = []) ∨ (G₁ = [.c1] ∧ G₂ = []) ∨ (G₁ = [.c2] ∧ G₂ = []) ∨
     (G₁ = [.c1] ∧ G₂ = [.c2]) ∨ (G₁ = [.c2] ∧ G₂ = [.c1])) ∧
    IsRotEqv E₁ (baseNeck n bs₁) ∧
    IsRotEqv E₂ (baseNeck n bs₂) ∧
    IsRotEqv E₃ (baseNeck n bs₃) ∧
    let F₁' := evalSyl G₁ * evalAlt p₁ E₁ * (evalSyl G₁)⁻¹
    let F₂' := evalSyl G₂ * evalAlt p₂ E₂ * (evalSyl G₂)⁻¹
    let F₃' := evalAlt p₃ E₃
    IsRotEqv (cycRedC2C3 (evalWord W)) (cycRedC2C3 (evalWord (F₁' * F₂' * F₃')))

private theorem C2C3ObstructionOrCore.of_isRotEqv {n : ℕ} {W₁ W₂ : Equiv.Perm RedC2C3}
    (hrot : IsRotEqv (cycRedC2C3 (evalWord W₁)) (cycRedC2C3 (evalWord W₂)))
    (h2 : C2C3ObstructionOrCore n W₂) :
    C2C3ObstructionOrCore n W₁ := by
  rcases h2 with ⟨hlen, hbad⟩ | ⟨G₁, G₂, p₁, p₂, p₃, bs₁, bs₂, bs₃, E₁, E₂, E₃, hc, hr1, hr2, hr3, hreq⟩
  · left
    rw [isRotEqv_length hrot, cycAdjTT_of_isRotEqv hrot, cycRun3_of_isRotEqv hrot]
    exact ⟨hlen, hbad⟩
  · right
    exact ⟨G₁, G₂, p₁, p₂, p₃, bs₁, bs₂, bs₃, E₁, E₂, E₃, hc, hr1, hr2, hr3,
      Relation.EqvGen.trans _ _ _ hrot hreq⟩

private theorem C2C3ObstructionOrCore.of_conj {n : ℕ}
    {g W : Equiv.Perm RedC2C3} (hg : g ∈ HC2C3) (hW : W ∈ HC2C3)
    (h : C2C3ObstructionOrCore n (g * W * g⁻¹)) :
    C2C3ObstructionOrCore n W :=
  h.of_isRotEqv (Relation.EqvGen.symm _ _ (isRotEqv_cycRed_conj_closure hg hW))

private theorem C2C3ObstructionOrCore.of_rot {n : ℕ}
    {F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    (h1 : F₁ ∈ HC2C3) (h2 : F₂ ∈ HC2C3) (h3 : F₃ ∈ HC2C3)
    (h : C2C3ObstructionOrCore n (F₂ * F₃ * F₁)) :
    C2C3ObstructionOrCore n (F₁ * F₂ * F₃) := by
  have heq : F₂ * F₃ * F₁ = F₁⁻¹ * (F₁ * F₂ * F₃) * (F₁⁻¹)⁻¹ := by group
  rw [heq] at h
  exact h.of_conj (HC2C3.inv_mem h1) (HC2C3.mul_mem (HC2C3.mul_mem h1 h2) h3)

private def IsShortCCoat (C : List C2C3Syl) : Prop :=
  C = [] ∨ C = [.c1] ∨ C = [.c2]

private theorem conj_c_shortCCoat {c : C2C3Syl} (hc : c = .c1 ∨ c = .c2)
    {C : List C2C3Syl} (hC : IsShortCCoat C) (p : Bool) (E : List Bool) :
    ∃ D : List C2C3Syl, IsShortCCoat D ∧
      (sylPerm c)⁻¹ * (evalSyl C * evalAlt p E * (evalSyl C)⁻¹) * sylPerm c =
        evalSyl D * evalAlt p E * (evalSyl D)⁻¹ := by
  rcases hc with rfl | rfl <;> rcases hC with rfl | rfl | rfl
  · exact ⟨[.c2], Or.inr (Or.inr rfl), by simp [evalSyl, sylPerm, actC_inv_eq, actC2_inv_eq]⟩
  · exact ⟨[], Or.inl rfl, by simp only [evalSyl, mul_one, one_mul, inv_one]; group⟩
  · refine ⟨[.c1], Or.inr (Or.inl rfl), ?_⟩
    have hm : (sylPerm .c1)⁻¹ * sylPerm .c2 = sylPerm .c1 := by
      simp only [sylPerm, actC_inv_eq]; exact actC2_mul_actC2
    calc (sylPerm .c1)⁻¹ * ((sylPerm .c2 * 1) * evalAlt p E * (sylPerm .c2 * 1)⁻¹) * sylPerm .c1
        = (((sylPerm .c1)⁻¹ * sylPerm .c2) * 1) * evalAlt p E *
            (((sylPerm .c1)⁻¹ * sylPerm .c2) * 1)⁻¹ := by group
      _ = _ := by rw [hm]; rfl
  · exact ⟨[.c1], Or.inr (Or.inl rfl), by simp [evalSyl, sylPerm, actC_inv_eq, actC2_inv_eq]⟩
  · refine ⟨[.c2], Or.inr (Or.inr rfl), ?_⟩
    have hm : (sylPerm .c2)⁻¹ * sylPerm .c1 = sylPerm .c2 := by
      simp only [sylPerm, actC2_inv_eq]; exact actC_mul_actC
    calc (sylPerm .c2)⁻¹ * ((sylPerm .c1 * 1) * evalAlt p E * (sylPerm .c1 * 1)⁻¹) * sylPerm .c2
        = (((sylPerm .c2)⁻¹ * sylPerm .c1) * 1) * evalAlt p E *
            (((sylPerm .c2)⁻¹ * sylPerm .c1) * 1)⁻¹ := by group
      _ = _ := by rw [hm]; rfl
  · exact ⟨[], Or.inl rfl, by simp only [evalSyl, mul_one, one_mul, inv_one]; group⟩

private theorem c2c3_core_normalize_c3_nil {n : ℕ}
    {CA CB : List C2C3Syl} {pA pB pC bsA bsB bsC : Bool} {EA EB EC : List Bool}
    (hCA : IsShortCCoat CA) (hCB : IsShortCCoat CB)
    (hrA : IsRotEqv EA (baseNeck n bsA))
    (hrB : IsRotEqv EB (baseNeck n bsB))
    (hrC : IsRotEqv EC (baseNeck n bsC)) :
    let A := evalSyl CA * evalAlt pA EA * (evalSyl CA)⁻¹
    let B := evalSyl CB * evalAlt pB EB * (evalSyl CB)⁻¹
    let C := evalAlt pC EC
    C2C3ObstructionOrCore n (A * B * C) := by
  intro A B C
  have hAm : A ∈ HC2C3 := HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
    (HC2C3.inv_mem (evalSyl_mem_closure _))
  have hBm : B ∈ HC2C3 := HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
    (HC2C3.inv_mem (evalSyl_mem_closure _))
  have hCm : C ∈ HC2C3 := evalAlt_mem_closure _ _
  rcases hCA with rfl | rfl | rfl <;> rcases hCB with rfl | rfl | rfl
  · exact Or.inr ⟨[], [], pA, pB, pC, bsA, bsB, bsC, EA, EB, EC, Or.inl ⟨rfl, rfl⟩,
      hrA, hrB, hrC, Relation.EqvGen.refl _⟩
  · -- `([], [.c1], [])`: rotate to `([.c1], [], [])` (`B * C * A`)!
    apply C2C3ObstructionOrCore.of_rot hAm hBm hCm
    refine Or.inr ⟨[.c1], [], pB, pC, pA, bsB, bsC, bsA, EB, EC, EA, Or.inr (Or.inl ⟨rfl, rfl⟩),
      hrB, hrC, hrA, ?_⟩
    dsimp [A, B, C]; simp only [evalSyl, one_mul, inv_one, mul_one]
    exact Relation.EqvGen.refl _
  · -- `([], [.c2], [])`: rotate to `([.c2], [], [])` (`B * C * A`)!
    apply C2C3ObstructionOrCore.of_rot hAm hBm hCm
    refine Or.inr ⟨[.c2], [], pB, pC, pA, bsB, bsC, bsA, EB, EC, EA, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      hrB, hrC, hrA, ?_⟩
    dsimp [A, B, C]; simp only [evalSyl, one_mul, inv_one, mul_one]
    exact Relation.EqvGen.refl _
  · exact Or.inr ⟨[.c1], [], pA, pB, pC, bsA, bsB, bsC, EA, EB, EC, Or.inr (Or.inl ⟨rfl, rfl⟩),
      hrA, hrB, hrC, Relation.EqvGen.refl _⟩
  · -- `([.c1], [.c1], [])`: conjugate by `(sylPerm .c1)⁻¹`, giving `([], [], [.c2])`, then rotate twice!
    let g := (sylPerm .c1)⁻¹
    have hg : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure .c1)
    apply C2C3ObstructionOrCore.of_conj hg (HC2C3.mul_mem (HC2C3.mul_mem hAm hBm) hCm)
    have hconj_eq : g * (A * B * C) * g⁻¹ =
        evalAlt pA EA * evalAlt pB EB * (evalSyl [.c2] * evalAlt pC EC * (evalSyl [.c2])⁻¹) := by
      have hC3z : actC ^ (3 : ℤ) = 1 := by
        change actC ^ (3 : ℕ) = 1
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, actC2_mul_actC]
      dsimp [g, A, B, C]
      simp only [evalSyl, mul_one, sylPerm, actC_inv_eq, actC2_inv_eq]
      group
      simp only [hC3z, one_mul, mul_one]
    rw [hconj_eq]
    apply C2C3ObstructionOrCore.of_rot (evalAlt_mem_closure _ _) (evalAlt_mem_closure _ _)
      (HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
        (HC2C3.inv_mem (evalSyl_mem_closure _)))
    apply C2C3ObstructionOrCore.of_rot (evalAlt_mem_closure _ _)
      (HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
        (HC2C3.inv_mem (evalSyl_mem_closure _)))
      (evalAlt_mem_closure _ _)
    refine Or.inr ⟨[.c2], [], pC, pA, pB, bsC, bsA, bsB, EC, EA, EB,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hrC, hrA, hrB, ?_⟩
    simp only [evalSyl, one_mul, inv_one, mul_one]
    exact Relation.EqvGen.refl _
  · exact Or.inr ⟨[.c1], [.c2], pA, pB, pC, bsA, bsB, bsC, EA, EB, EC,
      Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), hrA, hrB, hrC, Relation.EqvGen.refl _⟩
  · exact Or.inr ⟨[.c2], [], pA, pB, pC, bsA, bsB, bsC, EA, EB, EC,
      Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hrA, hrB, hrC, Relation.EqvGen.refl _⟩
  · exact Or.inr ⟨[.c2], [.c1], pA, pB, pC, bsA, bsB, bsC, EA, EB, EC,
      Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))), hrA, hrB, hrC, Relation.EqvGen.refl _⟩
  · -- `([.c2], [.c2], [])`: conjugate by `(sylPerm .c2)⁻¹`, giving `([], [], [.c1])`, then rotate twice!
    let g := (sylPerm .c2)⁻¹
    have hg : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure .c2)
    apply C2C3ObstructionOrCore.of_conj hg (HC2C3.mul_mem (HC2C3.mul_mem hAm hBm) hCm)
    have hconj_eq : g * (A * B * C) * g⁻¹ =
        evalAlt pA EA * evalAlt pB EB * (evalSyl [.c1] * evalAlt pC EC * (evalSyl [.c1])⁻¹) := by
      have hC3z : actC ^ (3 : ℤ) = 1 := by
        change actC ^ (3 : ℕ) = 1
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, actC2_mul_actC]
      dsimp [g, A, B, C]
      simp only [evalSyl, mul_one, sylPerm, actC_inv_eq, actC2_inv_eq]
      group
      simp only [hC3z, one_mul, mul_one]
    rw [hconj_eq]
    apply C2C3ObstructionOrCore.of_rot (evalAlt_mem_closure _ _) (evalAlt_mem_closure _ _)
      (HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
        (HC2C3.inv_mem (evalSyl_mem_closure _)))
    apply C2C3ObstructionOrCore.of_rot (evalAlt_mem_closure _ _)
      (HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
        (HC2C3.inv_mem (evalSyl_mem_closure _)))
      (evalAlt_mem_closure _ _)
    refine Or.inr ⟨[.c1], [], pC, pA, pB, bsC, bsA, bsB, EC, EA, EB,
      Or.inr (Or.inl ⟨rfl, rfl⟩), hrC, hrA, hrB, ?_⟩
    simp only [evalSyl, one_mul, inv_one, mul_one]
    exact Relation.EqvGen.refl _

private theorem c2c3_core_normalize_le1 {n : ℕ}
    {CA CB CC : List C2C3Syl} {pA pB pC bsA bsB bsC : Bool} {EA EB EC : List Bool}
    (hCA : IsShortCCoat CA) (hCB : IsShortCCoat CB) (hCC : IsShortCCoat CC)
    (hrA : IsRot1 EA (baseNeck n bsA))
    (hrB : IsRot1 EB (baseNeck n bsB))
    (hrC : IsRot1 EC (baseNeck n bsC)) :
    let A := evalSyl CA * evalAlt pA EA * (evalSyl CA)⁻¹
    let B := evalSyl CB * evalAlt pB EB * (evalSyl CB)⁻¹
    let C := evalSyl CC * evalAlt pC EC * (evalSyl CC)⁻¹
    C2C3ObstructionOrCore n (A * B * C) := by
  intro A B C
  have hAm : A ∈ HC2C3 := HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
    (HC2C3.inv_mem (evalSyl_mem_closure _))
  have hBm : B ∈ HC2C3 := HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
    (HC2C3.inv_mem (evalSyl_mem_closure _))
  have hCm : C ∈ HC2C3 := HC2C3.mul_mem (HC2C3.mul_mem (evalSyl_mem_closure _) (evalAlt_mem_closure _ _))
    (HC2C3.inv_mem (evalSyl_mem_closure _))
  rcases hCC with rfl | hcc_c1 | hcc_c2
  · have hC_eq : C = evalAlt pC EC := by dsimp [C]; simp [evalSyl]
    rw [hC_eq]
    exact c2c3_core_normalize_le1_aux_nil
      (c2c3_core_normalize_c3_nil hCA hCB hrA.to_isRotEqv hrB.to_isRotEqv hrC.to_isRotEqv)
  · subst hcc_c1
    obtain ⟨DA, hDA, heqA⟩ := conj_c_shortCCoat (c := .c1) (Or.inl rfl) hCA pA EA
    obtain ⟨DB, hDB, heqB⟩ := conj_c_shortCCoat (c := .c1) (Or.inl rfl) hCB pB EB
    let g := (sylPerm .c1)⁻¹
    have hg : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure .c1)
    apply C2C3ObstructionOrCore.of_conj hg (HC2C3.mul_mem (HC2C3.mul_mem hAm hBm) hCm)
    have hconj : g * (A * B * C) * g⁻¹ =
        (g * A * g⁻¹) * (g * B * g⁻¹) * evalAlt pC EC := by
      dsimp [g, C]; simp only [evalSyl, mul_one]; group
    rw [hconj]; dsimp only [g, A, B]; rw [inv_inv, heqA, heqB]
    exact c2c3_core_normalize_c3_nil hDA hDB hrA.to_isRotEqv hrB.to_isRotEqv hrC.to_isRotEqv
  · subst hcc_c2
    obtain ⟨DA, hDA, heqA⟩ := conj_c_shortCCoat (c := .c2) (Or.inr rfl) hCA pA EA
    obtain ⟨DB, hDB, heqB⟩ := conj_c_shortCCoat (c := .c2) (Or.inr rfl) hCB pB EB
    let g := (sylPerm .c2)⁻¹
    have hg : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure .c2)
    apply C2C3ObstructionOrCore.of_conj hg (HC2C3.mul_mem (HC2C3.mul_mem hAm hBm) hCm)
    have hconj : g * (A * B * C) * g⁻¹ =
        (g * A * g⁻¹) * (g * B * g⁻¹) * evalAlt pC EC := by
      dsimp [g, C]; simp only [evalSyl, mul_one]; group
    rw [hconj]; dsimp only [g, A, B]; rw [inv_inv, heqA, heqB]
    exact c2c3_core_normalize_c3_nil hDA hDB hrA.to_isRotEqv hrB.to_isRotEqv hrC.to_isRotEqv
where
  c2c3_core_normalize_le1_aux_nil {W : Equiv.Perm RedC2C3}
      (h : C2C3ObstructionOrCore n W) : C2C3ObstructionOrCore n W := h

private theorem single_tConj_obstruction {n : ℕ} (hn : 3 ≤ n)
    {F : Equiv.Perm RedC2C3} (hF : IsTConjC2C3 n F) :
    2 ≤ (cycRedC2C3 (evalWord F)).length ∧
    (1 ≤ cycAdjTT (cycRedC2C3 (evalWord F)) ∨ 1 ≤ cycRun3 (cycRedC2C3 (evalWord F))) := by
  obtain ⟨C, p, b_sign, E, _, hrotE, rfl⟩ := hF
  have hE_ne : E ≠ [] := by
    have hl := hrotE.length_eq; rw [baseNeck_length] at hl
    exact List.ne_nil_of_length_pos (by omega)
  have hrot1 : IsRotEqv (cycRedC2C3 (evalWord (evalSyl C * evalAlt p E * (evalSyl C)⁻¹)))
      (cycRedC2C3 (evalWord (evalAlt p E))) :=
    isRotEqv_cycRed_conj_closure (evalSyl_mem_closure C) (evalAlt_mem_closure p E)
  have hrot2 : IsRotEqv (cycRedC2C3 (evalWord (evalAlt p E))) E := by
    cases p
    · dsimp [evalAlt]
      rw [evalWord_evalSyl (isRedC2C3_wordB E), cycRedC2C3_wordB hE_ne]
      exact Relation.EqvGen.refl E
    · dsimp [evalAlt]
      have hrA := isRotEqv_cycRed_conj_closure (sylPerm_mem_closure .a) (evalSyl_mem_closure (wordB E))
      dsimp [sylPerm] at hrA
      rw [evalWord_evalSyl (isRedC2C3_wordB E), cycRedC2C3_wordB hE_ne] at hrA
      exact hrA
  have hrot_all : IsRotEqv (cycRedC2C3 (evalWord (evalSyl C * evalAlt p E * (evalSyl C)⁻¹)))
      (baseNeck n b_sign) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ hrot1 hrot2) hrotE.to_isRotEqv
  rw [isRotEqv_length hrot_all, cycAdjTT_of_isRotEqv hrot_all, cycRun3_of_isRotEqv hrot_all]
  refine ⟨by rw [baseNeck_length]; omega, Or.inl ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  cases b_sign
  · dsimp [baseNeck]
    simpa [List.replicate_succ, List.append_assoc] using
      cycAdjTT_pos_of_pair [] (true :: true :: List.replicate k true ++ List.replicate (k + 3) false)
  · dsimp [baseNeck]
    simpa [List.replicate_succ, List.append_assoc] using
      cycAdjTT_pos_of_pair [] (true :: List.replicate k true ++ List.replicate (k + 4) false)

private theorem c2c3_two_same_one_diff {n : ℕ} (hn : 3 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    {C₁ C₂ C₃ : List C2C3Syl} {p₁ p₂ p₃ bs₁ bs₂ bs₃ : Bool} {E₁ E₂ E₃ : List Bool}
    (hC₁ : isRedC2C3 C₁ = true) (hm₁ : InnerMinC2C3 C₁ p₁ E₁)
    (hr₁ : IsRot1 E₁ (baseNeck n bs₁)) (hne₁ : C₁ ≠ [])
    (hF₁ : F₁ = evalSyl C₁ * evalAlt p₁ E₁ * (evalSyl C₁)⁻¹)
    (hC₂ : isRedC2C3 C₂ = true) (hm₂ : InnerMinC2C3 C₂ p₂ E₂)
    (hr₂ : IsRot1 E₂ (baseNeck n bs₂)) (hne₂ : C₂ ≠ [])
    (hF₂ : F₂ = evalSyl C₂ * evalAlt p₂ E₂ * (evalSyl C₂)⁻¹)
    (hC₃ : isRedC2C3 C₃ = true) (hm₃ : InnerMinC2C3 C₃ p₃ E₃)
    (hr₃ : IsRot1 E₃ (baseNeck n bs₃)) (hne₃ : C₃ ≠ [])
    (hF₃ : F₃ = evalSyl C₃ * evalAlt p₃ E₃ * (evalSyl C₃)⁻¹)
    (h12 : isASyl (C₁.headD .a) = isASyl (C₂.headD .a))
    (h13 : isASyl (C₁.headD .a) ≠ isASyl (C₃.headD .a))
    (ih : ∀ G₁ G₂ G₃, IsTConjC2C3 n G₁ → IsTConjC2C3 n G₂ → IsTConjC2C3 n G₃ →
      c2c3Measure G₁ G₂ G₃ < c2c3Measure F₁ F₂ F₃ → C2C3ObstructionOrCore n (G₁ * G₂ * G₃)) :
    C2C3ObstructionOrCore n (F₁ * F₂ * F₃) := by
  have htc₁ : IsTConjC2C3 n F₁ := ⟨C₁, p₁, bs₁, E₁, hC₁, hr₁, hF₁⟩
  have htc₂ : IsTConjC2C3 n F₂ := ⟨C₂, p₂, bs₂, E₂, hC₂, hr₂, hF₂⟩
  have htc₃ : IsTConjC2C3 n F₃ := ⟨C₃, p₃, bs₃, E₃, hC₃, hr₃, hF₃⟩
  let L₁ := evalWord F₁
  let L₂ := evalWord F₂
  let L₃ := evalWord F₃
  have hnf₁ := (innerMinC2C3_normal_form hn hC₁ hm₁ hr₁).2 hne₁
  have hnf₂ := (innerMinC2C3_normal_form hn hC₂ hm₂ hr₂).2 hne₂
  have hnf₃ := (innerMinC2C3_normal_form hn hC₃ hm₃ hr₃).2 hne₃
  rw [← hF₁] at hnf₁; rw [← hF₂] at hnf₂; rw [← hF₃] at hnf₃
  let b := isASyl (C₁.headD .a)
  have hL₁_hd : isASyl (L₁.headD .a) = b := hnf₁.2.1
  have hL₁_lt : isASyl (L₁.getLastD .a) = b := hnf₁.2.2.1
  have hL₂_hd : isASyl (L₂.headD .a) = b := hnf₂.2.1.trans h12.symm
  have hL₂_lt : isASyl (L₂.getLastD .a) = b := hnf₂.2.2.1.trans h12.symm
  have hL₃_hd : isASyl (L₃.headD .a) ≠ b := fun h => h13 (hnf₃.2.1.symm.trans h).symm
  have hL₃_lt : isASyl (L₃.getLastD .a) ≠ b := fun h => h13 (hnf₃.2.2.1.symm.trans h).symm
  obtain ⟨P_L₃, W_L₃, S_L₃, _, _, _, hL₃_sp, _, _, _, hWL₃_clen, hWL₃_bad, _, _, _, _, _, _, _⟩ :=
    hnf₃.2.2.2.2
  have hL₃_ne : L₃ ≠ [] := List.ne_nil_of_length_pos (by dsimp [L₃]; rw [hnf₃.1]; omega)
  have hR₁₂_eq : evalWord (F₁ * F₂) = evalList (L₁ ++ L₂) := by
    have hev : F₁ * F₂ = evalSyl (L₁ ++ L₂) := by
      rw [evalSyl_append, evalSyl_evalWord htc₁.mem_closure, evalSyl_evalWord htc₂.mem_closure]
    rw [hev, evalWord_evalSyl_eq_evalList]
  obtain ⟨Xk, DY, Yk, _, hXk_red, hYk_red, hL₂_sp, hL₁_sp, hseam⟩ :=
    cancelSeamC2C3_spec (evalWord_isRedC2C3 F₁) (evalWord_isRedC2C3 F₂)
  change L₂ = DY ++ Yk at hL₂_sp
  change L₁ = Xk ++ revInvList DY at hL₁_sp
  rcases hseam with ⟨hred_12, hcat_red⟩ | ⟨Xb, Yb, x, hXk_eq, hYk_eq, hx_c, hred_12, hcat_red⟩
  · by_cases hXk_nil : Xk = []
    · subst hXk_nil
      by_cases hYk_nil : Yk = []
      · -- `F₁ * F₂ = 1`!
        subst hYk_nil
        have h12_one : F₁ * F₂ = 1 := by
          have hw0 : evalWord (F₁ * F₂) = [] := by rw [hR₁₂_eq, hred_12]; rfl
          rw [← evalSyl_evalWord (HC2C3.mul_mem htc₁.mem_closure htc₂.mem_closure), hw0]
          rfl
        rw [h12_one, one_mul]
        exact Or.inl (single_tConj_obstruction hn htc₃)
      · -- `Xk = [], Yk ≠ []`: Hurwitz slide `(F₁ * F₂ * F₁⁻¹, F₁, F₃)` shrinks `Ψ`!
        have hF12_ev : F₁ * F₂ = evalSyl Yk := by
          rw [← evalSyl_evalWord (HC2C3.mul_mem htc₁.mem_closure htc₂.mem_closure),
            hR₁₂_eq, hred_12, List.nil_append]
        have hL₁_len : L₁.length = DY.length := by
          rw [hL₁_sp, List.nil_append, revInvList_length]
        have hL₂_len : L₂.length = DY.length + Yk.length := by
          rw [hL₂_sp, List.length_append]
        have hYk_lt : isASyl (Yk.getLastD .a) = b := by
          rw [← getLastD_append_ne_nil_c .a DY Yk hYk_nil, ← hL₂_sp]; exact hL₂_lt
        have hrevL₁_ne : revInvList L₁ ≠ [] := by
          intro h0; have hl := congrArg List.length h0
          rw [revInvList_length] at hl; dsimp [L₁] at hl; rw [hnf₁.1] at hl; omega
        have hrevL₁_hd : isASyl ((revInvList L₁).headD .c1) = b := by
          have hne_L₁ : L₁ ≠ [] := List.ne_nil_of_length_pos (by dsimp [L₁]; rw [hnf₁.1]; omega)
          obtain ⟨Li, l_last, _, hLi_eq⟩ := splitSnoc_spec L₁ hne_L₁
          have hll : isASyl l_last = b := by
            rw [hLi_eq, getLastD_concat_c] at hL₁_lt; exact hL₁_lt
          rw [hLi_eq, revInvList_append]; simp [revInvList, isASyl_revInvSyl, hll]
        let G₁ := F₁ * F₂ * F₁⁻¹
        have hG₁_ev : G₁ = evalSyl (Yk ++ revInvList L₁) := by
          dsimp [G₁]
          rw [hF12_ev, evalSyl_append, evalSyl_revInvList, evalSyl_evalWord htc₁.mem_closure]
        have hG₁_len : (evalWord G₁).length ≤ L₂.length - 1 := by
          rw [hG₁_ev, evalWord_evalSyl_eq_evalList]
          have hb1 := evalList_append_merge_len_le hYk_nil hrevL₁_ne (by rw [hYk_lt, hrevL₁_hd])
          rw [revInvList_length] at hb1; omega
        have hprod_eq : G₁ * F₁ * F₃ = F₁ * F₂ * F₃ := by dsimp [G₁]; group
        rw [← hprod_eq]
        exact ih G₁ F₁ F₃ (htc₂.conj htc₁.mem_closure) htc₁ htc₃
          (c2c3Measure_lt_of_psi (by dsimp [L₁, L₂, L₃] at hG₁_len ⊢; omega))
    · by_cases hYk_nil : Yk = []
      · -- `Yk = [], Xk ≠ []`: Hurwitz slide `(F₂, F₂⁻¹ * F₁ * F₂, F₃)` shrinks `Ψ`!
        subst hYk_nil
        have hF12_ev : F₁ * F₂ = evalSyl Xk := by
          rw [← evalSyl_evalWord (HC2C3.mul_mem htc₁.mem_closure htc₂.mem_closure),
            hR₁₂_eq, hred_12, List.append_nil]
        have hL₂_len : L₂.length = DY.length := by rw [hL₂_sp, List.append_nil]
        have hL₁_len : L₁.length = Xk.length + DY.length := by
          rw [hL₁_sp, List.length_append, revInvList_length]
        have hXk_hd : isASyl (Xk.headD .c1) = b := by
          rcases Xk with _ | ⟨x₀, _⟩
          · exact absurd rfl hXk_nil
          · rw [hL₁_sp] at hL₁_hd; exact hL₁_hd
        have hrevL₂_ne : revInvList L₂ ≠ [] := by
          intro h0; have hl := congrArg List.length h0
          rw [revInvList_length] at hl; dsimp [L₂] at hl; rw [hnf₂.1] at hl; omega
        have hrevL₂_lt : isASyl ((revInvList L₂).getLastD .a) = b := by
          have hne_L₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by dsimp [L₂]; rw [hnf₂.1]; omega)
          rcases hL2c : L₂ with _ | ⟨y₀, ytl⟩
          · exact absurd hL2c hne_L₂
          · have hy0 : isASyl y₀ = b := by rw [hL2c] at hL₂_hd; exact hL₂_hd
            have hrev : revInvList (y₀ :: ytl) = revInvList ytl ++ [revInvSyl y₀] := by
              simp [revInvList]
            rw [hrev, getLastD_concat_c, isASyl_revInvSyl, hy0]
        let G₂ := F₂⁻¹ * F₁ * F₂
        have hG₂_ev : G₂ = evalSyl (revInvList L₂ ++ Xk) := by
          dsimp [G₂]
          rw [mul_assoc, hF12_ev, evalSyl_append, evalSyl_revInvList,
            evalSyl_evalWord htc₂.mem_closure]
        have hG₂_len : (evalWord G₂).length ≤ L₁.length - 1 := by
          rw [hG₂_ev, evalWord_evalSyl_eq_evalList]
          have hb2 := evalList_append_merge_len_le hrevL₂_ne hXk_nil (by rw [hrevL₂_lt, hXk_hd])
          rw [revInvList_length] at hb2; omega
        have hprod_eq : F₂ * G₂ * F₃ = F₁ * F₂ * F₃ := by dsimp [G₂]; group
        rw [← hprod_eq]
        exact ih F₂ G₂ F₃ htc₂ (htc₁.conj (HC2C3.inv_mem htc₂.mem_closure)) htc₃
          (c2c3Measure_lt_of_psi (by dsimp [L₁, L₂, L₃] at hG₂_len ⊢; omega))
      · -- Both `Xk ≠ []` and `Yk ≠ []`: `(Xk ++ Yk) ++ L₃` is already cyclically reduced!
        let R₁₂ := Xk ++ Yk
        have hR_ne : R₁₂ ≠ [] := by simp [R₁₂, hXk_nil]
        have hR_hd : isASyl (R₁₂.headD .a) = b := by
          dsimp [R₁₂]; rw [headD_append_ne_nil_c _ Yk hXk_nil]
          rw [hL₁_sp, headD_append_ne_nil_c _ _ hXk_nil] at hL₁_hd; exact hL₁_hd
        have hR_lt : isASyl (R₁₂.getLastD .a) = b := by
          dsimp [R₁₂]; rw [getLastD_append_ne_nil_c _ Xk Yk hYk_nil]
          rw [hL₂_sp, getLastD_append_ne_nil_c _ DY Yk hYk_nil] at hL₂_lt; exact hL₂_lt
        have hRL₃_red : isRedC2C3 (R₁₂ ++ L₃) = true := by
          rw [isRedC2C3_append_iff]
          obtain ⟨Ri, r_last, _, hRi_eq⟩ := splitSnoc_spec R₁₂ hR_ne
          rcases hL3c : L₃ with _ | ⟨l₀, ltl⟩
          · exact absurd hL3c hL₃_ne
          · have hrl_b : isASyl r_last = b := by rw [hRi_eq, getLastD_concat_c] at hR_lt; exact hR_lt
            have hl0_nb : isASyl l₀ ≠ b := by rw [hL3c] at hL₃_hd; exact hL₃_hd
            have hgl : R₁₂.getLast? = some r_last := by rw [hRi_eq, List.getLast?_concat]
            have hL3_red : isRedC2C3 (l₀ :: ltl) = true := by rw [← hL3c]; exact evalWord_isRedC2C3 F₃
            rw [hcat_red, hL3_red, hgl]
            simp [bne_iff_ne, hrl_b, hl0_nb.symm]
        have hW_ev : evalWord (F₁ * F₂ * F₃) = R₁₂ ++ L₃ := by
          have hev : F₁ * F₂ * F₃ = evalSyl (R₁₂ ++ L₃) := by
            rw [evalSyl_append]
            have h12_ev : F₁ * F₂ = evalSyl R₁₂ := by
              rw [← evalSyl_evalWord (HC2C3.mul_mem htc₁.mem_closure htc₂.mem_closure),
                hR₁₂_eq, hred_12]
            rw [h12_ev, evalSyl_evalWord htc₃.mem_closure]
          rw [hev, evalWord_evalSyl hRL₃_red]
        have hcyc_eq : cycRedC2C3 (R₁₂ ++ L₃) = cResidues (R₁₂ ++ L₃) := by
          apply cycRedC2C3_of_ends_ne
          rw [headD_append_ne_nil_c _ L₃ hR_ne, getLastD_append_ne_nil_c _ R₁₂ L₃ hL₃_ne, hR_hd]
          exact hL₃_lt.symm
        left
        have hL₃_c : cResidues L₃ = cResidues P_L₃ ++ cResidues W_L₃ ++ cResidues S_L₃ := by
          dsimp [L₃]; rw [hL₃_sp, cResidues_append, cResidues_append]
        have hcat_c : cResidues (R₁₂ ++ L₃) =
            (cResidues R₁₂ ++ cResidues P_L₃) ++ cResidues W_L₃ ++ cResidues S_L₃ := by
          rw [cResidues_append, hL₃_c]; simp [List.append_assoc]
        rw [hW_ev, hcyc_eq, hcat_c]
        refine ⟨?_, hWL₃_bad.infix_obstruction _ _⟩
        simp only [List.length_append, hWL₃_clen]; omega
  · -- Merged seam `R₁₂ = Xb ++ [revInvSyl x] ++ Yb` (`isASyl x = false`, so `b = false`!):
    let m := revInvSyl x
    let R₁₂ := Xb ++ [m] ++ Yb
    have hR_ne : R₁₂ ≠ [] := by simp [R₁₂]
    have hm_b : isASyl m = isASyl x := isASyl_revInvSyl x
    have hR_hd : isASyl (R₁₂.headD .a) = b := by
      rcases Xb with _ | ⟨x₀, xtl⟩
      · dsimp [R₁₂]
        have hx1 : isASyl (L₁.headD .a) = isASyl x := by rw [hL₁_sp, hXk_eq]; rfl
        rw [hm_b, ← hx1, hL₁_hd]
      · dsimp [R₁₂]
        have hx0 : isASyl (L₁.headD .a) = isASyl x₀ := by rw [hL₁_sp, hXk_eq]; rfl
        rw [← hx0, hL₁_hd]
    have hR_lt : isASyl (R₁₂.getLastD .a) = b := by
      by_cases hYb : Yb = []
      · subst hYb
        have hcat_m : R₁₂ = Xb ++ [m] := by simp [R₁₂]
        rw [hcat_m, getLastD_concat_c, hm_b]
        have hy_lt : isASyl (L₂.getLastD .a) = isASyl x := by
          rw [hL₂_sp, hYk_eq]; exact congrArg isASyl (getLastD_concat_c .a x DY)
        rw [← hy_lt, hL₂_lt]
      · dsimp [R₁₂]
        rw [getLastD_append_ne_nil_c _ (Xb ++ [m]) Yb hYb]
        have hyb_lt : isASyl (L₂.getLastD .a) = isASyl (Yb.getLastD .a) := by
          rw [hL₂_sp, hYk_eq, show DY ++ (x :: Yb) = (DY ++ [x]) ++ Yb by simp [List.append_assoc],
            getLastD_append_ne_nil_c _ (DY ++ [x]) Yb hYb]
        rw [← hyb_lt, hL₂_lt]
    have hRL₃_red : isRedC2C3 (R₁₂ ++ L₃) = true := by
      rw [isRedC2C3_append_iff]
      obtain ⟨Ri, r_last, _, hRi_eq⟩ := splitSnoc_spec R₁₂ hR_ne
      rcases hL3c : L₃ with _ | ⟨l₀, ltl⟩
      · exact absurd hL3c hL₃_ne
      · have hrl_b : isASyl r_last = b := by rw [hRi_eq, getLastD_concat_c] at hR_lt; exact hR_lt
        have hl0_nb : isASyl l₀ ≠ b := by rw [hL3c] at hL₃_hd; exact hL₃_hd
        have hgl : R₁₂.getLast? = some r_last := by rw [hRi_eq, List.getLast?_concat]
        have hL3_red : isRedC2C3 (l₀ :: ltl) = true := by rw [← hL3c]; exact evalWord_isRedC2C3 F₃
        rw [hcat_red, hL3_red, hgl]
        simp [bne_iff_ne, hrl_b, hl0_nb.symm]
    have hW_ev : evalWord (F₁ * F₂ * F₃) = R₁₂ ++ L₃ := by
      have hev : F₁ * F₂ * F₃ = evalSyl (R₁₂ ++ L₃) := by
        rw [evalSyl_append]
        have h12_ev : F₁ * F₂ = evalSyl R₁₂ := by
          rw [← evalSyl_evalWord (HC2C3.mul_mem htc₁.mem_closure htc₂.mem_closure),
            hR₁₂_eq, hred_12]
        rw [h12_ev, evalSyl_evalWord htc₃.mem_closure]
      rw [hev, evalWord_evalSyl hRL₃_red]
    have hcyc_eq : cycRedC2C3 (R₁₂ ++ L₃) = cResidues (R₁₂ ++ L₃) := by
      apply cycRedC2C3_of_ends_ne
      rw [headD_append_ne_nil_c _ L₃ hR_ne, getLastD_append_ne_nil_c _ R₁₂ L₃ hL₃_ne, hR_hd]
      exact hL₃_lt.symm
    left
    have hL₃_c : cResidues L₃ = cResidues P_L₃ ++ cResidues W_L₃ ++ cResidues S_L₃ := by
      dsimp [L₃]; rw [hL₃_sp, cResidues_append, cResidues_append]
    have hcat_c : cResidues (R₁₂ ++ L₃) =
        (cResidues R₁₂ ++ cResidues P_L₃) ++ cResidues W_L₃ ++ cResidues S_L₃ := by
      rw [cResidues_append, hL₃_c]; simp [List.append_assoc]
    rw [hW_ev, hcyc_eq, hcat_c]
    refine ⟨?_, hWL₃_bad.infix_obstruction _ _⟩
    simp only [List.length_append, hWL₃_clen]; omega

private theorem c2c3_zero_coat_mid_ge2 {n : ℕ} (hn : 3 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    (htc₁ : IsTConjC2C3 n F₁) (htc₂ : IsTConjC2C3 n F₂) (htc₃ : IsTConjC2C3 n F₃)
    {C₂ C₃ : List C2C3Syl}
    (hc₂_pos : 1 ≤ C₂.length) (hc₃_pos : 1 ≤ C₃.length)
    (hsum_ge3 : 3 ≤ C₂.length + C₃.length)
    {b₂ b₃ : Bool} (hb₂₃ : b₂ ≠ b₃)
    (hL₂_len : (evalWord F₂).length = 2 * C₂.length + 4 * n + 1)
    (hL₃_len : (evalWord F₃).length = 2 * C₃.length + 4 * n + 1)
    (hL₂_lt : isASyl ((evalWord F₂).getLastD .a) = b₂)
    (hL₃_hd : isASyl ((evalWord F₃).headD .a) = b₃)
    {P_R₂ W_R₂ S_R₂ P_L₃ W_L₃ S_L₃ : List C2C3Syl}
    (hL₂_coreR : evalWord F₂ = P_R₂ ++ W_R₂ ++ S_R₂)
    (hPR₂_len : P_R₂.length = C₂.length + 4 * n - 7)
    (hWR₂_clen : (cResidues W_R₂).length = 4)
    (hWR₂_bad : HasWindow4Bad (cResidues W_R₂))
    (hL₃_coreL : evalWord F₃ = P_L₃ ++ W_L₃ ++ S_L₃)
    (hPL₃_len : P_L₃.length = C₃.length + 1)
    (hWL₃_len : W_L₃.length = 7)
    (hSL₃_len : S_L₃.length = C₃.length + 4 * n - 7)
    (hWL₃_clen : (cResidues W_L₃).length = 4)
    (hWL₃_bad : HasWindow4Bad (cResidues W_L₃))
    {L₃_keep DR L₁_tail Mid₁ DL_inv L₂_keep : List C2C3Syl}
    (hL₃_sp1 : evalWord F₃ = L₃_keep ++ revInvList DR)
    (hseamR : (evalList (evalWord F₃ ++ evalWord F₁) = L₃_keep ++ L₁_tail ∧
                isRedC2C3 (L₃_keep ++ L₁_tail) = true) ∨
              ∃ (XbR YbR : List C2C3Syl) (xR : C2C3Syl),
                L₃_keep = XbR ++ [xR] ∧ L₁_tail = xR :: YbR ∧ isASyl xR = false ∧
                evalList (evalWord F₃ ++ evalWord F₁) = XbR ++ [revInvSyl xR] ++ YbR ∧
                isRedC2C3 (XbR ++ [revInvSyl xR] ++ YbR) = true)
    (hMid₁_red : isRedC2C3 Mid₁ = true)
    (hL₂_sp1 : evalWord F₂ = DL_inv ++ L₂_keep)
    (hL₁t_sp : L₁_tail = Mid₁ ++ revInvList DL_inv)
    (hseamL : (evalList (L₁_tail ++ evalWord F₂) = Mid₁ ++ L₂_keep ∧
                isRedC2C3 (Mid₁ ++ L₂_keep) = true) ∨
              ∃ (XbL YbL : List C2C3Syl) (xL : C2C3Syl),
                Mid₁ = XbL ++ [xL] ∧ L₂_keep = xL :: YbL ∧ isASyl xL = false ∧
                evalList (L₁_tail ++ evalWord F₂) = XbL ++ [revInvSyl xL] ++ YbL ∧
                isRedC2C3 (XbL ++ [revInvSyl xL] ++ YbL) = true)
    {m₁ m₂ : C2C3Syl} {m_rest : List C2C3Syl}
    (hMid_cases : Mid₁ = m₁ :: m₂ :: m_rest)
    (hk_4n : DR.length + (revInvList DL_inv).length ≤ 4 * n) :
    2 ≤ (cycRedC2C3 (evalWord (F₂ * F₃ * F₁))).length ∧
    (1 ≤ cycAdjTT (cycRedC2C3 (evalWord (F₂ * F₃ * F₁))) ∨
     1 ≤ cycRun3 (cycRedC2C3 (evalWord (F₂ * F₃ * F₁)))) := by
  let DL := revInvList DL_inv
  have hDL_len : DL.length = DL_inv.length := revInvList_length DL_inv
  have hk_4n' : DR.length + DL_inv.length ≤ 4 * n := by rwa [revInvList_length] at hk_4n
  have h_after_R :
      ∃ (L₃_base : List C2C3Syl) (m₁' : C2C3Syl),
        (∃ dropR, dropR.length ≤ DR.length + 1 ∧ evalWord F₃ = L₃_base ++ dropR) ∧
        isASyl m₁' = isASyl m₁ ∧
        evalWord (F₂ * F₃ * F₁) = evalWord F₂ ++ L₃_base ++ (m₁' :: m₂ :: m_rest) ++ DL := by
    rcases hseamR with ⟨hredR, hcatR⟩ | ⟨XbR, YbR, xR, hXkR, hYkR, hxR_c, hredR, hcatR⟩
    · have hcat_eq : L₃_keep ++ L₁_tail = L₃_keep ++ (m₁ :: m₂ :: m_rest) ++ DL := by
        rw [hL₁t_sp, hMid_cases, List.append_assoc]
      have hL₃k_ne : L₃_keep ≠ [] := by
        have hl := congrArg List.length hL₃_sp1
        rw [hL₃_len, List.length_append, revInvList_length] at hl
        exact List.ne_nil_of_length_pos (by omega)
      have hL₃k_hd : isASyl (L₃_keep.headD .a) = b₃ := by
        rw [hL₃_sp1, headD_append_ne_nil_c _ _ hL₃k_ne] at hL₃_hd; exact hL₃_hd
      have hfull_red : isRedC2C3 (evalWord F₂ ++ (L₃_keep ++ L₁_tail)) = true := by
        rw [isRedC2C3_append_iff]
        have hneL₂ : evalWord F₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨L₂i, l₂_l, _, hL₂i_eq⟩ := splitSnoc_spec (evalWord F₂) hneL₂
        rcases hL3kc : L₃_keep with _ | ⟨z₀, ztl⟩
        · exact absurd hL3kc hL₃k_ne
        · have hz0 : isASyl z₀ = b₃ := by rw [hL3kc] at hL₃k_hd; exact hL₃k_hd
          have hl2 : isASyl l₂_l = b₂ := by rw [hL₂i_eq, getLastD_concat_c] at hL₂_lt; exact hL₂_lt
          have hgl : (evalWord F₂).getLast? = some l₂_l := by rw [hL₂i_eq, List.getLast?_concat]
          have h2r : isRedC2C3 (evalWord F₂) = true := evalWord_isRedC2C3 F₂
          have hcr : isRedC2C3 (z₀ :: ztl ++ L₁_tail) = true := by rwa [← hL3kc]
          rw [h2r, hcr, hgl]; simp [bne_iff_ne, hl2, hz0, hb₂₃]
      have hfull_red' : isRedC2C3 (evalWord F₂ ++ L₃_keep ++ (m₁ :: m₂ :: m_rest) ++ DL) = true := by
        rw [hcat_eq] at hfull_red; simpa [List.append_assoc] using hfull_red
      have hev_231 : F₂ * F₃ * F₁ = evalSyl (evalWord F₂ ++ L₃_keep ++ (m₁ :: m₂ :: m_rest) ++ DL) := by
        have h31 : F₃ * F₁ = evalSyl (L₃_keep ++ L₁_tail) := by
          have h1 := evalWord_evalSyl_eq_evalList (evalWord F₃ ++ evalWord F₁)
          rw [evalSyl_append, evalSyl_evalWord htc₃.mem_closure,
            evalSyl_evalWord htc₁.mem_closure] at h1
          rw [← evalSyl_evalWord (HC2C3.mul_mem htc₃.mem_closure htc₁.mem_closure), h1, hredR]
        conv_lhs => rw [mul_assoc, h31, ← evalSyl_evalWord htc₂.mem_closure]
        rw [← evalSyl_append, hcat_eq]; simp [List.append_assoc]
      exact ⟨L₃_keep, m₁,
        ⟨revInvList DR, by rw [revInvList_length]; omega, hL₃_sp1⟩,
        rfl, by rw [hev_231, evalWord_evalSyl hfull_red']⟩
    · have hyR_eq : xR = m₁ ∧ YbR = (m₂ :: m_rest) ++ DL := by
        have h1 : xR :: YbR = m₁ :: ((m₂ :: m_rest) ++ DL) := by
          rw [← hYkR, hL₁t_sp, hMid_cases]; rfl
        exact List.cons.inj h1
      rcases hyR_eq with ⟨rfl, hYbR_eq⟩
      have hXbR_ne : XbR ≠ [] := by
        have hl := congrArg List.length hL₃_sp1
        rw [hXkR, hL₃_len, List.length_append, List.length_append, revInvList_length] at hl
        exact List.ne_nil_of_length_pos (by simp at hl; omega)
      have hXbR_hd : isASyl (XbR.headD .a) = b₃ := by
        rw [hL₃_sp1, hXkR, List.append_assoc, headD_append_ne_nil_c _ _ hXbR_ne] at hL₃_hd
        exact hL₃_hd
      let mR := revInvSyl xR
      have hcat_eq : XbR ++ [mR] ++ YbR = XbR ++ (mR :: m₂ :: m_rest) ++ DL := by
        rw [hYbR_eq]; simp [List.append_assoc]
      have hfull_red : isRedC2C3 (evalWord F₂ ++ (XbR ++ [mR] ++ YbR)) = true := by
        rw [isRedC2C3_append_iff]
        have hneL₂ : evalWord F₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
        obtain ⟨L₂i, l₂_l, _, hL₂i_eq⟩ := splitSnoc_spec (evalWord F₂) hneL₂
        rcases hXbc : XbR with _ | ⟨z₀, ztl⟩
        · exact absurd hXbc hXbR_ne
        · have hz0 : isASyl z₀ = b₃ := by rw [hXbc] at hXbR_hd; exact hXbR_hd
          have hl2 : isASyl l₂_l = b₂ := by rw [hL₂i_eq, getLastD_concat_c] at hL₂_lt; exact hL₂_lt
          have hgl : (evalWord F₂).getLast? = some l₂_l := by rw [hL₂i_eq, List.getLast?_concat]
          have h2r : isRedC2C3 (evalWord F₂) = true := evalWord_isRedC2C3 F₂
          have hcr : isRedC2C3 (z₀ :: ztl ++ [mR] ++ YbR) = true := by rwa [← hXbc]
          rw [h2r, hcr, hgl]; simp [bne_iff_ne, hl2, hz0, hb₂₃]
      have hfull_red' : isRedC2C3 (evalWord F₂ ++ XbR ++ (mR :: m₂ :: m_rest) ++ DL) = true := by
        rw [hcat_eq] at hfull_red; simpa [List.append_assoc] using hfull_red
      have hev_231 : F₂ * F₃ * F₁ = evalSyl (evalWord F₂ ++ XbR ++ (mR :: m₂ :: m_rest) ++ DL) := by
        have h31 : F₃ * F₁ = evalSyl (XbR ++ [mR] ++ YbR) := by
          have h1 := evalWord_evalSyl_eq_evalList (evalWord F₃ ++ evalWord F₁)
          rw [evalSyl_append, evalSyl_evalWord htc₃.mem_closure,
            evalSyl_evalWord htc₁.mem_closure] at h1
          rw [← evalSyl_evalWord (HC2C3.mul_mem htc₃.mem_closure htc₁.mem_closure), h1, hredR]
        conv_lhs => rw [mul_assoc, h31, ← evalSyl_evalWord htc₂.mem_closure]
        rw [← evalSyl_append, hcat_eq]; simp [List.append_assoc]
      refine ⟨XbR, mR, ⟨[xR] ++ revInvList DR, by simp [revInvList_length], ?_⟩,
        isASyl_revInvSyl xR, by rw [hev_231, evalWord_evalSyl hfull_red']⟩
      rw [hL₃_sp1, hXkR, List.append_assoc]
  obtain ⟨L₃_base, m₁', ⟨dropR, hdropR_len, hL₃_sp_b⟩, hm₁'_b, hW_eq⟩ := h_after_R
  have hW_shape : evalWord F₂ ++ L₃_base ++ (m₁' :: m₂ :: m_rest) ++ DL =
      (DL_inv ++ (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest))) ++ revInvList DL_inv := by
    rw [hL₂_sp1]; simp [DL, List.append_assoc]
  rw [hW_eq, hW_shape, cycRedC2C3_conj_cancel_prefix]
  have h_cyc_final :
      ∃ (L₂_base : List C2C3Syl) (pre_c suf_c : List Bool),
        (∃ dropL, dropL.length ≤ DL.length + 1 ∧ evalWord F₂ = dropL ++ L₂_base) ∧
        cycRedC2C3 (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)) =
          pre_c ++ cResidues L₂_base ++ cResidues L₃_base ++ suf_c := by
    have hL₂k_ne : L₂_keep ≠ [] := by
      have hl := congrArg List.length hL₂_sp1
      rw [hL₂_len, List.length_append] at hl
      exact List.ne_nil_of_length_pos (by omega)
    obtain ⟨m_init, m_last, _, hm_sp⟩ := splitSnoc_spec (m₂ :: m_rest) (by simp)
    have hMid_snoc : Mid₁ = (m₁ :: m_init) ++ [m_last] := by rw [hMid_cases, hm_sp]; rfl
    have hMid'_snoc : (m₁' :: m₂ :: m_rest) = (m₁' :: m_init) ++ [m_last] := by rw [hm_sp]; rfl
    rcases hseamL with ⟨_, hcatL⟩ | ⟨XbL, YbL, xL, hXkL, hYkL, hxL_c, _, _⟩
    · rcases hL2kc : L₂_keep with _ | ⟨y₀, ytl⟩
      · exact absurd hL2kc hL₂k_ne
      · have hcatL' : isRedC2C3 (((m₁ :: m_init) ++ [m_last]) ++ (y₀ :: ytl)) = true := by
          rwa [← hMid_snoc, ← hL2kc]
        rw [isRedC2C3_append_iff, List.getLast?_concat] at hcatL'
        simp only [Bool.and_eq_true, List.head?_cons] at hcatL'
        have hml_ne_y0 : isASyl y₀ ≠ isASyl m_last := (bne_iff_ne.mp hcatL'.2).symm
        have hcyc0 : cycRedC2C3 (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)) =
            cResidues (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)) := by
          apply cycRedC2C3_of_ends_ne
          have hhd0 : ((L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)).headD .a) = y₀ := by
            rw [List.append_assoc, headD_append_ne_nil_c _ _ hL₂k_ne, hL2kc]; rfl
          have hlt0 : ((L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)).getLastD .a) = m_last := by
            rw [hMid'_snoc, ← List.append_assoc, getLastD_concat_c]
          rw [hhd0, hlt0]; exact hml_ne_y0
        refine ⟨L₂_keep, [], cResidues (m₁' :: m₂ :: m_rest),
          ⟨DL_inv, by omega, hL₂_sp1⟩, ?_⟩
        rw [← hL2kc, hcyc0, cResidues_append, cResidues_append, List.nil_append]
    · have hxL_eq : XbL = m₁ :: m_init ∧ m_last = xL := by
        have h1 : XbL ++ [xL] = (m₁ :: m_init) ++ [m_last] := hXkL.symm.trans hMid_snoc
        have hinj := List.append_inj_right' h1 rfl
        have hx : m_last = xL := by simpa using hinj.symm
        subst hx
        exact ⟨List.append_inj_left' h1 rfl, rfl⟩
      rcases hxL_eq with ⟨_, hml_eq⟩
      subst m_last
      let ms := revInvSyl xL
      have hstep1 : cycStepC2C3 (L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest)) =
          some (ms :: (YbL ++ L₃_base ++ (m₁' :: m_init))) := by
        have hsh1 : L₂_keep ++ L₃_base ++ (m₁' :: m₂ :: m_rest) =
            xL :: ((YbL ++ L₃_base ++ (m₁' :: m_init)) ++ [xL]) := by
          rw [hYkL, hMid'_snoc]; simp only [List.cons_append, List.append_assoc]
        rw [hsh1, cycStepC2C3_snoc]
        cases xL
        · cases hxL_c
        · rfl
        · rfl
      have hprev_ne : isASyl ((m₁' :: m_init).getLastD .a) ≠ isASyl ms := by
        have hMid_r : isRedC2C3 ((m₁ :: m_init) ++ [xL]) = true := by
          rw [← hMid_snoc]; exact hMid₁_red
        rw [isRedC2C3_append_singleton] at hMid_r
        simp only [Bool.and_eq_true] at hMid_r
        rcases hm_init_c : m_init with _ | ⟨mi₀, mitl⟩
        · rw [hm_init_c] at hMid_r
          simp only [List.getLast?_singleton, List.getLastD_cons,
            List.getLastD_nil] at hMid_r ⊢
          dsimp [ms]; rw [isASyl_revInvSyl, hm₁'_b]
          exact bne_iff_ne.mp hMid_r.2
        · obtain ⟨mii, mil, _, hmi_sp⟩ := splitSnoc_spec (mi₀ :: mitl) (by simp)
          have hgl1 : (m₁ :: mi₀ :: mitl).getLast? = some mil := by
            have hc1 : m₁ :: mi₀ :: mitl = (m₁ :: mii) ++ [mil] := by rw [hmi_sp]; rfl
            rw [hc1, List.getLast?_concat]
          have hgd2 : (m₁' :: mi₀ :: mitl).getLastD .a = mil := by
            have hc2 : m₁' :: mi₀ :: mitl = (m₁' :: mii) ++ [mil] := by rw [hmi_sp]; rfl
            rw [hc2, getLastD_concat_c]
          rw [hm_init_c, hgl1] at hMid_r
          rw [hgd2]
          dsimp [ms]; rw [isASyl_revInvSyl]
          exact bne_iff_ne.mp hMid_r.2
      have hcyc_stop : cycRedC2C3 (ms :: (YbL ++ L₃_base ++ (m₁' :: m_init))) =
          cResidues (ms :: (YbL ++ L₃_base ++ (m₁' :: m_init))) := by
        apply cycRedC2C3_of_ends_ne
        have hlt_s : ((ms :: (YbL ++ L₃_base ++ (m₁' :: m_init))).getLastD .a) =
            (m₁' :: m_init).getLastD .a := by
          have hc : ms :: (YbL ++ L₃_base ++ (m₁' :: m_init)) =
              (ms :: (YbL ++ L₃_base)) ++ (m₁' :: m_init) := by
            simp only [List.cons_append, List.append_assoc]
          rw [hc, getLastD_append_ne_nil_c _ _ _ (List.cons_ne_nil _ _)]
        simp only [List.headD_cons, hlt_s]
        exact hprev_ne.symm
      rw [cycRedC2C3_step_some hstep1, hcyc_stop]
      refine ⟨YbL, cResidues [ms], cResidues (m₁' :: m_init),
        ⟨DL_inv ++ [xL], by simp [hDL_len],
          by rw [hL₂_sp1, hYkL]; simp only [List.cons_append, List.nil_append, List.append_assoc]⟩,
        ?_⟩
      have hcs : ms :: (YbL ++ L₃_base ++ (m₁' :: m_init)) =
          [ms] ++ YbL ++ L₃_base ++ (m₁' :: m_init) := by
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      rw [hcs, cResidues_append, cResidues_append, cResidues_append]
  obtain ⟨L₂_base, pre_c, suf_c, ⟨dropL, hdropL_len, hL₂_sp_b⟩, hcyc_val⟩ := h_cyc_final
  rw [hcyc_val]
  by_cases hR_le : DR.length ≤ C₃.length + 4 * n - 8
  · have heq3 : (P_L₃ ++ W_L₃) ++ S_L₃ = L₃_base ++ dropR :=
      hL₃_coreL.symm.trans hL₃_sp_b
    have hlen_le3 : (P_L₃ ++ W_L₃).length ≤ L₃_base.length := by
      have hl := congrArg List.length heq3
      simp only [List.length_append, hPL₃_len, hWL₃_len, hSL₃_len] at hl ⊢
      omega
    obtain ⟨R_rem, hL₃b_sp, _⟩ := append_prefix_le_c heq3 hlen_le3
    rw [hL₃b_sp, cResidues_append, cResidues_append]
    have hcat_w : pre_c ++ cResidues L₂_base ++
        (cResidues P_L₃ ++ cResidues W_L₃ ++ cResidues R_rem) ++ suf_c =
        (pre_c ++ cResidues L₂_base ++ cResidues P_L₃) ++ cResidues W_L₃ ++
          (cResidues R_rem ++ suf_c) := by
      simp only [List.append_assoc]
    rw [hcat_w]
    refine ⟨?_, hWL₃_bad.infix_obstruction _ _⟩
    simp only [List.length_append, hWL₃_clen]; omega
  · have hL_le : DL.length ≤ C₂.length + 4 * n - 8 := by omega
    have heq2 : dropL ++ L₂_base = P_R₂ ++ (W_R₂ ++ S_R₂) := by
      have h1 : evalWord F₂ = P_R₂ ++ (W_R₂ ++ S_R₂) := by
        rw [hL₂_coreR, List.append_assoc]
      exact hL₂_sp_b.symm.trans h1
    have hdrop_le2 : dropL.length ≤ P_R₂.length := by rw [hPR₂_len]; omega
    obtain ⟨L_pre, _, hL₂b_sp⟩ := append_prefix_le_c heq2 hdrop_le2
    rw [← hL₂b_sp, ← List.append_assoc, cResidues_append, cResidues_append]
    have hcat_w : pre_c ++ (cResidues L_pre ++ cResidues W_R₂ ++ cResidues S_R₂) ++
        cResidues L₃_base ++ suf_c =
        (pre_c ++ cResidues L_pre) ++ cResidues W_R₂ ++
          (cResidues S_R₂ ++ cResidues L₃_base ++ suf_c) := by
      simp only [List.append_assoc]
    rw [hcat_w]
    refine ⟨?_, hWR₂_bad.infix_obstruction _ _⟩
    simp only [List.length_append, hWR₂_clen]; omega

private theorem c2c3_zero_coat_bridge {n : ℕ} (hn : 3 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    {C₂ C₃ : List C2C3Syl} {p₁ p₂ p₃ bs₁ bs₂ bs₃ : Bool} {E₁ E₂ E₃ : List Bool}
    (hr₁ : IsRot1 E₁ (baseNeck n bs₁))
    (hF₁ : F₁ = evalSyl [] * evalAlt p₁ E₁ * (evalSyl [])⁻¹)
    (hC₂ : isRedC2C3 C₂ = true) (hm₂ : InnerMinC2C3 C₂ p₂ E₂)
    (hr₂ : IsRot1 E₂ (baseNeck n bs₂)) (hne₂ : C₂ ≠ [])
    (hF₂ : F₂ = evalSyl C₂ * evalAlt p₂ E₂ * (evalSyl C₂)⁻¹)
    (hC₃ : isRedC2C3 C₃ = true) (hm₃ : InnerMinC2C3 C₃ p₃ E₃)
    (hr₃ : IsRot1 E₃ (baseNeck n bs₃)) (hne₃ : C₃ ≠ [])
    (hF₃ : F₃ = evalSyl C₃ * evalAlt p₃ E₃ * (evalSyl C₃)⁻¹)
    (hsum_ge3 : 3 ≤ C₂.length + C₃.length)
    (h23 : isASyl (C₂.headD .a) ≠ isASyl (C₃.headD .a))
    (ih : ∀ G₁ G₂ G₃, IsTConjC2C3 n G₁ → IsTConjC2C3 n G₂ → IsTConjC2C3 n G₃ →
      c2c3Measure G₁ G₂ G₃ < c2c3Measure F₁ F₂ F₃ → C2C3ObstructionOrCore n (G₁ * G₂ * G₃)) :
    C2C3ObstructionOrCore n (F₁ * F₂ * F₃) := by
  have htc₁ : IsTConjC2C3 n F₁ := ⟨[], p₁, bs₁, E₁, rfl, hr₁, hF₁⟩
  have htc₂ : IsTConjC2C3 n F₂ := ⟨C₂, p₂, bs₂, E₂, hC₂, hr₂, hF₂⟩
  have htc₃ : IsTConjC2C3 n F₃ := ⟨C₃, p₃, bs₃, E₃, hC₃, hr₃, hF₃⟩
  let L₁ := evalWord F₁
  let L₂ := evalWord F₂
  let L₃ := evalWord F₃
  have hnf₁ := (innerMinC2C3_normal_form hn (C := []) (p := p₁) rfl (fun _ _ h => by simp at h) hr₁).1 rfl
  have hnf₂ := (innerMinC2C3_normal_form hn hC₂ hm₂ hr₂).2 hne₂
  have hnf₃ := (innerMinC2C3_normal_form hn hC₃ hm₃ hr₃).2 hne₃
  rw [← hF₁] at hnf₁; rw [← hF₂] at hnf₂; rw [← hF₃] at hnf₃
  have hL₁_len : L₁.length = 4 * n + 2 := hnf₁.1
  have hL₁_hd : isASyl (L₁.headD .a) = p₁ := hnf₁.2.1
  have hL₁_lt : isASyl (L₁.getLastD .a) = !p₁ := hnf₁.2.2.1
  have hp₁_ne : p₁ ≠ !p₁ := by cases p₁ <;> decide
  have hL₂_len : L₂.length = 2 * C₂.length + 4 * n + 1 := hnf₂.1
  have hL₃_len : L₃.length = 2 * C₃.length + 4 * n + 1 := hnf₃.1
  have hc₂_pos : 1 ≤ C₂.length := List.length_pos_iff.mpr hne₂
  have hc₃_pos : 1 ≤ C₃.length := List.length_pos_iff.mpr hne₃
  let b₂ := isASyl (C₂.headD .a)
  let b₃ := isASyl (C₃.headD .a)
  have hb₂₃ : b₂ ≠ b₃ := h23
  have hL₂_hd : isASyl (L₂.headD .a) = b₂ := hnf₂.2.1
  have hL₂_lt : isASyl (L₂.getLastD .a) = b₂ := hnf₂.2.2.1
  have hL₃_hd : isASyl (L₃.headD .a) = b₃ := hnf₃.2.1
  have hL₃_lt : isASyl (L₃.getLastD .a) = b₃ := hnf₃.2.2.1
  obtain ⟨_, _, _, P_R₂, W_R₂, S_R₂, _, _, _, _, _, _, hL₂_coreR, hPR₂_len, hWR₂_len, hSR₂_len, hWR₂_clen, hWR₂_bad, _⟩ :=
    hnf₂.2.2.2.2
  obtain ⟨P_L₃, W_L₃, S_L₃, _, _, _, hL₃_coreL, hPL₃_len, hWL₃_len, hSL₃_len, hWL₃_clen, hWL₃_bad, _, _, _, _, _, _, _⟩ :=
    hnf₃.2.2.2.2
  have hL₂₃_red : isRedC2C3 (L₂ ++ L₃) = true := by
    rw [isRedC2C3_append_iff]
    have hneL₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hneL₃ : L₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨L₂i, l₂_last, _, hL₂i_eq⟩ := splitSnoc_spec L₂ hneL₂
    rcases hL3c : L₃ with _ | ⟨l₃_hd, l₃_tl⟩
    · exact absurd hL3c hneL₃
    · have hl2b : isASyl l₂_last = b₂ := by rw [hL₂i_eq, getLastD_concat_c] at hL₂_lt; exact hL₂_lt
      have hl3b : isASyl l₃_hd = b₃ := by rw [hL3c] at hL₃_hd; exact hL₃_hd
      have hgl : L₂.getLast? = some l₂_last := by rw [hL₂i_eq, List.getLast?_concat]
      have h2r : isRedC2C3 L₂ = true := evalWord_isRedC2C3 F₂
      have h3r : isRedC2C3 (l₃_hd :: l₃_tl) = true := by rw [← hL3c]; exact evalWord_isRedC2C3 F₃
      rw [h2r, h3r, hgl]; simp [bne_iff_ne, hl2b, hl3b, hb₂₃]
  by_cases hp₁_b2 : p₁ = b₂
  · -- Subcase A: `p₁ = b₂` and `!p₁ = b₃` — ZERO cancellation at ALL three seams!
    have hnp₁_b3 : (!p₁) = b₃ := bool_ne_pair_c hp₁_ne hb₂₃ hp₁_b2
    have hneL₁ : L₁ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hneL₂ : L₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hneL₃ : L₃ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have h123_red : isRedC2C3 (L₁ ++ (L₂ ++ L₃)) = true := by
      rw [isRedC2C3_append_iff]
      obtain ⟨L₁i, l₁_last, _, hL₁i_eq⟩ := splitSnoc_spec L₁ hneL₁
      rcases hL2c : L₂ with _ | ⟨y₀, ytl⟩
      · exact absurd hL2c hneL₂
      · have hl1b : isASyl l₁_last = b₃ := by
          rw [hL₁i_eq, getLastD_concat_c] at hL₁_lt; exact hL₁_lt.trans hnp₁_b3
        have hy0 : isASyl y₀ = b₂ := by rw [hL2c] at hL₂_hd; exact hL₂_hd
        have hgl1 : L₁.getLast? = some l₁_last := by rw [hL₁i_eq, List.getLast?_concat]
        have h1r : isRedC2C3 L₁ = true := evalWord_isRedC2C3 F₁
        have h23r : isRedC2C3 (y₀ :: ytl ++ L₃) = true := by rwa [← hL2c]
        rw [h1r, h23r, hgl1]; simp [bne_iff_ne, hl1b, hy0, hb₂₃.symm]
    have hW_ev : evalWord (F₁ * F₂ * F₃) = L₁ ++ (L₂ ++ L₃) := by
      have hev : F₁ * F₂ * F₃ = evalSyl (L₁ ++ (L₂ ++ L₃)) := by
        rw [evalSyl_append, evalSyl_append, evalSyl_evalWord htc₁.mem_closure,
          evalSyl_evalWord htc₂.mem_closure, evalSyl_evalWord htc₃.mem_closure, mul_assoc]
      rw [hev, evalWord_evalSyl h123_red]
    have hcyc_eq : cycRedC2C3 (L₁ ++ (L₂ ++ L₃)) = cResidues (L₁ ++ (L₂ ++ L₃)) := by
      apply cycRedC2C3_of_ends_ne
      have hne23 : L₂ ++ L₃ ≠ [] := by simp [hneL₃]
      rw [headD_append_ne_nil_c _ _ hneL₁, getLastD_append_ne_nil_c _ L₁ _ hne23,
        getLastD_append_ne_nil_c _ L₂ L₃ hneL₃, hL₁_hd, hp₁_b2, hL₃_lt]
      exact hb₂₃
    left
    have hL₃_c : cResidues L₃ = cResidues P_L₃ ++ cResidues W_L₃ ++ cResidues S_L₃ := by
      dsimp [L₃]; rw [hL₃_coreL, cResidues_append, cResidues_append]
    have hcat_c : cResidues (L₁ ++ (L₂ ++ L₃)) =
        (cResidues L₁ ++ cResidues L₂ ++ cResidues P_L₃) ++ cResidues W_L₃ ++ cResidues S_L₃ := by
      rw [cResidues_append, cResidues_append, hL₃_c]; simp [List.append_assoc]
    rw [hW_ev, hcyc_eq, hcat_c]
    refine ⟨?_, hWL₃_bad.infix_obstruction _ _⟩
    simp only [List.length_append, hWL₃_clen]; omega
  · -- Subcase B: `p₁ = b₃` and `!p₁ = b₂`!
    have hp₁_b3 : p₁ = b₃ := (bool_three_pigeonhole_c hp₁_b2 hb₂₃).symm
    have hnp₁_b2 : (!p₁) = b₂ := bool_ne_pair_c hp₁_ne hb₂₃.symm hp₁_b3
    obtain ⟨L₃_keep, DR, L₁_tail, hDR_red, _, hL₁t_red, hL₁_sp1, hL₃_sp1, hseamR⟩ :=
      cancelSeamC2C3_spec (evalWord_isRedC2C3 F₃) (evalWord_isRedC2C3 F₁)
    change L₁ = DR ++ L₁_tail at hL₁_sp1
    change L₃ = L₃_keep ++ revInvList DR at hL₃_sp1
    obtain ⟨Mid₁, DL_inv, L₂_keep, hDLi_red, hMid₁_red, _, hL₂_sp1, hL₁t_sp, hseamL⟩ :=
      cancelSeamC2C3_spec hL₁t_red (evalWord_isRedC2C3 F₂)
    change L₂ = DL_inv ++ L₂_keep at hL₂_sp1
    let DL := revInvList DL_inv
    have hDL_len : DL.length = DL_inv.length := revInvList_length DL_inv
    have hL₁_sp_all : L₁ = DR ++ Mid₁ ++ DL := by
      rw [hL₁_sp1, hL₁t_sp, List.append_assoc]
    have hsum_len : DR.length + Mid₁.length + DL.length = 4 * n + 2 := by
      have hl := congrArg List.length hL₁_sp_all
      rw [hL₁_len, List.length_append, List.length_append] at hl; omega
    -- Slide helper for any split `L₁ = UL_w ++ UR_w`:
    have h_slide : ∀ (UL_w UR_w : List C2C3Syl),
        L₁ = UL_w ++ UR_w →
        let UL := evalSyl UL_w
        let UR := evalSyl UR_w
        let G₃ := UL⁻¹ * F₃ * UL
        let G₂ := UR * F₂ * UR⁻¹
        let G₁ := UR * UL
        IsTConjC2C3 n G₃ ∧ IsTConjC2C3 n G₂ ∧ IsTConjC2C3 n G₁ ∧
        (evalWord G₁).length = 4 * n + 2 ∧
        (C2C3ObstructionOrCore n (G₃ * G₂ * G₁) → C2C3ObstructionOrCore n (F₁ * F₂ * F₃)) := by
      intro UL_w UR_w hL1_uv UL UR G₃ G₂ G₁
      have hUL_mem : UL ∈ HC2C3 := evalSyl_mem_closure UL_w
      have hUR_mem : UR ∈ HC2C3 := evalSyl_mem_closure UR_w
      have hF₁_uv : F₁ = UL * UR := by
        rw [← evalSyl_evalWord htc₁.mem_closure, show evalWord F₁ = L₁ from rfl,
          hL1_uv, evalSyl_append]
      have hG₁_conj : G₁ = UL⁻¹ * F₁ * UL := by dsimp [G₁]; rw [hF₁_uv]; group
      have hG₁_tc : IsTConjC2C3 n G₁ := by rw [hG₁_conj]; exact htc₁.conj (HC2C3.inv_mem hUL_mem)
      have hG₃_tc : IsTConjC2C3 n G₃ := htc₃.conj (HC2C3.inv_mem hUL_mem)
      have hG₂_tc : IsTConjC2C3 n G₂ := htc₂.conj hUR_mem
      have hG₁_len : (evalWord G₁).length = 4 * n + 2 := by
        have hL₁_r : isRedC2C3 L₁ = true := evalWord_isRedC2C3 F₁
        have hUR_UL_red : isRedC2C3 (UR_w ++ UL_w) = true := by
          by_cases hUL0 : UL_w = []
          · subst hUL0; rw [List.append_nil]; rw [hL1_uv, List.nil_append] at hL₁_r; exact hL₁_r
          · by_cases hUR0 : UR_w = []
            · subst hUR0; rw [List.nil_append]; rw [hL1_uv, List.append_nil] at hL₁_r; exact hL₁_r
            · have hsp_r := hL₁_r; rw [hL1_uv, isRedC2C3_append_iff] at hsp_r
              simp only [Bool.and_eq_true] at hsp_r
              apply isRedC2C3_append_of_ends hsp_r.1.2 hsp_r.1.1
              intro x y hx hy
              obtain ⟨uri, url, _, hur_eq⟩ := splitSnoc_spec UR_w hUR0
              rcases hULc : UL_w with _ | ⟨ul₀, ultl⟩
              · exact absurd hULc hUL0
              · rw [hur_eq, List.getLast?_concat, Option.some.injEq] at hx; subst hx
                rw [hULc, List.head?_cons, Option.some.injEq] at hy; subst hy
                have hhd1 : isASyl ul₀ = p₁ := by
                  rw [hL1_uv, hULc] at hL₁_hd; exact hL₁_hd
                have hlt1 : isASyl url = !p₁ := by
                  rw [hL1_uv, hur_eq, ← List.append_assoc, getLastD_concat_c] at hL₁_lt
                  exact hL₁_lt
                rw [hhd1, hlt1]; exact hp₁_ne.symm
        have hG₁_ev : G₁ = evalSyl (UR_w ++ UL_w) := (evalSyl_append UR_w UL_w).symm
        rw [hG₁_ev, evalWord_evalSyl hUR_UL_red, List.length_append]
        have hl := congrArg List.length hL1_uv
        rw [hL₁_len, List.length_append] at hl; omega
      refine ⟨hG₃_tc, hG₂_tc, hG₁_tc, hG₁_len, ?_⟩
      intro hG_ok
      have hprod_id : G₃ * G₂ * G₁ = UL⁻¹ * (F₃ * F₁ * F₂) * (UL⁻¹)⁻¹ := by
        dsimp [G₃, G₂, G₁]; rw [hF₁_uv]; group
      rw [hprod_id] at hG_ok
      have h312 : C2C3ObstructionOrCore n (F₃ * F₁ * F₂) :=
        hG_ok.of_conj (HC2C3.inv_mem hUL_mem)
          (HC2C3.mul_mem (HC2C3.mul_mem htc₃.mem_closure htc₁.mem_closure) htc₂.mem_closure)
      exact C2C3ObstructionOrCore.of_rot htc₁.mem_closure htc₂.mem_closure htc₃.mem_closure
        (C2C3ObstructionOrCore.of_rot htc₂.mem_closure htc₃.mem_closure htc₁.mem_closure h312)
    have hDR_bound :
        let G₃ := (evalSyl DR)⁻¹ * F₃ * evalSyl DR
        (DR.length < C₃.length → (evalWord G₃).length = L₃.length - 2 * DR.length) ∧
        (C₃.length ≤ DR.length → (evalWord G₃).length ≤ 4 * n + 2) := by
      intro G₃
      rcases Nat.eq_zero_or_pos DR.length with hk0 | hk_pos
      · have hnil : DR = [] := List.eq_nil_of_length_eq_zero hk0
        subst hnil
        have hG₃_eq : G₃ = F₃ := by simp [G₃, evalSyl]
        rw [hG₃_eq]
        exact ⟨fun _ => rfl, fun hle => absurd (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hle)) hne₃⟩
      · have hF₃_sp : evalWord (evalSyl C₃ * evalAlt p₃ E₃ * (evalSyl C₃)⁻¹) =
            L₃_keep ++ revInvList DR := by
          rw [← hF₃]; exact hL₃_sp1
        have hsuf := strip_suffix_len_c2c3 hn hC₃ hm₃ hr₃ hne₃ hF₃_sp
          (by rw [revInvList_length]; exact hk_pos) (by rw [revInvList_length]; omega)
        dsimp only at hsuf
        rw [revInvList_length, evalSyl_revInvList, ← hF₃] at hsuf
        have hg3_rw : (evalSyl DR)⁻¹ * F₃ * ((evalSyl DR)⁻¹)⁻¹ = G₃ := by dsimp [G₃]; group
        rwa [hg3_rw] at hsuf
    have hDL_bound :
        let G₂ := evalSyl DL * F₂ * (evalSyl DL)⁻¹
        (DL.length < C₂.length → (evalWord G₂).length = L₂.length - 2 * DL.length) ∧
        (C₂.length ≤ DL.length → (evalWord G₂).length ≤ 4 * n + 2) := by
      intro G₂
      rcases Nat.eq_zero_or_pos DL.length with hk0 | hk_pos
      · have hnil_i : DL_inv = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil_i
        have hG₂_eq : G₂ = F₂ := by simp [G₂, DL, revInvList, evalSyl]
        rw [hG₂_eq]
        exact ⟨fun _ => rfl, fun hle => by omega⟩
      · have hF₂_sp : evalWord (evalSyl C₂ * evalAlt p₂ E₂ * (evalSyl C₂)⁻¹) =
            DL_inv ++ L₂_keep := by
          rw [← hF₂]; exact hL₂_sp1
        have hpre := strip_prefix_len_c2c3 hn hC₂ hm₂ hr₂ hne₂ hF₂_sp (by omega) (by omega)
        dsimp only at hpre
        have hg2_rw : (evalSyl DL_inv)⁻¹ * F₂ * evalSyl DL_inv = G₂ := by
          dsimp [G₂, DL]; rw [evalSyl_revInvList]; group
        rw [← hF₂, hg2_rw, ← hDL_len] at hpre
        exact hpre
    -- Split on `Mid₁`: `0`, `1`, or `≥ 2`!
    rcases hMid_cases : Mid₁ with _ | ⟨m₁, _ | ⟨m₂, m_rest⟩⟩
    · -- `Mid₁ = []` (`DR.length + DL.length = 4 * n + 2`)
      rw [hMid_cases] at hsum_len hL₁_sp_all
      have hk_full : DR.length + DL.length = 4 * n + 2 := by simp at hsum_len; omega
      have hL₁_uv : L₁ = DR ++ DL := by rw [hL₁_sp_all]; simp
      obtain ⟨hG₃_tc, hG₂_tc, hG₁_tc, hG₁_len, hback⟩ := h_slide DR DL hL₁_uv
      apply hback
      apply ih _ _ _ hG₃_tc hG₂_tc hG₁_tc
      apply c2c3Measure_lt_of_psi
      rw [hG₁_len]
      change (evalWord ((evalSyl DR)⁻¹ * F₃ * evalSyl DR)).length +
          (evalWord (evalSyl DL * F₂ * (evalSyl DL)⁻¹)).length + (4 * n + 2) <
          L₁.length + L₂.length + L₃.length
      by_cases h1 : DR.length < C₃.length <;> by_cases h2 : DL.length < C₂.length
      · rw [hDR_bound.1 h1, hDL_bound.1 h2, hL₁_len, hL₂_len, hL₃_len]; omega
      · have h2' := hDL_bound.2 (Nat.le_of_not_lt h2)
        rw [hDR_bound.1 h1, hL₁_len, hL₂_len, hL₃_len]; omega
      · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
        rw [hDL_bound.1 h2, hL₁_len, hL₂_len, hL₃_len]; omega
      · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
        have h2' := hDL_bound.2 (Nat.le_of_not_lt h2)
        rw [hL₁_len, hL₂_len, hL₃_len]; omega
    · -- `Mid₁ = [m₁]` (`DR.length + DL.length = 4 * n + 1`)
      rw [hMid_cases] at hsum_len hL₁_sp_all
      have hk_m1 : DR.length + DL.length = 4 * n + 1 := by simp at hsum_len; omega
      by_cases h2_lt : DL.length < C₂.length
      · have hL₁_uv : L₁ = DR ++ ([m₁] ++ DL) := by rw [hL₁_sp_all]; simp [List.append_assoc]
        obtain ⟨hG₃_tc, hG₂_tc, hG₁_tc, hG₁_len, hback⟩ := h_slide DR ([m₁] ++ DL) hL₁_uv
        have hG₂_step :
            (evalWord (evalSyl ([m₁] ++ DL) * F₂ * (evalSyl ([m₁] ++ DL))⁻¹)).length ≤
              (evalWord (evalSyl DL * F₂ * (evalSyl DL)⁻¹)).length + 2 := by
          have heq : evalSyl ([m₁] ++ DL) * F₂ * (evalSyl ([m₁] ++ DL))⁻¹ =
              sylPerm m₁ * (evalSyl DL * F₂ * (evalSyl DL)⁻¹) * (sylPerm m₁)⁻¹ := by
            simp only [List.singleton_append, evalSyl]; group
          rw [heq]
          exact evalWord_conj_syl_len_le (htc₂.conj (evalSyl_mem_closure DL)).mem_closure m₁
        by_cases hDR_bd : DR.length = 4 * n + 1 ∧ C₃.length = 1
        · have hDL0 : DL = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hm1_b2 : isASyl m₁ = b₂ := by
            have hcat : L₁ = DR ++ [m₁] := by rw [hL₁_uv, hDL0]; simp
            have h1 : isASyl (L₁.getLastD .a) = isASyl ((DR ++ [m₁]).getLastD .a) :=
              congrArg (fun X => isASyl (X.getLastD .a)) hcat
            rw [getLastD_concat_c, hL₁_lt, hnp₁_b2] at h1
            exact h1.symm
          have hG₂_le0 :
              (evalWord (evalSyl ([m₁] ++ DL) * F₂ * (evalSyl ([m₁] ++ DL))⁻¹)).length ≤ L₂.length := by
            rw [hDL0]
            have hrew : evalSyl ([m₁] ++ []) * F₂ * (evalSyl ([m₁] ++ []))⁻¹ =
                (sylPerm (revInvSyl m₁))⁻¹ * F₂ * sylPerm (revInvSyl m₁) := by
              rw [sylPerm_revInvSyl, inv_inv]; simp [evalSyl]
            dsimp only [L₂]; rw [hrew, hF₂]
            obtain ⟨p₂_0, t₂, hC2c⟩ := List.exists_cons_of_ne_nil hne₂
            have hp2_b : isASyl p₂_0 = isASyl (revInvSyl m₁) := by
              have hb2_eq : isASyl p₂_0 = b₂ := by dsimp [b₂]; rw [hC2c]; rfl
              rw [isASyl_revInvSyl, hm1_b2, hb2_eq]
            exact (conj_inv_syl_len_c2c3 hn hC₂ hm₂ hr₂ (revInvSyl m₁)).2.2.2.1 p₂_0 t₂ hC2c hp2_b
          have hG₃_le : (evalWord ((evalSyl DR)⁻¹ * F₃ * evalSyl DR)).length ≤ 4 * n + 2 :=
            hDR_bound.2 (by omega)
          apply hback
          apply ih _ _ _ hG₃_tc hG₂_tc hG₁_tc
          apply c2c3Measure_lt_of_psi
          rw [hG₁_len]
          change (evalWord ((evalSyl DR)⁻¹ * F₃ * evalSyl DR)).length +
              (evalWord (evalSyl ([m₁] ++ DL) * F₂ * (evalSyl ([m₁] ++ DL))⁻¹)).length +
              (4 * n + 2) < L₁.length + L₂.length + L₃.length
          rw [hL₁_len, hL₃_len]; omega
        · apply hback
          apply ih _ _ _ hG₃_tc hG₂_tc hG₁_tc
          apply c2c3Measure_lt_of_psi
          rw [hG₁_len]
          change (evalWord ((evalSyl DR)⁻¹ * F₃ * evalSyl DR)).length +
              (evalWord (evalSyl ([m₁] ++ DL) * F₂ * (evalSyl ([m₁] ++ DL))⁻¹)).length +
              (4 * n + 2) < L₁.length + L₂.length + L₃.length
          rw [hDL_bound.1 h2_lt, hL₂_len] at hG₂_step
          by_cases h1 : DR.length < C₃.length
          · rw [hDR_bound.1 h1, hL₁_len, hL₂_len, hL₃_len]; omega
          · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
            have hnot : ¬ (DR.length = 4 * n + 1 ∧ C₃.length = 1) := hDR_bd
            rw [hL₁_len, hL₂_len, hL₃_len]; omega
      · have h2_ge : C₂.length ≤ DL.length := Nat.le_of_not_lt h2_lt
        have hL₁_uv : L₁ = (DR ++ [m₁]) ++ DL := by rw [hL₁_sp_all]
        obtain ⟨hG₃_tc, hG₂_tc, hG₁_tc, hG₁_len, hback⟩ := h_slide (DR ++ [m₁]) DL hL₁_uv
        have hG₂_le : (evalWord (evalSyl DL * F₂ * (evalSyl DL)⁻¹)).length ≤ 4 * n + 2 :=
          hDL_bound.2 h2_ge
        have hG₃_step :
            (evalWord ((evalSyl (DR ++ [m₁]))⁻¹ * F₃ * evalSyl (DR ++ [m₁]))).length ≤
              (evalWord ((evalSyl DR)⁻¹ * F₃ * evalSyl DR)).length + 2 := by
          have heq : (evalSyl (DR ++ [m₁]))⁻¹ * F₃ * evalSyl (DR ++ [m₁]) =
              sylPerm (revInvSyl m₁) * ((evalSyl DR)⁻¹ * F₃ * evalSyl DR) *
                (sylPerm (revInvSyl m₁))⁻¹ := by
            rw [evalSyl_append, sylPerm_revInvSyl]; simp only [evalSyl, mul_one]; group
          rw [heq]
          exact evalWord_conj_syl_len_le
            (htc₃.conj (HC2C3.inv_mem (evalSyl_mem_closure DR))).mem_closure (revInvSyl m₁)
        by_cases hDL_bd : DL.length = 4 * n + 1 ∧ C₂.length = 1
        · have hDR0 : DR = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hm1_b3 : isASyl m₁ = b₃ := by
            have hcat : L₁ = m₁ :: DL := by rw [hL₁_uv, hDR0]; rfl
            have h1 : isASyl (L₁.headD .a) = isASyl m₁ := by rw [hcat]; rfl
            rw [hL₁_hd, hp₁_b3] at h1; exact h1.symm
          have hG₃_le0 :
              (evalWord ((evalSyl (DR ++ [m₁]))⁻¹ * F₃ * evalSyl (DR ++ [m₁]))).length ≤ L₃.length := by
            rw [hDR0]
            have hrew : (evalSyl ([] ++ [m₁]))⁻¹ * F₃ * evalSyl ([] ++ [m₁]) =
                (sylPerm m₁)⁻¹ * F₃ * sylPerm m₁ := by simp [evalSyl]
            dsimp only [L₃]; rw [hrew, hF₃]
            obtain ⟨p₃_0, t₃, hC3c⟩ := List.exists_cons_of_ne_nil hne₃
            have hp3_b : isASyl p₃_0 = isASyl m₁ := by
              have hb3_eq : isASyl p₃_0 = b₃ := by dsimp [b₃]; rw [hC3c]; rfl
              rw [hm1_b3, hb3_eq]
            exact (conj_inv_syl_len_c2c3 hn hC₃ hm₃ hr₃ m₁).2.2.2.1 p₃_0 t₃ hC3c hp3_b
          apply hback
          apply ih _ _ _ hG₃_tc hG₂_tc hG₁_tc
          apply c2c3Measure_lt_of_psi
          rw [hG₁_len]
          change (evalWord ((evalSyl (DR ++ [m₁]))⁻¹ * F₃ * evalSyl (DR ++ [m₁]))).length +
              (evalWord (evalSyl DL * F₂ * (evalSyl DL)⁻¹)).length +
              (4 * n + 2) < L₁.length + L₂.length + L₃.length
          rw [hL₁_len, hL₂_len]; omega
        · apply hback
          apply ih _ _ _ hG₃_tc hG₂_tc hG₁_tc
          apply c2c3Measure_lt_of_psi
          rw [hG₁_len]
          change (evalWord ((evalSyl (DR ++ [m₁]))⁻¹ * F₃ * evalSyl (DR ++ [m₁]))).length +
              (evalWord (evalSyl DL * F₂ * (evalSyl DL)⁻¹)).length +
              (4 * n + 2) < L₁.length + L₂.length + L₃.length
          by_cases h1 : DR.length < C₃.length
          · rw [hDR_bound.1 h1, hL₃_len] at hG₃_step
            have hnot : ¬ (DL.length = 4 * n + 1 ∧ C₂.length = 1) := hDL_bd
            rw [hL₁_len, hL₂_len, hL₃_len]; omega
          · have h1' := hDR_bound.2 (Nat.le_of_not_lt h1)
            rw [hL₁_len, hL₂_len, hL₃_len]; omega
    · -- `|Mid₁| ≥ 2` (`Mid₁ = m₁ :: m₂ :: m_rest`, so `DR.length + DL.length ≤ 4 * n`):
      have hk_4n : DR.length + (revInvList DL_inv).length ≤ 4 * n := by
        rw [hMid_cases] at hsum_len; simp at hsum_len; dsimp [DL] at hsum_len; omega
      apply C2C3ObstructionOrCore.of_rot htc₁.mem_closure htc₂.mem_closure htc₃.mem_closure
      left
      exact c2c3_zero_coat_mid_ge2 hn htc₁ htc₂ htc₃ hc₂_pos hc₃_pos hsum_ge3 hb₂₃
        hL₂_len hL₃_len hL₂_lt hL₃_hd
        hL₂_coreR hPR₂_len hWR₂_clen hWR₂_bad
        hL₃_coreL hPL₃_len hWL₃_len hSL₃_len hWL₃_clen hWL₃_bad
        hL₃_sp1 hseamR hMid₁_red hL₂_sp1 hL₁t_sp hseamL hMid_cases hk_4n

/-- **Unconditional All-`n` Three-`T_n` `(Ψ, Φ₂)`-Minimal Split-Slide Coat-Reduction Theorem (`∀ n ≥ 3`):**
Every product `F₁ * F₂ * F₃` of three `(TnWord n)^±1` conjugates in `C₂ * C₃` either satisfies
`2 ≤ N.length ∧ (1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N)` symbolically (`N := cycRedC2C3 (evalWord W)`),
or has `N` cyclically equivalent (`IsRotEqv`) to a normalized `(G₁, G₂, [])` core with
`(G₁, G₂) ∈ {([], []), ([.c1], []), ([.c2], []), ([.c1], [.c2]), ([.c2], [.c1])}`. -/
theorem three_T_c2c3_coat_reduction {n : ℕ} (hn : 3 ≤ n)
    {F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    (h1 : IsTConjC2C3 n F₁) (h2 : IsTConjC2C3 n F₂) (h3 : IsTConjC2C3 n F₃) :
    C2C3ObstructionOrCore n (F₁ * F₂ * F₃) := by
  suffices hrec : ∀ (m : ℕ) (A B C : Equiv.Perm RedC2C3),
      c2c3Measure A B C = m →
      IsTConjC2C3 n A → IsTConjC2C3 n B → IsTConjC2C3 n C →
      C2C3ObstructionOrCore n (A * B * C) from
    hrec (c2c3Measure F₁ F₂ F₃) F₁ F₂ F₃ rfl h1 h2 h3
  intro m
  refine Nat.strongRecOn m (fun m ih_m A B C hm hA hB hC => ?_)
  subst hm
  have ih : ∀ G₁ G₂ G₃, IsTConjC2C3 n G₁ → IsTConjC2C3 n G₂ → IsTConjC2C3 n G₃ →
      c2c3Measure G₁ G₂ G₃ < c2c3Measure A B C → C2C3ObstructionOrCore n (G₁ * G₂ * G₃) :=
    fun G₁ G₂ G₃ hG₁ hG₂ hG₃ hlt => ih_m _ hlt G₁ G₂ G₃ rfl hG₁ hG₂ hG₃
  obtain ⟨CA, pA, bsA, EA, hCA, hmA, hrA, hA_eq⟩ := exists_innerMinC2C3 hA
  obtain ⟨CB, pB, bsB, EB, hCB, hmB, hrB, hB_eq⟩ := exists_innerMinC2C3 hB
  obtain ⟨CC, pC, bsC, EC, hCC, hmC, hrC, hC_eq⟩ := exists_innerMinC2C3 hC
  by_cases hall_le1 : CA.length ≤ 1 ∧ CB.length ≤ 1 ∧ CC.length ≤ 1
  · rw [hA_eq, hB_eq, hC_eq]
    exact c2c3_core_normalize_le1
      (innerMinC2C3_le1_mem_c hmA hall_le1.1)
      (innerMinC2C3_le1_mem_c hmB hall_le1.2.1)
      (innerMinC2C3_le1_mem_c hmC hall_le1.2.2)
      hrA hrB hrC
  · have h_step : ∀ (X Y Z : Equiv.Perm RedC2C3)
        (CX CY CZ : List C2C3Syl) (pX pY pZ bsX bsY bsZ : Bool) (EX EY EZ : List Bool),
        c2c3Measure X Y Z = c2c3Measure A B C →
        isRedC2C3 CX = true → InnerMinC2C3 CX pX EX → IsRot1 EX (baseNeck n bsX) →
        X = evalSyl CX * evalAlt pX EX * (evalSyl CX)⁻¹ →
        isRedC2C3 CY = true → InnerMinC2C3 CY pY EY → IsRot1 EY (baseNeck n bsY) →
        Y = evalSyl CY * evalAlt pY EY * (evalSyl CY)⁻¹ →
        isRedC2C3 CZ = true → InnerMinC2C3 CZ pZ EZ → IsRot1 EZ (baseNeck n bsZ) →
        Z = evalSyl CZ * evalAlt pZ EZ * (evalSyl CZ)⁻¹ →
        ((CX = [] ∧ (2 ≤ CY.length ∨ 2 ≤ CZ.length)) ∨
         (CX ≠ [] ∧ CY ≠ [] ∧ CZ ≠ [] ∧ 2 ≤ CZ.length)) →
        C2C3ObstructionOrCore n (X * Y * Z) := by
      intro X Y Z CX CY CZ pX pY pZ bsX bsY bsZ EX EY EZ hmeas
        hCX hmX hrX hX_eq hCY hmY hrY hY_eq hCZ hmZ hrZ hZ_eq hnorm
      have ih_xyz : ∀ G₁ G₂ G₃, IsTConjC2C3 n G₁ → IsTConjC2C3 n G₂ → IsTConjC2C3 n G₃ →
          c2c3Measure G₁ G₂ G₃ < c2c3Measure X Y Z → C2C3ObstructionOrCore n (G₁ * G₂ * G₃) := by
        rw [hmeas]; exact ih
      have htcX : IsTConjC2C3 n X := ⟨CX, pX, bsX, EX, hCX, hrX, hX_eq⟩
      have htcY : IsTConjC2C3 n Y := ⟨CY, pY, bsY, EY, hCY, hrY, hY_eq⟩
      have htcZ : IsTConjC2C3 n Z := ⟨CZ, pZ, bsZ, EZ, hCZ, hrZ, hZ_eq⟩
      rcases hnorm with ⟨hCX0, hYZ_ge2⟩ | ⟨hneX, hneY, hneZ, hCZ_ge2⟩
      · subst hCX0
        have hLX_len : (evalWord X).length = 4 * n + 2 := by
          rw [hX_eq]
          exact ((innerMinC2C3_normal_form hn (C := []) (p := pX) rfl (fun _ _ h => by simp at h) hrX).1 rfl).1
        by_cases hCY0 : CY = []
        · subst hCY0
          have hCZ_ge2 : 2 ≤ CZ.length := hYZ_ge2.resolve_left (by simp)
          rcases hCZ_c : CZ with _ | ⟨pZ_0, tZ⟩
          · simp [hCZ_c] at hCZ_ge2
          · have htZ_ne : tZ ≠ [] := by
              intro h0; rw [hCZ_c, h0] at hCZ_ge2; simp at hCZ_ge2
            have hLY_len : (evalWord Y).length = 4 * n + 2 := by
              rw [hY_eq]
              exact ((innerMinC2C3_normal_form hn (C := []) (p := pY) rfl (fun _ _ h => by simp at h) hrY).1 rfl).1
            have hLZ_len : (evalWord Z).length = 2 * CZ.length + 4 * n + 1 := by
              rw [hZ_eq]
              exact ((innerMinC2C3_normal_form hn hCZ hmZ hrZ).2 (by rw [hCZ_c]; simp)).1
            let g := (sylPerm pZ_0)⁻¹
            have hg_mem : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure pZ_0)
            have hcX_le : (evalWord (g * X * g⁻¹)).length ≤ 4 * n + 3 := by
              dsimp [g]; rw [hX_eq]
              exact (conj_inv_syl_len_c2c3 hn (C := []) (p := pX) rfl (fun _ _ h => by simp at h) hrX pZ_0).1 rfl
            have hcY_le : (evalWord (g * Y * g⁻¹)).length ≤ 4 * n + 3 := by
              dsimp [g]; rw [hY_eq]
              exact (conj_inv_syl_len_c2c3 hn (C := []) (p := pY) rfl (fun _ _ h => by simp at h) hrY pZ_0).1 rfl
            have hcZ_eq : (evalWord (g * Z * g⁻¹)).length = (evalWord Z).length - 2 := by
              dsimp [g]; rw [hZ_eq]
              exact (conj_inv_syl_len_c2c3 hn hCZ hmZ hrZ pZ_0).2.2.1 tZ hCZ_c htZ_ne
            apply C2C3ObstructionOrCore.of_conj hg_mem
              (HC2C3.mul_mem (HC2C3.mul_mem htcX.mem_closure htcY.mem_closure) htcZ.mem_closure)
            have hconj_prod : g * (X * Y * Z) * g⁻¹ = (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by
              group
            rw [hconj_prod]
            apply ih_xyz _ _ _ (htcX.conj hg_mem) (htcY.conj hg_mem) (htcZ.conj hg_mem)
            have hLZ_ge : 4 * n + 5 ≤ (evalWord Z).length := by omega
            by_cases hpsi_lt :
                (evalWord (g * X * g⁻¹)).length + (evalWord (g * Y * g⁻¹)).length +
                  (evalWord (g * Z * g⁻¹)).length <
                (evalWord X).length + (evalWord Y).length + (evalWord Z).length
            · exact c2c3Measure_lt_of_psi hpsi_lt
            · have hx_eq : (evalWord (g * X * g⁻¹)).length = 4 * n + 3 := by omega
              have hy_eq : (evalWord (g * Y * g⁻¹)).length = 4 * n + 3 := by omega
              obtain ⟨zd, hzd_eq⟩ : ∃ zd : ℕ, (evalWord Z).length = zd + 2 :=
                ⟨(evalWord Z).length - 2, (Nat.sub_add_cancel (by omega)).symm⟩
              have hzd_ge : 4 * n + 3 ≤ zd := by omega
              apply c2c3Measure_lt_of_phi
              · omega
              · rw [hx_eq, hy_eq, hcZ_eq, hLX_len, hLY_len, hzd_eq]
                simp only [Nat.add_sub_cancel]
                exact phi_drop_two_zeros hzd_ge
        · by_cases hCZ0 : CZ = []
          · subst hCZ0
            have hCY_ge2 : 2 ≤ CY.length := hYZ_ge2.resolve_right (by simp)
            rcases hCY_c : CY with _ | ⟨pY_0, tY⟩
            · simp [hCY_c] at hCY_ge2
            · have htY_ne : tY ≠ [] := by
                intro h0; rw [hCY_c, h0] at hCY_ge2; simp at hCY_ge2
              have hLZ_len : (evalWord Z).length = 4 * n + 2 := by
                rw [hZ_eq]
                exact ((innerMinC2C3_normal_form hn (C := []) (p := pZ) rfl (fun _ _ h => by simp at h) hrZ).1 rfl).1
              have hLY_len : (evalWord Y).length = 2 * CY.length + 4 * n + 1 := by
                rw [hY_eq]
                exact ((innerMinC2C3_normal_form hn hCY hmY hrY).2 (by rw [hCY_c]; simp)).1
              let g := (sylPerm pY_0)⁻¹
              have hg_mem : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure pY_0)
              have hcX_le : (evalWord (g * X * g⁻¹)).length ≤ 4 * n + 3 := by
                dsimp [g]; rw [hX_eq]
                exact (conj_inv_syl_len_c2c3 hn (C := []) (p := pX) rfl (fun _ _ h => by simp at h) hrX pY_0).1 rfl
              have hcZ_le : (evalWord (g * Z * g⁻¹)).length ≤ 4 * n + 3 := by
                dsimp [g]; rw [hZ_eq]
                exact (conj_inv_syl_len_c2c3 hn (C := []) (p := pZ) rfl (fun _ _ h => by simp at h) hrZ pY_0).1 rfl
              have hcY_eq : (evalWord (g * Y * g⁻¹)).length = (evalWord Y).length - 2 := by
                dsimp [g]; rw [hY_eq]
                exact (conj_inv_syl_len_c2c3 hn hCY hmY hrY pY_0).2.2.1 tY hCY_c htY_ne
              apply C2C3ObstructionOrCore.of_conj hg_mem
                (HC2C3.mul_mem (HC2C3.mul_mem htcX.mem_closure htcY.mem_closure) htcZ.mem_closure)
              have hconj_prod : g * (X * Y * Z) * g⁻¹ = (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by
                group
              rw [hconj_prod]
              apply ih_xyz _ _ _ (htcX.conj hg_mem) (htcY.conj hg_mem) (htcZ.conj hg_mem)
              have hLY_ge : 4 * n + 5 ≤ (evalWord Y).length := by omega
              by_cases hpsi_lt :
                  (evalWord (g * X * g⁻¹)).length + (evalWord (g * Y * g⁻¹)).length +
                    (evalWord (g * Z * g⁻¹)).length <
                  (evalWord X).length + (evalWord Y).length + (evalWord Z).length
              · exact c2c3Measure_lt_of_psi hpsi_lt
              · have hx_eq : (evalWord (g * X * g⁻¹)).length = 4 * n + 3 := by omega
                have hz_eq : (evalWord (g * Z * g⁻¹)).length = 4 * n + 3 := by omega
                obtain ⟨yd, hyd_eq⟩ : ∃ yd : ℕ, (evalWord Y).length = yd + 2 :=
                  ⟨(evalWord Y).length - 2, (Nat.sub_add_cancel (by omega)).symm⟩
                have hyd_ge : 4 * n + 3 ≤ yd := by omega
                apply c2c3Measure_lt_of_phi
                · omega
                · rw [hx_eq, hz_eq, hcY_eq, hLX_len, hLZ_len, hyd_eq]
                  simp only [Nat.add_sub_cancel]
                  have hphi0 := phi_drop_two_zeros hyd_ge
                  omega
          · by_cases hYZ_same : isASyl (CY.headD .a) = isASyl (CZ.headD .a)
            · rcases hYZ_ge2 with hCY2 | hCZ2
              · rcases hCY_c : CY with _ | ⟨pY_0, tY⟩
                · simp [hCY_c] at hCY2
                · have htY_ne : tY ≠ [] := by
                    intro h0; rw [hCY_c, h0] at hCY2; simp at hCY2
                  rcases hCZ_c : CZ with _ | ⟨pZ_0, tZ⟩
                  · exact absurd hCZ_c hCZ0
                  · have hpZ_b : isASyl pZ_0 = isASyl pY_0 := by
                      rw [hCY_c, hCZ_c] at hYZ_same; exact hYZ_same.symm
                    let g := (sylPerm pY_0)⁻¹
                    have hg_mem : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure pY_0)
                    have hcX_le : (evalWord (g * X * g⁻¹)).length ≤ 4 * n + 3 := by
                      dsimp [g]; rw [hX_eq]
                      exact (conj_inv_syl_len_c2c3 hn (C := []) (p := pX) rfl (fun _ _ h => by simp at h) hrX pY_0).1 rfl
                    have hcY_eq : (evalWord (g * Y * g⁻¹)).length = (evalWord Y).length - 2 := by
                      dsimp [g]; rw [hY_eq]
                      exact (conj_inv_syl_len_c2c3 hn hCY hmY hrY pY_0).2.2.1 tY hCY_c htY_ne
                    have hcZ_le : (evalWord (g * Z * g⁻¹)).length ≤ (evalWord Z).length := by
                      dsimp [g]; rw [hZ_eq]
                      exact (conj_inv_syl_len_c2c3 hn hCZ hmZ hrZ pY_0).2.2.2.1 pZ_0 tZ hCZ_c hpZ_b
                    have hLY_ge : 4 * n + 5 ≤ (evalWord Y).length := by
                      rw [hY_eq, ((innerMinC2C3_normal_form hn hCY hmY hrY).2 hCY0).1]; omega
                    apply C2C3ObstructionOrCore.of_conj hg_mem
                      (HC2C3.mul_mem (HC2C3.mul_mem htcX.mem_closure htcY.mem_closure) htcZ.mem_closure)
                    have hconj_prod : g * (X * Y * Z) * g⁻¹ =
                        (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by group
                    rw [hconj_prod]
                    exact ih_xyz _ _ _ (htcX.conj hg_mem) (htcY.conj hg_mem) (htcZ.conj hg_mem)
                      (c2c3Measure_lt_of_psi (by omega))
              · rcases hCZ_c : CZ with _ | ⟨pZ_0, tZ⟩
                · simp [hCZ_c] at hCZ2
                · have htZ_ne : tZ ≠ [] := by
                    intro h0; rw [hCZ_c, h0] at hCZ2; simp at hCZ2
                  rcases hCY_c : CY with _ | ⟨pY_0, tY⟩
                  · exact absurd hCY_c hCY0
                  · have hpY_b : isASyl pY_0 = isASyl pZ_0 := by
                      rw [hCY_c, hCZ_c] at hYZ_same; exact hYZ_same
                    let g := (sylPerm pZ_0)⁻¹
                    have hg_mem : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure pZ_0)
                    have hcX_le : (evalWord (g * X * g⁻¹)).length ≤ 4 * n + 3 := by
                      dsimp [g]; rw [hX_eq]
                      exact (conj_inv_syl_len_c2c3 hn (C := []) (p := pX) rfl (fun _ _ h => by simp at h) hrX pZ_0).1 rfl
                    have hcZ_eq : (evalWord (g * Z * g⁻¹)).length = (evalWord Z).length - 2 := by
                      dsimp [g]; rw [hZ_eq]
                      exact (conj_inv_syl_len_c2c3 hn hCZ hmZ hrZ pZ_0).2.2.1 tZ hCZ_c htZ_ne
                    have hcY_le : (evalWord (g * Y * g⁻¹)).length ≤ (evalWord Y).length := by
                      dsimp [g]; rw [hY_eq]
                      exact (conj_inv_syl_len_c2c3 hn hCY hmY hrY pZ_0).2.2.2.1 pY_0 tY hCY_c hpY_b
                    have hLZ_ge : 4 * n + 5 ≤ (evalWord Z).length := by
                      rw [hZ_eq, ((innerMinC2C3_normal_form hn hCZ hmZ hrZ).2 hCZ0).1]; omega
                    apply C2C3ObstructionOrCore.of_conj hg_mem
                      (HC2C3.mul_mem (HC2C3.mul_mem htcX.mem_closure htcY.mem_closure) htcZ.mem_closure)
                    have hconj_prod : g * (X * Y * Z) * g⁻¹ =
                        (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by group
                    rw [hconj_prod]
                    exact ih_xyz _ _ _ (htcX.conj hg_mem) (htcY.conj hg_mem) (htcZ.conj hg_mem)
                      (c2c3Measure_lt_of_psi (by omega))
            · have hsum3 : 3 ≤ CY.length + CZ.length := by
                have hy1 : 1 ≤ CY.length := List.length_pos_iff.mpr hCY0
                have hz1 : 1 ≤ CZ.length := List.length_pos_iff.mpr hCZ0
                rcases hYZ_ge2 with h2 | h2 <;> omega
              exact c2c3_zero_coat_bridge hn hrX hX_eq hCY hmY hrY hCY0 hY_eq hCZ hmZ hrZ hCZ0 hZ_eq
                hsum3 hYZ_same ih_xyz
      · let bX := isASyl (CX.headD .a)
        let bY := isASyl (CY.headD .a)
        let bZ := isASyl (CZ.headD .a)
        by_cases hall_eq : bX = bZ ∧ bY = bZ
        · rcases hCZ_c : CZ with _ | ⟨pZ_0, tZ⟩
          · simp [hCZ_c] at hCZ_ge2
          · have htZ_ne : tZ ≠ [] := by
              intro h0; rw [hCZ_c, h0] at hCZ_ge2; simp at hCZ_ge2
            rcases hCX_c : CX with _ | ⟨pX_0, tX⟩
            · exact absurd hCX_c hneX
            · rcases hCY_c : CY with _ | ⟨pY_0, tY⟩
              · exact absurd hCY_c hneY
              · have hpX_b : isASyl pX_0 = isASyl pZ_0 := by
                  dsimp [bX, bZ] at hall_eq; rw [hCX_c, hCZ_c] at hall_eq; exact hall_eq.1
                have hpY_b : isASyl pY_0 = isASyl pZ_0 := by
                  dsimp [bY, bZ] at hall_eq; rw [hCY_c, hCZ_c] at hall_eq; exact hall_eq.2
                let g := (sylPerm pZ_0)⁻¹
                have hg_mem : g ∈ HC2C3 := HC2C3.inv_mem (sylPerm_mem_closure pZ_0)
                have hcX_le : (evalWord (g * X * g⁻¹)).length ≤ (evalWord X).length := by
                  dsimp [g]; rw [hX_eq]
                  exact (conj_inv_syl_len_c2c3 hn hCX hmX hrX pZ_0).2.2.2.1 pX_0 tX hCX_c hpX_b
                have hcY_le : (evalWord (g * Y * g⁻¹)).length ≤ (evalWord Y).length := by
                  dsimp [g]; rw [hY_eq]
                  exact (conj_inv_syl_len_c2c3 hn hCY hmY hrY pZ_0).2.2.2.1 pY_0 tY hCY_c hpY_b
                have hcZ_eq : (evalWord (g * Z * g⁻¹)).length = (evalWord Z).length - 2 := by
                  dsimp [g]; rw [hZ_eq]
                  exact (conj_inv_syl_len_c2c3 hn hCZ hmZ hrZ pZ_0).2.2.1 tZ hCZ_c htZ_ne
                have hLZ_ge : 4 * n + 5 ≤ (evalWord Z).length := by
                  rw [hZ_eq, ((innerMinC2C3_normal_form hn hCZ hmZ hrZ).2 hneZ).1]; omega
                apply C2C3ObstructionOrCore.of_conj hg_mem
                  (HC2C3.mul_mem (HC2C3.mul_mem htcX.mem_closure htcY.mem_closure) htcZ.mem_closure)
                have hconj_prod : g * (X * Y * Z) * g⁻¹ =
                    (g * X * g⁻¹) * (g * Y * g⁻¹) * (g * Z * g⁻¹) := by group
                rw [hconj_prod]
                exact ih_xyz _ _ _ (htcX.conj hg_mem) (htcY.conj hg_mem) (htcZ.conj hg_mem)
                  (c2c3Measure_lt_of_psi (by omega))
        · by_cases hXY : bX = bY
          · have hXZ : bX ≠ bZ := fun h => hall_eq ⟨h, hXY.symm.trans h⟩
            exact c2c3_two_same_one_diff hn hCX hmX hrX hneX hX_eq hCY hmY hrY hneY hY_eq
              hCZ hmZ hrZ hneZ hZ_eq hXY hXZ ih_xyz
          · by_cases hYZ : bY = bZ
            · apply C2C3ObstructionOrCore.of_rot htcX.mem_closure htcY.mem_closure htcZ.mem_closure
              exact c2c3_two_same_one_diff hn hCY hmY hrY hneY hY_eq hCZ hmZ hrZ hneZ hZ_eq
                hCX hmX hrX hneX hX_eq hYZ (Ne.symm hXY) (by rw [c2c3Measure_rot]; exact ih_xyz)
            · have hZX : bZ = bX := bool_three_pigeonhole_c hXY hYZ
              apply C2C3ObstructionOrCore.of_rot htcX.mem_closure htcY.mem_closure htcZ.mem_closure
              apply C2C3ObstructionOrCore.of_rot htcY.mem_closure htcZ.mem_closure htcX.mem_closure
              exact c2c3_two_same_one_diff hn hCZ hmZ hrZ hneZ hZ_eq hCX hmX hrX hneX hX_eq
                hCY hmY hrY hneY hY_eq hZX (fun h => hYZ h.symm)
                (by rw [c2c3Measure_rot, c2c3Measure_rot]; exact ih_xyz)
    by_cases hCA0 : CA = []
    · have hBC2 : 2 ≤ CB.length ∨ 2 ≤ CC.length := by simp [hCA0] at hall_le1; omega
      exact h_step A B C CA CB CC pA pB pC bsA bsB bsC EA EB EC rfl
        hCA hmA hrA hA_eq hCB hmB hrB hB_eq hCC hmC hrC hC_eq (Or.inl ⟨hCA0, hBC2⟩)
    · by_cases hCB0 : CB = []
      · have hCA2 : 2 ≤ CC.length ∨ 2 ≤ CA.length := by simp [hCB0] at hall_le1; omega
        apply C2C3ObstructionOrCore.of_rot hA.mem_closure hB.mem_closure hC.mem_closure
        exact h_step B C A CB CC CA pB pC pA bsB bsC bsA EB EC EA (c2c3Measure_rot A B C)
          hCB hmB hrB hB_eq hCC hmC hrC hC_eq hCA hmA hrA hA_eq (Or.inl ⟨hCB0, hCA2⟩)
      · by_cases hCC0 : CC = []
        · have hAB2 : 2 ≤ CA.length ∨ 2 ≤ CB.length := by simp [hCC0] at hall_le1; omega
          apply C2C3ObstructionOrCore.of_rot hA.mem_closure hB.mem_closure hC.mem_closure
          apply C2C3ObstructionOrCore.of_rot hB.mem_closure hC.mem_closure hA.mem_closure
          exact h_step C A B CC CA CB pC pA pB bsC bsA bsB EC EA EB
            ((c2c3Measure_rot B C A).trans (c2c3Measure_rot A B C))
            hCC hmC hrC hC_eq hCA hmA hrA hA_eq hCB hmB hrB hB_eq (Or.inl ⟨hCC0, hAB2⟩)
        · by_cases hCC2 : 2 ≤ CC.length
          · exact h_step A B C CA CB CC pA pB pC bsA bsB bsC EA EB EC rfl
              hCA hmA hrA hA_eq hCB hmB hrB hB_eq hCC hmC hrC hC_eq
              (Or.inr ⟨hCA0, hCB0, hCC0, hCC2⟩)
          · by_cases hCA2 : 2 ≤ CA.length
            · apply C2C3ObstructionOrCore.of_rot hA.mem_closure hB.mem_closure hC.mem_closure
              exact h_step B C A CB CC CA pB pC pA bsB bsC bsA EB EC EA (c2c3Measure_rot A B C)
                hCB hmB hrB hB_eq hCC hmC hrC hC_eq hCA hmA hrA hA_eq
                (Or.inr ⟨hCB0, hCC0, hCA0, hCA2⟩)
            · have hCB2 : 2 ≤ CB.length := by omega
              apply C2C3ObstructionOrCore.of_rot hA.mem_closure hB.mem_closure hC.mem_closure
              apply C2C3ObstructionOrCore.of_rot hB.mem_closure hC.mem_closure hA.mem_closure
              exact h_step C A B CC CA CB pC pA pB bsC bsA bsB EC EA EB
                ((c2c3Measure_rot B C A).trans (c2c3Measure_rot A B C))
                hCC hmC hrC hC_eq hCA hmA hrA hA_eq hCB hmB hrB hB_eq
                (Or.inr ⟨hCC0, hCA0, hCB0, hCB2⟩)

end AKnC2C3CoatReductionAllN
