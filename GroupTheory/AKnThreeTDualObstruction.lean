import AKnZnBridgeObstruction

/-! The zero-braid-factor obstruction, four and five multiplication bounds, and the one-braid-factor case. -/

namespace AKnThreeTDualObstruction

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive primitive_conj_of_expSum isPrimitive_inv isPrimitive_conj π T)
open TheoremBAllN
open AKnTwoTAllN
open AKnThreeTAnalysis
open AKnZnQuotient
open AKnZnBridgeObstruction

-- ============================================================================
-- Section 1: Unconditional `k₀ = 0` Three-`T` Impossibility (`∀ n ≥ 3`)
-- ============================================================================

private theorem zn_good_of_conj_goodPosWord {n : ℕ} (hn : 3 ≤ n)
    {u v : Word 2} (hv : GoodPosWord v) (hconj : IsConj u v) :
    let g_u := rhoZn n (by omega) u
    cycRedZn n (evalWordZn g_u) ≠ [] ∧
    hasBadSyl n (cycRedZn n (evalWordZn g_u)) = false := by
  have hn2 : 2 ≤ n := by omega
  obtain ⟨L_v, hLv_ne, _, _, _, hLv_nobad, _, hLv_cyc⟩ := goodPosWord_zn_invariant hn hv
  obtain ⟨c, hc⟩ := isConj_iff.mp hconj
  have hmap : rhoZn n hn2 c * rhoZn n hn2 u * (rhoZn n hn2 c)⁻¹ = rhoZn n hn2 v := by
    rw [← hc, map_mul, map_mul, map_inv]
  have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 c) (rhoZn_mem_HZn hn2 u)
  rw [hmap, hLv_cyc] at hrot
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hnil
    have hlen := isRotEqv_length hrot
    rw [hnil, List.length_nil] at hlen
    exact hLv_ne (List.eq_nil_of_length_eq_zero hlen)
  · rw [← hasBadSyl_of_isRotEqv n hrot]
    exact hLv_nobad

private theorem zn_bad_of_k0_zero_form {n : ℕ} (hn : 3 ≤ n)
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (hk0 : rCount E_S0 = 0)
    {u : Word 2} (hform : Type13 S₀ u ∨ Type23 S₀ u) :
    let g_u := rhoZn n (by omega) u
    cycRedZn n (evalWordZn g_u) = [] ∨
    hasBadSyl n (cycRedZn n (evalWordZn g_u)) = true := by
  have hn2 : 2 ≤ n := by omega
  have hrho_S0 : rhoZn n hn2 S₀ = 1 := by
    rw [← hS0]; exact rhoZn_evalColored_rCount_zero hn2 E_S0 hk0
  have hrho_sConj : ∀ (bS : Bool) (d : Word 2), rhoZn n hn2 (sConj S₀ bS d) = 1 := by
    intro bS d; unfold sConj; cases bS <;> simp [zpowBool, map_mul, map_inv, hrho_S0]
  rcases hform with h13 | h23
  · obtain ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ := h13
    have hrho_u :
        rhoZn n hn2 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
          rhoZn n hn2 a * rhoZn n hn2 (zpowBool relAK bR) * (rhoZn n hn2 a)⁻¹ := by
      simp [rConj, map_mul, map_inv, hrho_sConj]
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 a)
      (rhoZn_mem_HZn hn2 (zpowBool relAK bR))
    have hbad1 := (one_R_zn_obstruction hn bR).2
    dsimp only at hbad1 ⊢
    right
    rw [hrho_u, hasBadSyl_of_isRotEqv n hrot]
    exact hbad1
  · obtain ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩ := h23
    let g_mid := rhoZn n hn2 (a₁⁻¹ * a₂)
    let W_core := rhoZn n hn2 (zpowBool relAK bR₁) * g_mid *
      rhoZn n hn2 (zpowBool relAK bR₂) * g_mid⁻¹
    have hrho_u :
        rhoZn n hn2 (rConj bR₁ a₁ * rConj bR₂ a₂ *
            sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
          rhoZn n hn2 a₁ * W_core * (rhoZn n hn2 a₁)⁻¹ := by
      dsimp [W_core, g_mid]
      simp only [rConj, map_mul, map_inv, hrho_sConj, mul_one]
      group
    have hW_mem : W_core ∈ HZn n := by
      dsimp [W_core, g_mid]
      exact (HZn n).mul_mem
        ((HZn n).mul_mem ((HZn n).mul_mem (rhoZn_mem_HZn hn2 _) (rhoZn_mem_HZn hn2 _))
          (rhoZn_mem_HZn hn2 _))
        ((HZn n).inv_mem (rhoZn_mem_HZn hn2 _))
    have hrot := isRotEqv_cycRedZn_conj_HZn hn2 (rhoZn_mem_HZn hn2 a₁) hW_mem
    have htwo := two_R_zn_obstruction hn bR₁ bR₂ (rhoZn_mem_HZn hn2 (a₁⁻¹ * a₂))
    dsimp only at htwo ⊢
    rw [hrho_u]
    rcases htwo with hnil | hbad
    · left
      have hlen := isRotEqv_length hrot
      change (cycRedZn n (evalWordZn _)).length = (cycRedZn n (evalWordZn W_core)).length at hlen
      rw [hnil, List.length_nil] at hlen
      exact List.eq_nil_of_length_eq_zero hlen
    · right
      rw [hasBadSyl_of_isRotEqv n hrot]
      exact hbad

/-- **Complete Unconditional `k₀ = 0` Three-`T` Impossibility Theorem (`∀ n ≥ 3`):**
For every `n ≥ 3` and every word `S₀` admitting a colored expression `E_S0` with `tCount E_S0 = 1`
and `rCount E_S0 = 0` (in particular `S₀ = TnWord n` or any conjugate of `(TnWord n)^±1`), no word
`w` of shape `Type13 S₀ w` (`1 R + 3 S₀`) or `Type23 S₀ w` (`2 R + 3 S₀`) can be primitive in the
free group `Word 2`. -/
theorem three_T_k0_zero_impossible_all_n {n : ℕ} (hn : 3 ≤ n)
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1) (hk0 : rCount E_S0 = 0)
    {w : Word 2} (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    ¬ IsPrimitive w := by
  intro hw
  have h_ab :
      (expSum 0 w + expSum 1 w = 1 ∨ expSum 0 w + expSum 1 w = -1 ∨
        expSum 0 w + expSum 1 w = 3 ∨ expSum 0 w + expSum 1 w = -3) ∧
      |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| ≤ 2 := by
    rcases hform with h13 | h23
    · obtain ⟨hs, hr1⟩ := (type13_abelian_bound n hS0 h1 h13).2 hk0
      exact ⟨hs, by linarith⟩
    · obtain ⟨hs, hr02⟩ := (type23_abelian_bound n hS0 h1 h23).2 hk0
      refine ⟨hs, ?_⟩
      rcases hr02 with h0 | h2 <;> linarith
  obtain ⟨v, hv_good, hconj_v⟩ := k0_zero_primitive_conj_goodPosWord hn hw h_ab.1 h_ab.2
  rcases hconj_v with hcw | hcwinv
  · obtain ⟨hne, hnobad⟩ := zn_good_of_conj_goodPosWord hn hv_good hcw
    rcases zn_bad_of_k0_zero_form hn hS0 hk0 hform with hnil | hbad
    · exact hne hnil
    · rw [hnobad] at hbad; exact Bool.noConfusion hbad
  · have hform_inv : Type13 S₀ w⁻¹ ∨ Type23 S₀ w⁻¹ :=
      hform.elim (fun h => Or.inl h.inv) (fun h => Or.inr h.inv)
    obtain ⟨hne, hnobad⟩ := zn_good_of_conj_goodPosWord hn hv_good hcwinv
    rcases zn_bad_of_k0_zero_form hn hS0 hk0 hform_inv with hnil | hbad
    · exact hne hnil
    · rw [hnobad] at hbad; exact Bool.noConfusion hbad

/-- Direct `AK(3)` specialization for pure `TnWord 3` (`x³ Y⁴`): no `1 R + 3 T_3` or
`2 R + 3 T_3` route-tree product is primitive in `Word 2`. -/
theorem ak3_three_T_pure_Tn_impossible {w : Word 2}
    (hform : Type13 (TnWord 3) w ∨ Type23 (TnWord 3) w) :
    ¬ IsPrimitive w := by
  let E_T : ColoredExpr := [⟨true, true, 1⟩]
  have heval : evalColored 3 E_T = TnWord 3 := by
    simp [E_T, evalColored, evalFactor, baseRelator]
  exact three_T_k0_zero_impossible_all_n (by decide) heval rfl rfl hform

-- ============================================================================
-- Section 2: Upgraded Multiplication Lower Bounds (`≥ 4` First Primitive, `≥ 5` Trivialization)
-- ============================================================================

private theorem upd_self {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v i = v :=
  Function.update_self i v f

private theorem upd_other {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f i v (otherSlot i) = f (otherSlot i) :=
  Function.update_of_ne (otherSlot_ne i) v f

private theorem upd_other_hit {α : Type*} (f : Fin 2 → α) (i : Fin 2) (v : α) :
    Function.update f (otherSlot i) v i = f i :=
  Function.update_of_ne (otherSlot_ne i).symm v f

/-- Refined five-phase structural invariant tracking pre-Step-`A` `R`-multiplications (`rCount E_S0`). -/
inductive PrePrimInv4 (n : ℕ) (muls : ℕ) (r : Relators 2) (E : Fin 2 → ColoredExpr) : Prop
  | phase0 (i : Fin 2)
      (hR : OneR (r i))
      (ht0 : tCount (E i) = 0)
      (ht1 : tCount (E (otherSlot i)) = 1)
      (hm0 : rCount (E (otherSlot i)) = 0 ∨ 1 ≤ muls) :
      PrePrimInv4 n muls r E
  | phase1 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : (if rCount E_S0 = 0 then 0 else 1) + 1 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (hS : OneS S₀ (r i))
      (ht_i : tCount (E i) = 1)
      (hRS : OneR_OneS S₀ (r (otherSlot i)))
      (ht_o : tCount (E (otherSlot i)) = 1) :
      PrePrimInv4 n muls r E
  | phase2 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : (if rCount E_S0 = 0 then 0 else 1) + 2 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (hR2S : OneR_TwoS S₀ (r i))
      (ht_i : tCount (E i) = 2)
      (hOther : OneS S₀ (r (otherSlot i)) ∨ OneR_OneS S₀ (r (otherSlot i)))
      (ht_o : tCount (E (otherSlot i)) = 1) :
      PrePrimInv4 n muls r E
  | phase3 (i : Fin 2) (S₀ : Word 2) (E_S0 : ColoredExpr)
      (hm : (if rCount E_S0 = 0 then 0 else 1) + 3 ≤ muls)
      (hS0_eval : evalColored n E_S0 = S₀)
      (hS0_t1 : tCount E_S0 = 1)
      (h3 : Type13 S₀ (r i) ∨ Type23 S₀ (r i))
      (ht_i : tCount (E i) = 3)
      (hOther_not_prim : ¬ IsPrimitive (r (otherSlot i)))
      (ht_o : 1 ≤ tCount (E (otherSlot i))) :
      PrePrimInv4 n muls r E
  | phase4 (i : Fin 2)
      (hm : 4 ≤ muls)
      (ht_i : 4 ≤ tCount (E i))
      (ht_o : 1 ≤ tCount (E (otherSlot i)))
      (hOther_guard : tCount (E (otherSlot i)) < 4 → ¬ IsPrimitive (r (otherSlot i))) :
      PrePrimInv4 n muls r E

theorem prePrimInv4_prim_consequences {n muls : ℕ} (hn : 3 ≤ n)
    {r : Relators 2} {E : Fin 2 → ColoredExpr}
    (heval : ∀ k, evalColored n (E k) = r k)
    (hinv : PrePrimInv4 n muls r E)
    {j : Fin 2} (hj : IsPrimitive (r j)) :
    3 ≤ tCount (E j) ∧ 4 ≤ muls ∧
      (tCount (E j) = 3 →
        ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
          evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧ 1 ≤ rCount E_S0 ∧
          (IsConj (π (xyToPb S₀)) (π (T n)) ∨ IsConj (π (xyToPb S₀)) (π (T n))⁻¹) ∧
          (Type13 S₀ (r j) ∨ Type23 S₀ (r j))) := by
  have hn2 : 2 ≤ n := by omega
  cases hinv with
  | phase0 i hR _ ht1 _ =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact oneR_not_primitive n hR hj
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht1
  | phase1 i S₀ E_S0 _ _ _ _ ht_i _ ht_o =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact theoremB1 hn2 _ (E j) hj (heval _) ht_i
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht_o
  | phase2 i S₀ E_S0 _ hS0_eval hS0_t1 hR2S _ _ ht_o =>
      exfalso
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact oneR_twoS_not_primitive_all_n hn hS0_eval hS0_t1 hR2S hj
      · rw [eq_otherSlot_of_ne hne.symm] at hj
        exact theoremB1 hn2 _ (E (otherSlot i)) hj (heval _) ht_o
  | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim _ =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · have hk0_ne : rCount E_S0 ≠ 0 :=
          fun hk0 => three_T_k0_zero_impossible_all_n hn hS0_eval hS0_t1 hk0 h3 hj
        rw [if_neg hk0_ne] at hm
        refine ⟨by omega, hm, fun _ => ⟨S₀, E_S0, hS0_eval, hS0_t1, by omega, ?_, h3⟩⟩
        have hc := π_xyToPb_isConj_Tn_of_tCount_one n E_S0 hS0_t1
        rwa [hS0_eval] at hc
      · exfalso
        rw [eq_otherSlot_of_ne hne.symm] at hj
        exact hOther_not_prim hj
  | phase4 i hm ht_i _ hOther_guard =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · exact ⟨by omega, hm, fun h3 => by omega⟩
      · rw [eq_otherSlot_of_ne hne.symm] at hj ⊢
        have hge4 : 4 ≤ tCount (E (otherSlot i)) := by
          by_contra hlt
          exact hOther_guard (Nat.lt_of_not_le hlt) hj
        exact ⟨by omega, hm, fun h3 => by omega⟩

theorem prePrimInv4_step {n muls : ℕ}
    {r : Relators 2} {E : Fin 2 → ColoredExpr}
    (heval : ∀ k, evalColored n (E k) = r k)
    (hno_prim : ¬ HasPrimitiveRow r)
    (hinv : PrePrimInv4 n muls r E)
    (s : ColoredStep) :
    PrePrimInv4 n ((if s.isMul then 1 else 0) + muls)
      (applyWordStep s r) (applyExprStep s E) := by
  have hnot_prim : ∀ k : Fin 2, ¬ IsPrimitive (r k) := fun k hk => hno_prim ⟨k, hk⟩
  cases s with
  | inv j =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 hm0 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase0 j ?_ ?_ ?_ ?_
            · rw [upd_self]; exact hR.inv
            · rw [upd_self, tCount_inv]; exact ht0
            · rw [upd_other]; exact ht1
            · rw [upd_other]; exact hm0
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact hR
            · rw [upd_other_hit]; exact ht0
            · rw [upd_self, tCount_inv]; exact ht1
            · rw [upd_self, rCount_inv]; exact hm0
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase1 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact hS.inv
            · rw [upd_self, tCount_inv]; exact ht_i
            · rw [upd_other]; exact hRS
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase1 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact hS
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self]; exact hRS.inv
            · rw [upd_self, tCount_inv]; exact ht_o
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase2 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact hR2S.inv
            · rw [upd_self, tCount_inv]; exact ht_i
            · rw [upd_other]; exact hOther
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact hR2S
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self]; exact hOther.elim (fun h => Or.inl h.inv) (fun h => Or.inr h.inv)
            · rw [upd_self, tCount_inv]; exact ht_o
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase3 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact h3.elim (fun h => Or.inl h.inv) (fun h => Or.inr h.inv)
            · rw [upd_self, tCount_inv]; exact ht_i
            · rw [upd_other]; exact hOther_not_prim
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact h3
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self]; intro hp; exact hOther_not_prim (by simpa using isPrimitive_inv hp)
            · rw [upd_self, tCount_inv]; exact ht_o
      | phase4 i hm ht_i ht_o hOther_guard =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase4 j hm ?_ ?_ ?_
            · rw [upd_self, tCount_inv]; exact ht_i
            · rw [upd_other]; exact ht_o
            · rw [upd_other, upd_other]; exact hOther_guard
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 i hm ?_ ?_ ?_
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self, tCount_inv]; exact ht_o
            · rw [upd_self, upd_self, tCount_inv]
              intro hlt hp; exact hOther_guard hlt (by simpa using isPrimitive_inv hp)
  | conj j w =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 hm0 =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase0 j ?_ ?_ ?_ ?_
            · rw [upd_self]; exact hR.conj w
            · rw [upd_self, tCount_conj]; exact ht0
            · rw [upd_other]; exact ht1
            · rw [upd_other]; exact hm0
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact hR
            · rw [upd_other_hit]; exact ht0
            · rw [upd_self, tCount_conj]; exact ht1
            · rw [upd_self, rCount_conj]; exact hm0
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase1 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact hS.conj w
            · rw [upd_self, tCount_conj]; exact ht_i
            · rw [upd_other]; exact hRS
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase1 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact hS
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self]; exact hRS.conj w
            · rw [upd_self, tCount_conj]; exact ht_o
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase2 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact hR2S.conj w
            · rw [upd_self, tCount_conj]; exact ht_i
            · rw [upd_other]; exact hOther
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact hR2S
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self]; exact hOther.elim (fun h => Or.inl (h.conj w)) (fun h => Or.inr (h.conj w))
            · rw [upd_self, tCount_conj]; exact ht_o
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim ht_o =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase3 j S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact h3.elim (fun h => Or.inl (h.conj w)) (fun h => Or.inr (h.conj w))
            · rw [upd_self, tCount_conj]; exact ht_i
            · rw [upd_other]; exact hOther_not_prim
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 i S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_other_hit]; exact h3
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self]
              intro hp
              exact hOther_not_prim (by simpa [mul_assoc] using isPrimitive_conj (c := w⁻¹) hp)
            · rw [upd_self, tCount_conj]; exact ht_o
      | phase4 i hm ht_i ht_o hOther_guard =>
          rcases Decidable.eq_or_ne j i with rfl | hne
          · refine .phase4 j hm ?_ ?_ ?_
            · rw [upd_self, tCount_conj]; exact ht_i
            · rw [upd_other]; exact ht_o
            · rw [upd_other, upd_other]; exact hOther_guard
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 i hm ?_ ?_ ?_
            · rw [upd_other_hit]; exact ht_i
            · rw [upd_self, tCount_conj]; exact ht_o
            · rw [upd_self, upd_self, tCount_conj]
              intro hlt hp
              exact hOther_guard hlt (by simpa [mul_assoc] using isPrimitive_conj (c := w⁻¹) hp)
  | swap =>
      simp only [ColoredStep.isMul, Bool.false_eq_true, if_false, Nat.zero_add,
        applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 hm0 =>
          refine .phase0 (otherSlot i) ?_ ?_ ?_ ?_ <;> simpa [otherSlot_invol]
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          refine .phase1 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          refine .phase2 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
      | phase3 i S₀ E_S0 hm hS0_eval hS0_t1 h3 ht_i hOther_not_prim ht_o =>
          refine .phase3 (otherSlot i) S₀ E_S0 hm hS0_eval hS0_t1 ?_ ?_ ?_ ?_ <;>
            simpa [otherSlot_invol]
      | phase4 i hm ht_i ht_o hOther_guard =>
          refine .phase4 (otherSlot i) hm ?_ ?_ ?_ <;> simpa [otherSlot_invol]
  | mulRight dst pos =>
      simp only [ColoredStep.isMul, if_true, applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 hm0 =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · let S₀ := r (otherSlot dst)
            let E_S0 := E (otherSlot dst)
            have hS_self : OneS S₀ S₀ := ⟨true, 1, by simp [sConj]⟩
            have hm1 : (if rCount E_S0 = 0 then 0 else 1) + 1 ≤ 1 + muls := by
              split_ifs with hr0
              · omega
              · rcases hm0 with h0 | hge1
                · exact absurd h0 hr0
                · omega
            refine .phase1 (otherSlot dst) S₀ E_S0 hm1 (heval _) ht1 ?_ ?_ ?_ ?_
            · rw [upd_other]; exact hS_self
            · rw [upd_other]; exact ht1
            · rw [otherSlot_invol, upd_self]; exact (mul_oneR_oneS hR (hS_self.zpow pos)).1
            · rw [otherSlot_invol, upd_self, tCount_append, tCount_exprSigned, ht0, ht1]
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ (Or.inr (by omega))
            · rw [upd_other_hit]; exact hR
            · rw [upd_other_hit]; exact ht0
            · rw [upd_self, tCount_append, tCount_exprSigned, otherSlot_invol, ht1, ht0]
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase2 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact (mul_oneR_oneS_with_oneS (hRS.zpow pos) hS).2
            · rw [upd_self, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_other]; exact Or.inr hRS
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol]; exact (mul_oneR_oneS_with_oneS hRS (hS.zpow pos)).1
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, upd_other_hit]; exact Or.inl hS
            · rw [otherSlot_invol, upd_other_hit]; exact ht_i
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase3 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS hR2S (hS.zpow pos)).1
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS hR2S (hRS.zpow pos)).1
            · rw [upd_self, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_other]; exact hnot_prim (otherSlot dst)
            · rw [upd_other]; omega
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS (hR2S.zpow pos) hS).2
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS (hR2S.zpow pos) hRS).2
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, upd_other_hit]; exact hnot_prim i
            · rw [otherSlot_invol, upd_other_hit]; omega
      | phase3 i S₀ E_S0 hm _ _ _ ht_i _ ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [upd_self, tCount_append, tCount_exprSigned]; omega
            · rw [upd_other]; exact ht_o
            · rw [upd_other, upd_other]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, upd_other_hit]; omega
            · rw [otherSlot_invol, upd_other_hit, upd_other_hit]; intro _; exact hnot_prim i
      | phase4 i hm ht_i ht_o _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [upd_self, tCount_append, tCount_exprSigned]; omega
            · rw [upd_other]; exact ht_o
            · rw [upd_other, upd_other]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, upd_other_hit]; omega
            · rw [otherSlot_invol, upd_other_hit, upd_other_hit]; intro _; exact hnot_prim i
  | mulLeft dst pos =>
      simp only [ColoredStep.isMul, if_true, applyWordStep, applyExprStep]
      cases hinv with
      | phase0 i hR ht0 ht1 hm0 =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · let S₀ := r (otherSlot dst)
            let E_S0 := E (otherSlot dst)
            have hS_self : OneS S₀ S₀ := ⟨true, 1, by simp [sConj]⟩
            have hm1 : (if rCount E_S0 = 0 then 0 else 1) + 1 ≤ 1 + muls := by
              split_ifs with hr0
              · omega
              · rcases hm0 with h0 | hge1
                · exact absurd h0 hr0
                · omega
            refine .phase1 (otherSlot dst) S₀ E_S0 hm1 (heval _) ht1 ?_ ?_ ?_ ?_
            · rw [upd_other]; exact hS_self
            · rw [upd_other]; exact ht1
            · rw [otherSlot_invol, upd_self]; exact (mul_oneR_oneS hR (hS_self.zpow pos)).2
            · rw [otherSlot_invol, upd_self, tCount_append, tCount_exprSigned, ht0, ht1]
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase0 i ?_ ?_ ?_ (Or.inr (by omega))
            · rw [upd_other_hit]; exact hR
            · rw [upd_other_hit]; exact ht0
            · rw [upd_self, tCount_append, tCount_exprSigned, otherSlot_invol, ht1, ht0]
      | phase1 i S₀ E_S0 hm hS0_eval hS0_t1 hS ht_i hRS ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase2 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]; exact (mul_oneR_oneS_with_oneS (hRS.zpow pos) hS).1
            · rw [upd_self, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_other]; exact Or.inr hRS
            · rw [upd_other]; exact ht_o
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase2 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol]; exact (mul_oneR_oneS_with_oneS hRS (hS.zpow pos)).2
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, upd_other_hit]; exact Or.inl hS
            · rw [otherSlot_invol, upd_other_hit]; exact ht_i
      | phase2 i S₀ E_S0 hm hS0_eval hS0_t1 hR2S ht_i hOther ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase3 dst S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS hR2S (hS.zpow pos)).2
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS hR2S (hRS.zpow pos)).2
            · rw [upd_self, tCount_append, tCount_exprSigned, ht_i, ht_o]
            · rw [upd_other]; exact hnot_prim (otherSlot dst)
            · rw [upd_other]; omega
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase3 (otherSlot i) S₀ E_S0 (by omega) hS0_eval hS0_t1 ?_ ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol]
              rcases hOther with hS | hRS
              · exact Or.inl (mul_oneR_twoS_with_oneS (hR2S.zpow pos) hS).1
              · exact Or.inr (mul_oneR_twoS_with_oneR_oneS (hR2S.zpow pos) hRS).1
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned, ht_o, ht_i]
            · rw [otherSlot_invol, upd_other_hit]; exact hnot_prim i
            · rw [otherSlot_invol, upd_other_hit]; omega
      | phase3 i S₀ E_S0 hm _ _ _ ht_i _ ht_o =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [upd_self, tCount_append, tCount_exprSigned]; omega
            · rw [upd_other]; exact ht_o
            · rw [upd_other, upd_other]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, upd_other_hit]; omega
            · rw [otherSlot_invol, upd_other_hit, upd_other_hit]; intro _; exact hnot_prim i
      | phase4 i hm ht_i ht_o _ =>
          rcases Decidable.eq_or_ne dst i with rfl | hne
          · refine .phase4 dst (by omega) ?_ ?_ ?_
            · rw [upd_self, tCount_append, tCount_exprSigned]; omega
            · rw [upd_other]; exact ht_o
            · rw [upd_other, upd_other]; intro _; exact hnot_prim (otherSlot dst)
          · rw [eq_otherSlot_of_ne hne.symm]
            refine .phase4 (otherSlot i) (by omega) ?_ ?_ ?_
            · rw [upd_self, otherSlot_invol, tCount_append, tCount_exprSigned]; omega
            · rw [otherSlot_invol, upd_other_hit]; omega
            · rw [otherSlot_invol, upd_other_hit, upd_other_hit]; intro _; exact hnot_prim i

theorem isAKnStart_exists_phase0_four (n : ℕ) {r₀ : Relators 2} (hstart : IsAKnStart n r₀) :
    ∃ E₀ : Fin 2 → ColoredExpr,
      (∀ k, evalColored n (E₀ k) = r₀ k) ∧ PrePrimInv4 n 0 r₀ E₀ := by
  obtain ⟨i, posR, posT, cR, cT, hi, ho⟩ := hstart
  let E₀ : Fin 2 → ColoredExpr := fun k =>
    if k = i then [⟨false, posR, cR⟩] else [⟨true, posT, cT⟩]
  refine ⟨E₀, ?_, ?_⟩
  · intro k
    rcases Decidable.eq_or_ne k i with rfl | hne
    · simp only [E₀, if_true]; rw [hi]
      cases posR <;> simp [evalColored, evalFactor, baseRelator, zpowBool]
    · simp only [E₀, if_neg hne]; rw [eq_otherSlot_of_ne hne.symm, ho]
      cases posT <;> simp [evalColored, evalFactor, baseRelator, zpowBool]
  · refine .phase0 i ⟨posR, cR, hi⟩ ?_ ?_ (Or.inl ?_)
    · simp [E₀, tCount]
    · simp [E₀, if_neg (otherSlot_ne i), tCount]
    · simp [E₀, if_neg (otherSlot_ne i), rCount]

theorem not_hasPrimitiveRow_aknStart {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀) :
    ¬ HasPrimitiveRow r₀ := by
  obtain ⟨E₀, heval₀, hinv₀⟩ := isAKnStart_exists_phase0_four n hstart
  rintro ⟨j, hj⟩
  have h4 := (prePrimInv4_prim_consequences hn heval₀ hinv₀ hj).2.1
  omega

/-- Because every single AC move modifies at most one row (or swaps two rows), stepping from a
presentation with **no** primitive row leaves **at least one** row non-primitive. -/
theorem applyWordStep_preserves_one_nonprim {r : Relators 2}
    (hno : ¬ HasPrimitiveRow r) (s : ColoredStep) :
    ∃ k : Fin 2, ¬ IsPrimitive (applyWordStep s r k) := by
  have hnot : ∀ k : Fin 2, ¬ IsPrimitive (r k) := fun k hk => hno ⟨k, hk⟩
  cases s with
  | inv j => exact ⟨otherSlot j, by rw [applyWordStep, upd_other]; exact hnot _⟩
  | conj j w => exact ⟨otherSlot j, by rw [applyWordStep, upd_other]; exact hnot _⟩
  | mulRight dst pos => exact ⟨otherSlot dst, by rw [applyWordStep, upd_other]; exact hnot _⟩
  | mulLeft dst pos => exact ⟨otherSlot dst, by rw [applyWordStep, upd_other]; exact hnot _⟩
  | swap => exact ⟨0, by simp only [applyWordStep]; exact hnot _⟩

theorem prePrimInv4_until_first_primitive {n muls : ℕ} (hn : 3 ≤ n)
    (steps : List ColoredStep)
    (r : Relators 2) (E : Fin 2 → ColoredExpr)
    (heval : ∀ k, evalColored n (E k) = r k)
    (hinv : PrePrimInv4 n muls r E)
    (h_one_nonprim : ∃ k : Fin 2, ¬ IsPrimitive (r k))
    (hend : HasPrimitiveRow (runWordSteps steps r)) :
    ∃ (pref suff : List ColoredStep) (j : Fin 2),
      steps = pref ++ suff ∧
      IsPrimitive (runWordSteps pref r j) ∧
      (∃ k : Fin 2, ¬ IsPrimitive (runWordSteps pref r k)) ∧
      3 ≤ tCount (runExprSteps pref E j) ∧
      4 ≤ countMuls pref + muls ∧
      (tCount (runExprSteps pref E j) = 3 →
        ∃ (S₀ : Word 2) (E_S0 : ColoredExpr),
          evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧ 1 ≤ rCount E_S0 ∧
          (IsConj (π (xyToPb S₀)) (π (T n)) ∨ IsConj (π (xyToPb S₀)) (π (T n))⁻¹) ∧
          (Type13 S₀ (runWordSteps pref r j) ∨ Type23 S₀ (runWordSteps pref r j))) := by
  classical
  by_cases hnow : HasPrimitiveRow r
  · obtain ⟨j, hj⟩ := hnow
    obtain ⟨ht3, hm4, hfac⟩ := prePrimInv4_prim_consequences hn heval hinv hj
    exact ⟨[], steps, j, rfl, hj, h_one_nonprim, ht3, by simpa [countMuls] using hm4, hfac⟩
  · cases steps with
    | nil => exfalso; exact hnow hend
    | cons s rest =>
        have hstep_inv := prePrimInv4_step heval hnow hinv s
        have hstep_eval := evalColored_applyExprStep n s r E heval
        have hstep_nonprim := applyWordStep_preserves_one_nonprim hnow s
        obtain ⟨pref, suff, j, heq, hj, hnp, ht3, hm4, hfac⟩ :=
          prePrimInv4_until_first_primitive hn rest (applyWordStep s r) (applyExprStep s E)
            hstep_eval hstep_inv hstep_nonprim hend
        refine ⟨s :: pref, suff, j, by rw [heq]; rfl, hj, hnp, ht3, ?_, hfac⟩
        simpa [countMuls, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm4

private theorem countMuls_append (L₁ L₂ : List ColoredStep) :
    countMuls (L₁ ++ L₂) = countMuls L₁ + countMuls L₂ := by
  induction L₁ with
  | nil => simp [countMuls]
  | cons x xs ih => simp [countMuls, ih, Nat.add_assoc]

private theorem runWordSteps_append (L₁ L₂ : List ColoredStep) (r : Relators 2) :
    runWordSteps (L₁ ++ L₂) r = runWordSteps L₂ (runWordSteps L₁ r) := by
  induction L₁ generalizing r with
  | nil => rfl
  | cons s xs ih => exact ih (applyWordStep s r)

/-- **Unconditional Four-Multiplication Lower Bound to First Primitive (`∀ n ≥ 3`):**
Every `(M1)/(M2)/(M3)` route (`ColoredStep`) from any `AK(n)` start (`n ≥ 3`) to any presentation
containing a primitive row:
1. Uses **at least `4` multiplication steps** in its prefix to the first primitive row
   (`4 ≤ countMuls pref`), hence `4 ≤ countMuls steps` overall (ruling out all `0, 1, 2, 3`-mul
   routes to a primitive relator).
2. At the first primitive state, still has a non-primitive second row, and if `tCount = 3`,
   forces **`1 ≤ rCount E_S0`** and canonical factor count `rCount E_canon ≥ 4` (`rCount + tCount ≥ 7`). -/
theorem akn_first_primitive_min_four_mults_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (steps : List ColoredStep)
    (hend : HasPrimitiveRow (runWordSteps steps r₀)) :
    ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
      (∀ k, evalColored n (E₀ k) = r₀ k) ∧
      steps = pref ++ suff ∧
      evalColored n (runExprSteps pref E₀ j) = runWordSteps pref r₀ j ∧
      IsPrimitive (runWordSteps pref r₀ j) ∧
      (∃ k : Fin 2, ¬ IsPrimitive (runWordSteps pref r₀ k)) ∧
      3 ≤ tCount (runExprSteps pref E₀ j) ∧
      4 ≤ countMuls pref ∧
      4 ≤ countMuls steps ∧
      (tCount (runExprSteps pref E₀ j) = 3 →
        ∃ (S₀ : Word 2) (E_S0 E_canon : ColoredExpr),
          evalColored n E_S0 = S₀ ∧ tCount E_S0 = 1 ∧ 1 ≤ rCount E_S0 ∧
          (Type13 S₀ (runWordSteps pref r₀ j) ∨ Type23 S₀ (runWordSteps pref r₀ j)) ∧
          evalColored n E_canon = runWordSteps pref r₀ j ∧
          tCount E_canon = 3 ∧ 4 ≤ rCount E_canon ∧ 7 ≤ rCount E_canon + tCount E_canon) := by
  obtain ⟨E₀, heval₀, hinv₀⟩ := isAKnStart_exists_phase0_four n hstart
  have hno₀ := not_hasPrimitiveRow_aknStart hn hstart
  have hnp₀ : ∃ k : Fin 2, ¬ IsPrimitive (r₀ k) := ⟨0, fun h0 => hno₀ ⟨0, h0⟩⟩
  obtain ⟨pref, suff, j, hsplit, hj, hnp, ht3, hm4, hfac⟩ :=
    prePrimInv4_until_first_primitive hn steps r₀ E₀ heval₀ hinv₀ hnp₀ hend
  have hm_pref : 4 ≤ countMuls pref := by omega
  have hm_all : 4 ≤ countMuls steps := by
    rw [hsplit, countMuls_append]; omega
  refine ⟨E₀, pref, suff, j, heval₀, hsplit,
    evalColored_runExprSteps n pref r₀ E₀ heval₀ j,
    hj, hnp, ht3, hm_pref, hm_all, ?_⟩
  intro ht_eq3
  obtain ⟨S₀, E_S0, hS0_eval, hS0_t1, hk0_pos, _, hform⟩ := hfac ht_eq3
  rcases hform with h13 | h23
  · obtain ⟨E_c, hEc_eval, hEc_t, hEc_r⟩ := type13_exists_colored n hS0_eval hS0_t1 h13
    exact ⟨S₀, E_S0, E_c, hS0_eval, hS0_t1, hk0_pos, Or.inl h13, hEc_eval, hEc_t,
      by omega, by omega⟩
  · obtain ⟨E_c, hEc_eval, hEc_t, hEc_r⟩ := type23_exists_colored n hS0_eval hS0_t1 h23
    exact ⟨S₀, E_S0, E_c, hS0_eval, hS0_t1, hk0_pos, Or.inr h23, hEc_eval, hEc_t,
      by omega, by omega⟩

/-- Official `ACPath` four-multiplication lower bound to any presentation with a primitive row (`∀ n ≥ 3`). -/
theorem akn_ac_path_first_primitive_min_four_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ r_end : Relators 2} (hstart : IsAKnStart n r₀)
    (p : ACPath r₀ r_end) (hend : HasPrimitiveRow r_end) :
    4 ≤ p.mulCount := by
  have hend' : HasPrimitiveRow (runWordSteps p.toColoredSteps r₀) := by
    rwa [p.run_toColoredSteps]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hm4, _⟩ :=
    akn_first_primitive_min_four_mults_all_n hn hstart p.toColoredSteps hend'
  rwa [p.countMuls_toColoredSteps] at hm4

theorem ac00399_first_primitive_min_four
    {r_end : Relators 2} (p : ACPath ac00399Start r_end) (hend : HasPrimitiveRow r_end) :
    4 ≤ p.mulCount :=
  akn_ac_path_first_primitive_min_four_all_n (by decide) isAKnStart_ac00399 p hend

/-- Without multiplication moves (`countMuls suff = 0`), non-primitivity of at least one row is
invariant under inversions, conjugations, and swaps. -/
theorem zero_muls_preserves_exists_nonprim :
    ∀ (suff : List ColoredStep) (r : Relators 2),
      countMuls suff = 0 →
      (∃ k : Fin 2, ¬ IsPrimitive (r k)) →
      ∃ k : Fin 2, ¬ IsPrimitive (runWordSteps suff r k)
  | [], r, _, hnp => hnp
  | s :: rest, r, hm0, ⟨k, hk⟩ => by
      have hs_nomul : s.isMul = false := by
        cases hs : s.isMul
        · rfl
        · simp [countMuls, hs] at hm0
      have hrest0 : countMuls rest = 0 := by
        simpa [countMuls, hs_nomul] using hm0
      apply zero_muls_preserves_exists_nonprim rest (applyWordStep s r) hrest0
      cases s with
      | mulRight _ _ => cases hs_nomul
      | mulLeft _ _ => cases hs_nomul
      | swap =>
          exact ⟨otherSlot k, by simp [applyWordStep, otherSlot_invol, hk]⟩
      | inv j =>
          rcases Decidable.eq_or_ne k j with rfl | hne
          · refine ⟨k, ?_⟩
            rw [applyWordStep, upd_self]
            intro hp
            exact hk (by simpa using isPrimitive_inv hp)
          · refine ⟨k, ?_⟩
            rw [eq_otherSlot_of_ne hne.symm, applyWordStep, upd_other]
            rw [← eq_otherSlot_of_ne hne.symm]
            exact hk
      | conj j w =>
          rcases Decidable.eq_or_ne k j with rfl | hne
          · refine ⟨k, ?_⟩
            rw [applyWordStep, upd_self]
            intro hp
            exact hk (by simpa [mul_assoc] using isPrimitive_conj (c := w⁻¹) hp)
          · refine ⟨k, ?_⟩
            rw [eq_otherSlot_of_ne hne.symm, applyWordStep, upd_other]
            rw [← eq_otherSlot_of_ne hne.symm]
            exact hk

theorem both_rows_primitive_standard :
    ∀ k : Fin 2, IsPrimitive (AC.standard 2 k) := by
  intro k
  fin_cases k
  · exact ⟨MulEquiv.refl (Word 2), rfl⟩
  · exact ⟨autSwapXY, by simp [autSwapXY_gx]; rfl⟩

/-- **Unconditional Five-Multiplication Lower Bound to Any Presentation With Two Primitive Rows (`∀ n ≥ 3`):**
Reaching any presentation `r_end` where **both** rows are primitive requires at least `4`
multiplications to create the first primitive row plus at least `1` additional multiplication to
convert the remaining non-primitive row, hence **`5 ≤ countMuls steps`**. -/
theorem akn_both_primitive_min_five_mults_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (steps : List ColoredStep)
    (hboth : ∀ k : Fin 2, IsPrimitive (runWordSteps steps r₀ k)) :
    5 ≤ countMuls steps := by
  obtain ⟨_, pref, suff, _, _, hsplit, _, _, hnp_pref, _, hm4_pref, _, _⟩ :=
    akn_first_primitive_min_four_mults_all_n hn hstart steps ⟨0, hboth 0⟩
  have hsuff_pos : 1 ≤ countMuls suff := by
    by_contra h0
    have hsuff0 : countMuls suff = 0 := by omega
    obtain ⟨k, hk_not⟩ :=
      zero_muls_preserves_exists_nonprim suff (runWordSteps pref r₀) hsuff0 hnp_pref
    rw [← runWordSteps_append pref suff r₀, ← hsplit] at hk_not
    exact hk_not (hboth k)
  rw [hsplit, countMuls_append]
  omega

/-- **Unconditional Five-Multiplication Trivialization Lower Bound (`∀ n ≥ 3`):**
Every official `ACPath` from any `AK(n)` starting presentation (`n ≥ 3`) to `AC.standard 2`
(`(x, y)`) uses **at least `5` `Step.mulRight` moves** (`5 ≤ p.mulCount`). -/
theorem akn_trivialization_min_five_mults_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (p : ACPath r₀ (AC.standard 2)) :
    5 ≤ p.mulCount := by
  have hboth : ∀ k : Fin 2, IsPrimitive (runWordSteps p.toColoredSteps r₀ k) := by
    rw [p.run_toColoredSteps]
    exact both_rows_primitive_standard
  have hm5 := akn_both_primitive_min_five_mults_all_n hn hstart p.toColoredSteps hboth
  rwa [p.countMuls_toColoredSteps] at hm5

theorem akn_ac_reachable_min_five_mults_all_n {n : ℕ} (hn : 3 ≤ n)
    {r₀ : Relators 2} (hstart : IsAKnStart n r₀)
    (hreach : AC.Reachable r₀ (AC.standard 2)) :
    ∃ p : ACPath r₀ (AC.standard 2), 5 ≤ p.mulCount := by
  obtain ⟨p⟩ := ACPath.nonempty_of_reachable hreach
  exact ⟨p, akn_trivialization_min_five_mults_all_n hn hstart p⟩

/-- Direct `AK(3)` specialization: every official `ACPath` trivializing `ac00399Start`
to `AC.standard 2` requires **at least `5` multiplication moves** (`5 ≤ p.mulCount`). -/
theorem ac00399_trivialization_min_five_mults
    (p : ACPath ac00399Start (AC.standard 2)) :
    5 ≤ p.mulCount :=
  akn_trivialization_min_five_mults_all_n (by decide) isAKnStart_ac00399 p

-- ============================================================================
-- Section 3: `k₀ = 1` Parity Classification & `AK(3)` Generator Sign Rigidity
-- ============================================================================

theorem rCount_mod_two_eq_rSignedSum_mod_two (E : ColoredExpr) :
    ((rCount E : ℤ) - rSignedSum E) % 2 = 0 := by
  induction E with
  | nil => simp [rCount, rSignedSum]
  | cons f fs ih =>
      rcases h : f.isT
      · have hr : rCount (f :: fs) = 1 + rCount fs := by simp [rCount, h, Nat.add_comm]
        rw [hr, rSignedSum, if_neg (by simp [h]), Nat.cast_add, Nat.cast_one]
        cases f.pos <;> simp only [signInt, if_true, Bool.false_eq_true, if_false] <;> omega
      · have hr : rCount (f :: fs) = rCount fs := by simp [rCount, h]
        rw [hr, rSignedSum, if_pos h, zero_add]
        exact ih

theorem rSignedSum_unit_of_rCount_one {E : ColoredExpr} (h1 : rCount E = 1) :
    rSignedSum E = 1 ∨ rSignedSum E = -1 := by
  have habs := abs_rSignedSum_le_rCount E
  have hpar := rCount_mod_two_eq_rSignedSum_mod_two E
  rw [h1] at habs hpar
  have hbounds := abs_le.mp habs
  omega

private theorem expSum_rConj_local (bR : Bool) (a : Word 2) :
    expSum 0 (rConj bR a) = signInt bR ∧ expSum 1 (rConj bR a) = -signInt bR := by
  unfold rConj
  cases bR <;> simp [zpowBool, signInt, expSum_mul, expSum_inv, expSum_relAK]

private theorem expSum_sConj_local (i : Fin 2) (S₀ : Word 2) (bS : Bool) (d : Word 2) :
    expSum i (sConj S₀ bS d) = signInt bS * expSum i S₀ := by
  unfold sConj
  cases bS <;> simp [zpowBool, signInt, expSum_mul, expSum_inv]

private theorem expSum_of_isConj_local (i : Fin 2) {u v : Word 2} (h : IsConj u v) :
    expSum i u = expSum i v := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp [expSum_mul, expSum_inv]

/-- **`k₀ = 1` `Type13` Parity Theorem (`∀ n : ℕ`):**
Whenever `S₀ = evalColored n E_S0` has `tCount E_S0 = 1` and `rCount E_S0 = 1`, every `Type13 S₀ w`
word (`1 R + 3 S₀`) has **even** effective `R`-weight `expSum 0 w + n * (expSum 0 w + expSum 1 w)`
in `{-4, -2, 0, 2, 4}` (and in `{-2, 0, 2}` whenever `|expSum 0 w + expSum 1 w| = 1`), ruling out
all odd-`r` candidates such as `(n + 1, -(n + 2))` (`(4, -5)` at `n = 3`) by pure parity. -/
theorem k0_one_type13_r_even (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hr1 : rCount E_S0 = 1)
    {w : Word 2} (hw : Type13 S₀ w) :
    (expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)) % 2 = 0 ∧
    |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| ≤ 4 ∧
    (|expSum 0 w + expSum 1 w| = 1 →
      expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w) = 0 ∨
      expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w) = 2 ∨
      expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w) = -2) := by
  obtain ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ := hw
  have hexp_S0 := expSum_evalColored n E_S0
  rw [hS0] at hexp_S0
  have hα := rSignedSum_unit_of_rCount_one hr1
  have hσ : tSignedSum E_S0 = 1 ∨ tSignedSum E_S0 = -1 := by
    have hlen : (tSigns E_S0).length = 1 := by rw [tSigns_length, ht1]
    rcases hts : tSigns E_S0 with _ | ⟨b₀, _ | _⟩
    · rw [hts] at hlen; cases hlen
    · rw [tSignedSum_eq_signsSum, hts]; cases b₀ <;> simp [signsSum, signInt]
    · rw [hts] at hlen; simp at hlen
  let s : ℤ := signInt b₁ + signInt b₂ + signInt b₃
  have hs_vals : s = 3 ∨ s = 1 ∨ s = -1 ∨ s = -3 := by
    dsimp [s]; cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]
  let W := rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃
  have hw01 : expSum 0 W + expSum 1 W = -(s * tSignedSum E_S0) := by
    dsimp [W]
    simp only [expSum_mul, (expSum_rConj_local bR a).1, (expSum_rConj_local bR a).2,
      expSum_sConj_local, hexp_S0.1, hexp_S0.2]
    dsimp [s]; ring
  have hkey : expSum 0 W + (n : ℤ) * (expSum 0 W + expSum 1 W) =
      signInt bR + s * rSignedSum E_S0 := by
    have hw0 : expSum 0 W =
        signInt bR + s * (rSignedSum E_S0 + (n : ℤ) * tSignedSum E_S0) := by
      dsimp [W]
      simp only [expSum_mul, (expSum_rConj_local bR a).1, expSum_sConj_local, hexp_S0.1]
      dsimp [s]; ring
    rw [hw01, hw0]; ring
  change (expSum 0 W + (n : ℤ) * (expSum 0 W + expSum 1 W)) % 2 = 0 ∧
    |expSum 0 W + (n : ℤ) * (expSum 0 W + expSum 1 W)| ≤ 4 ∧
    (|expSum 0 W + expSum 1 W| = 1 → _)
  rw [hkey, hw01]
  have hbR_vals : signInt bR = 1 ∨ signInt bR = -1 := by cases bR <;> simp [signInt]
  refine ⟨?_, ?_, ?_⟩
  · rcases hbR_vals with hb1 | hb1 <;> rcases hs_vals with hs1 | hs1 | hs1 | hs1 <;>
      rcases hα with hα1 | hα1 <;> (rw [hb1, hs1, hα1]; decide)
  · rcases hbR_vals with hb1 | hb1 <;> rcases hs_vals with hs1 | hs1 | hs1 | hs1 <;>
      rcases hα with hα1 | hα1 <;> (rw [hb1, hs1, hα1]; norm_num)
  · intro habs1
    rw [abs_neg] at habs1
    rcases hbR_vals with hb1 | hb1 <;> rcases hs_vals with hs1 | hs1 | hs1 | hs1 <;>
      rcases hα with hα1 | hα1 <;> rcases hσ with hσ1 | hσ1 <;>
      first
      | (exfalso; rw [hs1, hσ1] at habs1; norm_num at habs1; done)
      | (rw [hb1, hs1, hα1]; omega)

/-- **`AK(3)` (`n = 3`) `k₀ = 1` Generator Exclusion & Sign-Locking Theorem:**
Suppose `S₀ = evalColored 3 E_S0` has `tCount E_S0 = 1` and `rCount E_S0 = 1`:
1. No `Type13 S₀ w` word is conjugate in `Word 2` to `gx`, `gx⁻¹`, `gy`, or `gy⁻¹`.
2. No `Type23 S₀ w` word is conjugate in `Word 2` to `gx` or `gx⁻¹`.
3. Every `Type23 S₀ w` word `w = rConj bR₁ a₁ * rConj bR₂ a₂ * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃`
   conjugate to `gy` (`y`) uniquely locks **`bR₁ = true`**, **`bR₂ = true`**,
   **`(signInt b₁ + signInt b₂ + signInt b₃) * tSignedSum E_S0 = -1`**, and
   **`rSignedSum E_S0 = -tSignedSum E_S0`** (canonical factor count `5 R + 3 T = 8`). -/
theorem ak3_k0_one_generator_sign_rigidity
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 3 E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hr1 : rCount E_S0 = 1) :
    (∀ w : Word 2, Type13 S₀ w →
      ¬ IsConj w gx ∧ ¬ IsConj w gx⁻¹ ∧ ¬ IsConj w gy ∧ ¬ IsConj w gy⁻¹) ∧
    (∀ w : Word 2, Type23 S₀ w → ¬ IsConj w gx ∧ ¬ IsConj w gx⁻¹) ∧
    (∀ (bR₁ bR₂ b₁ b₂ b₃ : Bool) (a₁ a₂ d₁ d₂ d₃ : Word 2),
      IsConj (rConj bR₁ a₁ * rConj bR₂ a₂ *
        sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) gy →
      bR₁ = true ∧ bR₂ = true ∧
      (signInt b₁ + signInt b₂ + signInt b₃) * tSignedSum E_S0 = -1 ∧
      rSignedSum E_S0 = -tSignedSum E_S0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w hw13
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hc
      have h := (three_T_factor_separation_gx (by decide) hS0 ht1 (Or.inl hw13) (Or.inl hc)).1
      omega
    · intro hc
      have h := (three_T_factor_separation_gx (by decide) hS0 ht1 (Or.inl hw13) (Or.inr hc)).1
      omega
    · intro hc
      have he0 : expSum 0 w = 0 := by rw [expSum_of_isConj_local 0 hc]; simp [gy, expSum_of]
      have he1 : expSum 1 w = 1 := by rw [expSum_of_isConj_local 1 hc]; simp [gy, expSum_of]
      have hpar := (k0_one_type13_r_even 3 hS0 ht1 hr1 hw13).1
      rw [he0, he1] at hpar; norm_num at hpar
    · intro hc
      have he0 : expSum 0 w = 0 := by rw [expSum_of_isConj_local 0 hc]; simp [gy, expSum_inv, expSum_of]
      have he1 : expSum 1 w = -1 := by rw [expSum_of_isConj_local 1 hc]; simp [gy, expSum_inv, expSum_of]
      have hpar := (k0_one_type13_r_even 3 hS0 ht1 hr1 hw13).1
      rw [he0, he1] at hpar; norm_num at hpar
  · intro w hw23
    refine ⟨?_, ?_⟩
    · intro hc
      have h := (three_T_factor_separation_gx (by decide) hS0 ht1 (Or.inr hw23) (Or.inl hc)).1
      omega
    · intro hc
      have h := (three_T_factor_separation_gx (by decide) hS0 ht1 (Or.inr hw23) (Or.inr hc)).1
      omega
  · intro bR₁ bR₂ b₁ b₂ b₃ a₁ a₂ d₁ d₂ d₃ hc
    let W := rConj bR₁ a₁ * rConj bR₂ a₂ * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃
    have he0 : expSum 0 W = 0 := by rw [expSum_of_isConj_local 0 hc]; simp [gy, expSum_of]
    have he1 : expSum 1 W = 1 := by rw [expSum_of_isConj_local 1 hc]; simp [gy, expSum_of]
    have hexp_S0 := expSum_evalColored 3 E_S0
    rw [hS0] at hexp_S0
    have hα := rSignedSum_unit_of_rCount_one hr1
    have hσ : tSignedSum E_S0 = 1 ∨ tSignedSum E_S0 = -1 := by
      have hlen : (tSigns E_S0).length = 1 := by rw [tSigns_length, ht1]
      rcases hts : tSigns E_S0 with _ | ⟨b₀, _ | _⟩
      · rw [hts] at hlen; cases hlen
      · rw [tSignedSum_eq_signsSum, hts]; cases b₀ <;> simp [signsSum, signInt]
      · rw [hts] at hlen; simp at hlen
    let s : ℤ := signInt b₁ + signInt b₂ + signInt b₃
    have hs_vals : s = 3 ∨ s = 1 ∨ s = -1 ∨ s = -3 := by
      dsimp [s]; cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]
    have hw01 : expSum 0 W + expSum 1 W = -(s * tSignedSum E_S0) := by
      dsimp [W]
      simp only [expSum_mul, (expSum_rConj_local bR₁ a₁).1, (expSum_rConj_local bR₁ a₁).2,
        (expSum_rConj_local bR₂ a₂).1, (expSum_rConj_local bR₂ a₂).2,
        expSum_sConj_local, hexp_S0.1, hexp_S0.2]
      dsimp [s]; ring
    have hkey : expSum 0 W + 3 * (expSum 0 W + expSum 1 W) =
        signInt bR₁ + signInt bR₂ + s * rSignedSum E_S0 := by
      have hw0 : expSum 0 W =
          signInt bR₁ + signInt bR₂ + s * (rSignedSum E_S0 + 3 * tSignedSum E_S0) := by
        dsimp [W]
        simp only [expSum_mul, (expSum_rConj_local bR₁ a₁).1, (expSum_rConj_local bR₂ a₂).1,
          expSum_sConj_local, hexp_S0.1]
        dsimp [s]; ring
      rw [hw01, hw0]; ring
    rw [he0, he1] at hw01 hkey
    have hprod : s * tSignedSum E_S0 = -1 := by linarith
    cases bR₁ <;> cases bR₂ <;> simp only [signInt, if_true, Bool.false_eq_true, if_false] at hkey
    all_goals
      rcases hσ with hσ1 | hσ1 <;> rcases hα with hα1 | hα1 <;>
        rcases hs_vals with hs1 | hs1 | hs1 | hs1 <;>
        first
        | (exfalso; rw [hσ1, hs1] at hprod; rw [hs1, hα1] at hkey; omega)
        | exact ⟨rfl, rfl, hprod, by omega⟩

end AKnThreeTDualObstruction
