import AKnThreeRAndW43Obstruction
import Dec01.AK4FourMulFiniteChecks

/-! AK4FiveMulLowerBound · Akbulut–Kirby presentations. -/

set_option maxHeartbeats 1600000

namespace AK4FiveMulLowerBound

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
open AKnC2C3CoatReductionAllN
open AKnThreeRTrichotomy
open Dec01.AK3FourMulFiniteChecks
open Dec01.AK4FourMulFiniteChecks
open AKnThreeRAndW43Obstruction

-- ============================================================================
-- Section 1: Unconditional Three-`T_4` Obstruction & `k₀ = 1` Elimination on `AK(4)`
-- ============================================================================

/-- **Unconditional Three-`T_4` Obstruction in `C₂ * C₃` (`AK(4)`, Zero Bridge Caps):**
For any three conjugates `F₁, F₂, F₃` of `(rhoC2C3 (TnWord 4))^±1` in `C₂ * C₃`,
`N := cycRedC2C3 (evalWord (F₁ * F₂ * F₃))` satisfies
`N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N`. -/
theorem three_T_c2c3_4_obstruction {F₁ F₂ F₃ : Equiv.Perm RedC2C3}
    (h1 : IsTConjC2C3 4 F₁) (h2 : IsTConjC2C3 4 F₂) (h3 : IsTConjC2C3 4 F₃) :
    let N := cycRedC2C3 (evalWord (F₁ * F₂ * F₃))
    N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N := by
  intro N
  rcases three_T_c2c3_coat_reduction (by decide) h1 h2 h3 with
    ⟨_, hbad⟩ | ⟨G₁, G₂, p₁, p₂, p₃, bs₁, bs₂, bs₃, E₁, E₂, E₃, hCoats, hr₁, hr₂, hr₃, hrot⟩
  · rcases hbad with hadj | hrun
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr hrun)
  · obtain ⟨V, W, U, C₁, C₂, hV, hW, hU, hCoatsC, hQ_map⟩ :=
      c2c3_short_core_eval_map (by decide) hCoats hr₁ hr₂ hr₃
    have hok := c2c3_4_master_spec hV hW hU hCoatsC
    dsimp only at hok hQ_map hrot
    have hsnd := okFinalC2C3_4_sound hok
    dsimp only at hsnd
    rw [hQ_map] at hsnd
    rw [isRotEqv_length hrot, cycAdjTT_of_isRotEqv hrot, cycRun3_of_isRotEqv hrot]
    exact hsnd

theorem three_T_c2c3_4_type_obstruction
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 4 E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    {w : Word 2} (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    let N := cycRedC2C3 (evalWord (rhoC2C3 w))
    N.length ≤ 1 ∨ 1 ≤ cycAdjTT N ∨ 1 ≤ cycRun3 N := by
  have hr1 : ∀ (bR : Bool) (a : Word 2), rhoC2C3 (rConj bR a) = 1 := by
    intro bR a; unfold rConj; cases bR <;> simp [zpowBool, map_mul, map_inv, rhoC2C3_relAK]
  rcases hform with ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ |
                    ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩
  · have hrho : rhoC2C3 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        rhoC2C3 (sConj S₀ b₁ d₁) * rhoC2C3 (sConj S₀ b₂ d₂) * rhoC2C3 (sConj S₀ b₃ d₃) := by
      simp [map_mul, hr1, mul_assoc]
    dsimp only; rw [hrho]
    exact three_T_c2c3_4_obstruction
      (sConj_tCount_one_isTConjC2C3 4 hS0 ht1 b₁ d₁)
      (sConj_tCount_one_isTConjC2C3 4 hS0 ht1 b₂ d₂)
      (sConj_tCount_one_isTConjC2C3 4 hS0 ht1 b₃ d₃)
  · have hrho : rhoC2C3 (rConj bR₁ a₁ * rConj bR₂ a₂ *
          sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        rhoC2C3 (sConj S₀ b₁ d₁) * rhoC2C3 (sConj S₀ b₂ d₂) * rhoC2C3 (sConj S₀ b₃ d₃) := by
      simp [map_mul, hr1, mul_assoc]
    dsimp only; rw [hrho]
    exact three_T_c2c3_4_obstruction
      (sConj_tCount_one_isTConjC2C3 4 hS0 ht1 b₁ d₁)
      (sConj_tCount_one_isTConjC2C3 4 hS0 ht1 b₂ d₂)
      (sConj_tCount_one_isTConjC2C3 4 hS0 ht1 b₃ d₃)

theorem not_type_ak4_of_okNeck4_false
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 4 E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    {w u : Word 2} {B : List Bool}
    (hB : B ≠ []) (hu : rhoC2C3 u = evalSyl (wordB B))
    (hok_f : okNeck4 B = false)
    (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    ¬ IsConj w u := by
  intro hc
  have hrot := cycRedC2C3_conj_wordB hB hu hc
  have hobs := three_T_c2c3_4_type_obstruction hS0 ht1 hform
  dsimp only at hobs
  rw [isRotEqv_length hrot, cycAdjTT_of_isRotEqv hrot, cycRun3_of_isRotEqv hrot] at hobs
  have hok_t : okNeck4 B = true := by
    unfold okNeck4
    simp only [Bool.or_eq_true, Nat.ble_eq]
    rcases hobs with h1 | h2 | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h3
  rw [hok_f] at hok_t; cases hok_t

private theorem ak4_okNeck4_checks :
    okNeck4 (bSlope1 1) = false ∧
    okNeck4 (bSlope1 2) = false ∧
    okNeck4 (bSlope1 3) = false ∧
    okNeck4 (bSlope1 4) = false ∧
    okNeck4 (bSlope1 5) = false ∧
    okNeck4 (bSlope1 6) = false ∧
    okNeck4 (bSlope1 7) = false ∧
    okNeck4 (bR2NegSucc 3 0) = false ∧
    okNeck4 bAb8_11 = false ∧
    okNeck4 (bR2NegSucc 4 0) = false ∧
    okNeck4 (bR1Neg 4 2) = false ∧
    okNeck4 (bR1Pos 4 2) = false ∧
    okNeck4 (bR2Pos 4 1) = false ∧
    okNeck4 (bR1Pos 5 2) = false ∧
    okNeck4 bAb17_20 = false := by
  decide

private theorem type_t_values_ak4 {S₀ w : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 4 E_S0 = S₀) (ht1 : tCount E_S0 = 1)
    (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    expSum 0 w + expSum 1 w = -1 ∨ expSum 0 w + expSum 1 w = 1 ∨
    expSum 0 w + expSum 1 w = -3 ∨ expSum 0 w + expSum 1 w = 3 := by
  have hexp_S0 := expSum_evalColored 4 E_S0
  rw [hS0] at hexp_S0
  have hσ : tSignedSum E_S0 = 1 ∨ tSignedSum E_S0 = -1 := by
    have hlen : (tSigns E_S0).length = 1 := by rw [tSigns_length, ht1]
    rcases hts : tSigns E_S0 with _ | ⟨b₀, _ | _⟩
    · rw [hts] at hlen; cases hlen
    · rw [tSignedSum_eq_signsSum, hts]; cases b₀ <;> simp [signsSum, signInt]
    · rw [hts] at hlen; simp at hlen
  have hr_sum : ∀ bR a, expSum 0 (rConj bR a) + expSum 1 (rConj bR a) = 0 := by
    intro bR a; unfold rConj; cases bR <;> simp [zpowBool, expSum_mul, expSum_inv, expSum_relAK]
  have hs_sum : ∀ bS d, expSum 0 (sConj S₀ bS d) + expSum 1 (sConj S₀ bS d) =
      -(signInt bS * tSignedSum E_S0) := by
    intro bS d; unfold sConj
    cases bS <;> (simp [zpowBool, signInt, expSum_mul, expSum_inv, hexp_S0.1, hexp_S0.2]; ring)
  rcases hform with ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ |
                    ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩
  · have htot : expSum 0 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) +
        expSum 1 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        -((signInt b₁ + signInt b₂ + signInt b₃) * tSignedSum E_S0) := by
      simp only [expSum_mul]
      linarith [hr_sum bR a, hs_sum b₁ d₁, hs_sum b₂ d₂, hs_sum b₃ d₃]
    rw [htot]
    rcases hσ with h1 | h1 <;> rw [h1] <;>
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]
  · have htot : expSum 0 (rConj bR₁ a₁ * rConj bR₂ a₂ *
          sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) +
        expSum 1 (rConj bR₁ a₁ * rConj bR₂ a₂ *
          sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
        -((signInt b₁ + signInt b₂ + signInt b₃) * tSignedSum E_S0) := by
      simp only [expSum_mul]
      linarith [hr_sum bR₁ a₁, hr_sum bR₂ a₂, hs_sum b₁ d₁, hs_sum b₂ d₂, hs_sum b₃ d₃]
    rw [htot]
    rcases hσ with h1 | h1 <;> rw [h1] <;>
      cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]

/-- **Unconditional Elimination of Both `W_{43}` (`Type13 S₀`) and `W_{53}` (`Type23 S₀`) at `k₀ = 1` on `AK(4)`:**
For any `S₀ = evalColored 4 E_S0` with `tCount E_S0 = 1` and `rCount E_S0 = 1` (across arbitrary
unbounded `F₂` bridges), no word `w` satisfying `Type13 S₀ w ∨ Type23 S₀ w` is primitive in `Word 2`. -/
theorem ak4_three_T_k0_one_impossible
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored 4 E_S0 = S₀) (ht1 : tCount E_S0 = 1) (hr1 : rCount E_S0 = 1)
    {w : Word 2} (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    ¬ IsPrimitive w := by
  have neg_sum_case : ∀ u : Word 2,
      (Type13 S₀ u ∨ Type23 S₀ u) → IsPrimitive u →
      (expSum 0 u + expSum 1 u = -1 ∨ expSum 0 u + expSum 1 u = -3) → False := by
    intro u hu hpu hsum
    have hchk := ak4_okNeck4_checks
    rcases hsum with hm1 | hm3
    · -- `t = 1` (`expSum 0 u + expSum 1 u = -1`): `|expSum 0 u - 4| ≤ 3`, so `expSum 0 u ∈ {1..7}`!
      have hr3 : |expSum 0 u + 4 * (expSum 0 u + expSum 1 u)| ≤ 3 := by
        rcases hu with h13 | h23
        · have h := (type13_abelian_bound 4 hS0 ht1 h13).1 (by rw [hm1]; norm_num)
          rw [hr1] at h; norm_num at h; omega
        · have h := (type23_abelian_bound 4 hS0 ht1 h23).1 (by rw [hm1]; norm_num)
          rw [hr1] at h; norm_num at h; omega
      have hb3 := abs_le.mp hr3
      rw [hm1] at hb3
      have hx_cases :
          expSum 0 u = 1 ∨ expSum 0 u = 2 ∨ expSum 0 u = 3 ∨ expSum 0 u = 4 ∨
          expSum 0 u = 5 ∨ expSum 0 u = 6 ∨ expSum 0 u = 7 := by omega
      rcases hx_cases with hx1 | hx2 | hx3 | hx4 | hx5 | hx6 | hx7
      · have hc : IsConj u (wSlope1 1) := by
          apply primitive_conj_of_expSum u (wSlope1 1) hpu (isPrimitive_wSlope1 1)
          · rw [hx1, (expSum_wSlope1 1).1]; rfl
          · rw [(expSum_wSlope1 1).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 1)
          hchk.1 hu hc
      · have hc : IsConj u (wSlope1 2) := by
          apply primitive_conj_of_expSum u (wSlope1 2) hpu (isPrimitive_wSlope1 2)
          · rw [hx2, (expSum_wSlope1 2).1]; rfl
          · rw [(expSum_wSlope1 2).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 2)
          hchk.2.1 hu hc
      · have hc : IsConj u (wSlope1 3) := by
          apply primitive_conj_of_expSum u (wSlope1 3) hpu (isPrimitive_wSlope1 3)
          · rw [hx3, (expSum_wSlope1 3).1]; rfl
          · rw [(expSum_wSlope1 3).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 3)
          hchk.2.2.1 hu hc
      · have hc : IsConj u (wSlope1 4) := by
          apply primitive_conj_of_expSum u (wSlope1 4) hpu (isPrimitive_wSlope1 4)
          · rw [hx4, (expSum_wSlope1 4).1]; rfl
          · rw [(expSum_wSlope1 4).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 4)
          hchk.2.2.2.1 hu hc
      · have hc : IsConj u (wSlope1 5) := by
          apply primitive_conj_of_expSum u (wSlope1 5) hpu (isPrimitive_wSlope1 5)
          · rw [hx5, (expSum_wSlope1 5).1]; rfl
          · rw [(expSum_wSlope1 5).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 5)
          hchk.2.2.2.2.1 hu hc
      · have hc : IsConj u (wSlope1 6) := by
          apply primitive_conj_of_expSum u (wSlope1 6) hpu (isPrimitive_wSlope1 6)
          · rw [hx6, (expSum_wSlope1 6).1]; rfl
          · rw [(expSum_wSlope1 6).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 6)
          hchk.2.2.2.2.2.1 hu hc
      · have hc : IsConj u (wSlope1 7) := by
          apply primitive_conj_of_expSum u (wSlope1 7) hpu (isPrimitive_wSlope1 7)
          · rw [hx7, (expSum_wSlope1 7).1]; rfl
          · rw [(expSum_wSlope1 7).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wSlope1_wordB 7)
          hchk.2.2.2.2.2.2.1 hu hc
    · -- `t = 3` (`expSum 0 u + expSum 1 u = -3`): `rCount Ec ≤ 5`, so `expSum 0 u ∈ {7..17}`!
      have hr5 : |expSum 0 u + 4 * (expSum 0 u + expSum 1 u)| ≤ 5 := by
        rcases hu with h13 | h23
        · obtain ⟨Ec, hEc_ev, _, hEc_r⟩ := ((splitRS_13_iff_type13 S₀ u).mpr h13).exists_colored 4 hS0 ht1
          have hrc4 : rCount Ec = 4 := by rw [hEc_r, hr1]
          have hexp_Ec := expSum_evalColored 4 Ec; rw [hEc_ev] at hexp_Ec
          have heq : expSum 0 u + 4 * (expSum 0 u + expSum 1 u) = rSignedSum Ec := by
            rw [hexp_Ec.1, hexp_Ec.2]; ring
          have ha := abs_rSignedSum_le_rCount Ec; rw [heq]; omega
        · obtain ⟨Ec, hEc_ev, _, hEc_r⟩ := ((splitRS_23_iff_type23 S₀ u).mpr h23).exists_colored 4 hS0 ht1
          have hrc5 : rCount Ec = 5 := by rw [hEc_r, hr1]
          have hexp_Ec := expSum_evalColored 4 Ec; rw [hEc_ev] at hexp_Ec
          have heq : expSum 0 u + 4 * (expSum 0 u + expSum 1 u) = rSignedSum Ec := by
            rw [hexp_Ec.1, hexp_Ec.2]; ring
          have ha := abs_rSignedSum_le_rCount Ec; rw [heq]; omega
      have hb5 := abs_le.mp hr5
      rw [hm3] at hb5
      obtain ⟨ca, cb, hbez⟩ := bezout_expSum_of_isPrimitive hpu
      have hx_cases :
          expSum 0 u = 7 ∨ expSum 0 u = 8 ∨ expSum 0 u = 9 ∨ expSum 0 u = 10 ∨
          expSum 0 u = 11 ∨ expSum 0 u = 12 ∨ expSum 0 u = 13 ∨ expSum 0 u = 14 ∨
          expSum 0 u = 15 ∨ expSum 0 u = 16 ∨ expSum 0 u = 17 := by omega
      rcases hx_cases with hx7 | hx8 | hx9 | hx10 | hx11 | hx12 | hx13 | hx14 | hx15 | hx16 | hx17
      · have hc : IsConj u (wR2NegSucc 3 0) := by
          apply primitive_conj_of_expSum u (wR2NegSucc 3 0) hpu (isPrimitive_wR2NegSucc (by decide) 0)
          · rw [hx7, (expSum_wR2NegSucc (n := 3) (by decide) 0).1]; norm_num
          · rw [(expSum_wR2NegSucc (n := 3) (by decide) 0).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wR2NegSucc_wordB 3 0)
          hchk.2.2.2.2.2.2.2.1 hu hc
      · have hc : IsConj u wAb8_11 := by
          apply primitive_conj_of_expSum u wAb8_11 hpu isPrimitive_wAb8_11
          · rw [hx8, expSum_wAb8_11.1]
          · rw [expSum_wAb8_11.2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) rhoC2C3_wAb8_11_wordB
          hchk.2.2.2.2.2.2.2.2.1 hu hc
      · have hy : expSum 1 u = -12 := by omega
        rw [hx9, hy] at hbez; omega
      · have hc : IsConj u (wR2NegSucc 4 0) := by
          apply primitive_conj_of_expSum u (wR2NegSucc 4 0) hpu (isPrimitive_wR2NegSucc (by decide) 0)
          · rw [hx10, (expSum_wR2NegSucc (n := 4) (by decide) 0).1]; norm_num
          · rw [(expSum_wR2NegSucc (n := 4) (by decide) 0).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wR2NegSucc_wordB 4 0)
          hchk.2.2.2.2.2.2.2.2.2.1 hu hc
      · have hc : IsConj u (wR1Neg 4 2) := by
          apply primitive_conj_of_expSum u (wR1Neg 4 2) hpu (isPrimitive_wR1Neg (by decide) 2)
          · rw [hx11, (expSum_wR1Neg (n := 4) (by decide) 2).1]; norm_num
          · rw [(expSum_wR1Neg (n := 4) (by decide) 2).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wR1Neg_wordB 4 2)
          hchk.2.2.2.2.2.2.2.2.2.2.1 hu hc
      · have hy : expSum 1 u = -15 := by omega
        rw [hx12, hy] at hbez; omega
      · have hc : IsConj u wAb13_16 := by
          apply primitive_conj_of_expSum u wAb13_16 hpu isPrimitive_wAb13_16
          · rw [hx13, expSum_wAb13_16.1]
          · rw [expSum_wAb13_16.2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wR1Pos_wordB 4 2)
          hchk.2.2.2.2.2.2.2.2.2.2.2.1 hu hc
      · have hc : IsConj u (wR2Pos 4 1) := by
          apply primitive_conj_of_expSum u (wR2Pos 4 1) hpu (isPrimitive_wR2Pos 4 1)
          · rw [hx14, (expSum_wR2Pos 4 1).1]; norm_num
          · rw [(expSum_wR2Pos 4 1).2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wR2Pos_wordB 4 1)
          hchk.2.2.2.2.2.2.2.2.2.2.2.2.1 hu hc
      · have hy : expSum 1 u = -18 := by omega
        rw [hx15, hy] at hbez; omega
      · have hc : IsConj u wAb16_19 := by
          apply primitive_conj_of_expSum u wAb16_19 hpu isPrimitive_wAb16_19
          · rw [hx16, expSum_wAb16_19.1]
          · rw [expSum_wAb16_19.2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) (rhoC2C3_wR1Pos_wordB 5 2)
          hchk.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hu hc
      · have hc : IsConj u wAb17_20 := by
          apply primitive_conj_of_expSum u wAb17_20 hpu isPrimitive_wAb17_20
          · rw [hx17, expSum_wAb17_20.1]
          · rw [expSum_wAb17_20.2]; omega
        exact not_type_ak4_of_okNeck4_false hS0 ht1 (by decide) rhoC2C3_wAb17_20_wordB
          hchk.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hu hc
  intro hpw
  have hform_inv : Type13 S₀ w⁻¹ ∨ Type23 S₀ w⁻¹ :=
    hform.elim (fun h13 => Or.inl h13.inv) (fun h23 => Or.inr h23.inv)
  rcases type_t_values_ak4 hS0 ht1 hform with hm1 | hp1 | hm3 | hp3
  · exact neg_sum_case w hform hpw (Or.inl hm1)
  · exact neg_sum_case w⁻¹ hform_inv (isPrimitive_inv hpw)
      (Or.inl (by rw [expSum_inv, expSum_inv]; omega))
  · exact neg_sum_case w hform hpw (Or.inr hm3)
  · exact neg_sum_case w⁻¹ hform_inv (isPrimitive_inv hpw)
      (Or.inr (by rw [expSum_inv, expSum_inv]; omega))

-- ============================================================================
-- Section 2: Complete Elimination of `m = 4` Templates & `≥ 5`/`≥ 6` Bounds on `AK(4)`
-- ============================================================================

/-- **Unconditional Elimination of All Four `m = 4` Templates `{W_{34}, W_{35}, W_{43}, W_{53}}` on `AK(4)`:**
1. No `Type34 (TnWord 4) w` (`3 R + 4 T_4`) or `Type35 (TnWord 4) w` (`3 R + 5 T_4`) word is primitive.
2. For any `S₀ = evalColored 4 E_S0` with `tCount E_S0 = 1, rCount E_S0 = 1`, no `Type13 S₀ w`
   (`4 R + 3 T_4`) or `Type23 S₀ w` (`5 R + 3 T_4`) word is primitive. -/
theorem ak4_four_mult_templates_all_impossible :
    (∀ w : Word 2, Type34 (TnWord 4) w → ¬ IsPrimitive w) ∧
    (∀ w : Word 2, Type35 (TnWord 4) w → ¬ IsPrimitive w) ∧
    (∀ {S₀ : Word 2} {E_S0 : ColoredExpr},
      evalColored 4 E_S0 = S₀ → tCount E_S0 = 1 → rCount E_S0 = 1 →
      ∀ w : Word 2, (Type13 S₀ w ∨ Type23 S₀ w) → ¬ IsPrimitive w) := by
  let E_T : ColoredExpr := [⟨true, true, 1⟩]
  have hET_eval : evalColored 4 E_T = TnWord 4 := by
    simp [E_T, evalColored, evalFactor, baseRelator]
  have hET_r : rCount E_T = 0 := rfl
  refine ⟨?_, ?_, fun hS0 ht1 hr1 _ hform => ak4_three_T_k0_one_impossible hS0 ht1 hr1 hform⟩
  · intro w hw hp
    obtain ⟨Ec, hEc_ev, _, hEc_r⟩ := hw.exists_colored 4 hET_eval rfl
    rw [hET_r] at hEc_r
    exact rCount_le_three_never_primitive_ak4 Ec (by omega) (by rwa [hEc_ev])
  · intro w hw hp
    obtain ⟨Ec, hEc_ev, _, hEc_r⟩ := hw.exists_colored 4 hET_eval rfl
    rw [hET_r] at hEc_r
    exact rCount_le_three_never_primitive_ak4 Ec (by omega) (by rwa [hEc_ev])

private theorem rCount_add_tCount_eq_len_ak4 :
    ∀ E : ColoredExpr, rCount E + tCount E = E.length
  | [] => rfl
  | f :: fs => by
      have ih := rCount_add_tCount_eq_len_ak4 fs
      rcases h : f.isT <;>
        simp only [rCount, tCount, List.filter, h, Bool.not_false, Bool.not_true,
          List.length_cons] at ih ⊢ <;>
        omega

private theorem countMuls_append_ak4 (L₁ L₂ : List ColoredStep) :
    countMuls (L₁ ++ L₂) = countMuls L₁ + countMuls L₂ := by
  induction L₁ with
  | nil => simp [countMuls]
  | cons x xs ih => simp [countMuls, ih, Nat.add_assoc]

private theorem runWordSteps_append_ak4 (L₁ L₂ : List ColoredStep) (r : Relators 2) :
    runWordSteps (L₁ ++ L₂) r = runWordSteps L₂ (runWordSteps L₁ r) := by
  induction L₁ generalizing r with
  | nil => rfl
  | cons s xs ih => exact ih (applyWordStep s r)

private theorem prePrimInv5_ak4_prim_consequences {muls : ℕ}
    {r : Relators 2} {E : Fin 2 → ColoredExpr}
    (heval : ∀ k, evalColored 4 (E k) = r k)
    (hinv : PrePrimInv5 4 muls r E)
    {j : Fin 2} (hj : IsPrimitive (r j)) :
    4 ≤ rCount (E j) ∧
    3 ≤ tCount (E j) ∧
    8 ≤ rCount (E j) + tCount (E j) ∧
    5 ≤ muls ∧
    (tCount (E j) = 3 → 7 ≤ rCount (E j)) := by
  have hr4 : 4 ≤ rCount (E j) := by
    by_contra hlt
    exact rCount_le_three_never_primitive_ak4 (E j) (by omega) (by rwa [heval j])
  obtain ⟨_, ht3, _, hm4, _, hm4_cls⟩ :=
    prePrimInv5_prim_consequences (n := 4) (by decide) heval hinv hj
  have hm5 : 5 ≤ muls := by
    by_contra hlt5
    have h4 : muls = 4 := by omega
    obtain ⟨hno34, hno35, hno1⟩ := ak4_four_mult_templates_all_impossible
    rcases hm4_cls h4 with ⟨_, h34⟩ | ⟨_, h35⟩ | ⟨_, _, _, hS0_ev, ht1, hr1, _, hform⟩
    · exact hno34 _ h34 hj
    · exact hno35 _ h35 hj
    · exact hno1 hS0_ev ht1 hr1 _ hform hj
  cases hinv with
  | phase0 i _ _ ht0 ht1 _ _ _ =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · omega
      · rw [eq_otherSlot_of_ne hne.symm] at ht3; omega
  | phase1 _ _ _ _ _ _ _ _ _ ht_i _ _ ht_o _ =>
      rcases Decidable.eq_or_ne j ‹Fin 2› with rfl | hne
      · omega
      · rw [eq_otherSlot_of_ne hne.symm] at ht3; omega
  | phase2 i _ _ _ _ _ _ _ _ ht_i _ _ ht_o =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · omega
      · rw [eq_otherSlot_of_ne hne.symm] at ht3; omega
  | phase3 i S₀ E_S0 _ hS0_eval hS0_t1 _ _ h_pair ht_i hOther_not_prim =>
      rcases Decidable.eq_or_ne j i with rfl | hne
      · have hk0_ge2 : 2 ≤ rCount E_S0 := by
          rcases hrc_c : rCount E_S0 with _ | ⟨_ | k'⟩
          · exfalso
            rcases h_pair with ⟨_, hr_eq, _⟩ | ⟨_, hr_eq, _⟩ <;> omega
          · exfalso
            have hform : Type13 S₀ (r j) ∨ Type23 S₀ (r j) := by
              rcases h_pair with ⟨h13, _, _⟩ | ⟨h23, _, _⟩
              · exact Or.inl ((splitRS_13_iff_type13 S₀ (r j)).mp h13)
              · exact Or.inr ((splitRS_23_iff_type23 S₀ (r j)).mp h23)
            exact ak4_three_T_k0_one_impossible hS0_eval hS0_t1 hrc_c hform hj
          · omega
        have hr7 : 7 ≤ rCount (E j) := by
          rcases h_pair with ⟨_, hr_eq, _⟩ | ⟨_, hr_eq, _⟩ <;> omega
        exact ⟨hr4, ht3, by omega, hm5, fun _ => hr7⟩
      · exfalso
        rw [eq_otherSlot_of_ne hne.symm] at hj
        exact hOther_not_prim hj
  | phase4 i _ _ _ _ _ ht_i _ hOther_guard _ =>
      have ht4 : 4 ≤ tCount (E j) := by
        rcases Decidable.eq_or_ne j i with rfl | hne
        · exact ht_i
        · rw [eq_otherSlot_of_ne hne.symm] at hj ⊢
          by_contra hlt
          exact hOther_guard (Nat.lt_of_not_le hlt) hj
      exact ⟨hr4, ht3, by omega, hm5, fun h3 => by omega⟩

private theorem prePrimInv5_ak4_until_first_primitive {muls : ℕ}
    (steps : List ColoredStep)
    (r : Relators 2) (E : Fin 2 → ColoredExpr)
    (heval : ∀ k, evalColored 4 (E k) = r k)
    (hinv : PrePrimInv5 4 muls r E)
    (h_one_nonprim : ∃ k : Fin 2, ¬ IsPrimitive (r k))
    (hend : HasPrimitiveRow (runWordSteps steps r)) :
    ∃ (pref suff : List ColoredStep) (j : Fin 2),
      steps = pref ++ suff ∧
      IsPrimitive (runWordSteps pref r j) ∧
      (∃ k : Fin 2, ¬ IsPrimitive (runWordSteps pref r k)) ∧
      4 ≤ rCount (runExprSteps pref E j) ∧
      3 ≤ tCount (runExprSteps pref E j) ∧
      8 ≤ rCount (runExprSteps pref E j) + tCount (runExprSteps pref E j) ∧
      5 ≤ countMuls pref + muls ∧
      (tCount (runExprSteps pref E j) = 3 → 7 ≤ rCount (runExprSteps pref E j)) := by
  classical
  by_cases hnow : HasPrimitiveRow r
  · obtain ⟨j, hj⟩ := hnow
    obtain ⟨hr4, ht3, hsum8, hm5, ht3_r7⟩ := prePrimInv5_ak4_prim_consequences heval hinv hj
    exact ⟨[], steps, j, rfl, hj, h_one_nonprim, hr4, ht3, hsum8,
      by simpa [countMuls] using hm5, ht3_r7⟩
  · cases steps with
    | nil => exfalso; exact hnow hend
    | cons s rest =>
        have hstep_inv := prePrimInv5_step heval hnow hinv s
        have hstep_eval := evalColored_applyExprStep 4 s r E heval
        have hstep_nonprim := applyWordStep_preserves_one_nonprim hnow s
        obtain ⟨pref, suff, j, heq, hj, hnp, hr4, ht3, hsum8, hm5, ht3_r7⟩ :=
          prePrimInv5_ak4_until_first_primitive rest (applyWordStep s r) (applyExprStep s E)
            hstep_eval hstep_inv hstep_nonprim hend
        have hcm : countMuls (s :: pref) + muls =
            countMuls pref + ((if s.isMul then 1 else 0) + muls) := by
          simp [countMuls]; omega
        exact ⟨s :: pref, suff, j, by rw [heq]; rfl, hj, hnp, hr4, ht3, hsum8,
          by rw [hcm]; exact hm5, ht3_r7⟩

/-- **Unconditional `AK(4)` Five-Multiplication & Eight-Factor First-Primitive Lower Bound:**
Along **every** `(M1)/(M2)/(M3)` derivation (`ColoredStep`) from any `AK(4)` starting presentation
reaching a primitive row:
1. The prefix `pref` to the first primitive row uses **at least `5` multiplication steps**
   (`5 ≤ countMuls pref`), hence `5 ≤ countMuls steps` overall.
2. At `pref`, the other row is still non-primitive (`∃ k, ¬ IsPrimitive (runWordSteps pref r₀ k)`).
3. The tracked colored expression `E_first := runExprSteps pref E₀ j` of the first primitive row
   satisfies **`4 ≤ rCount E_first`**, **`3 ≤ tCount E_first`**, **`8 ≤ rCount E_first + tCount E_first`**
   (`8 ≤ E_first.length`), and whenever `tCount E_first = 3`, **`7 ≤ rCount E_first`**. -/
theorem ak4_first_primitive_min_five_mults
    {r₀ : Relators 2} (hstart : IsAKnStart 4 r₀)
    (steps : List ColoredStep)
    (hend : HasPrimitiveRow (runWordSteps steps r₀)) :
    ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
      (∀ k, evalColored 4 (E₀ k) = r₀ k) ∧
      steps = pref ++ suff ∧
      evalColored 4 (runExprSteps pref E₀ j) = runWordSteps pref r₀ j ∧
      IsPrimitive (runWordSteps pref r₀ j) ∧
      (∃ k : Fin 2, ¬ IsPrimitive (runWordSteps pref r₀ k)) ∧
      4 ≤ rCount (runExprSteps pref E₀ j) ∧
      3 ≤ tCount (runExprSteps pref E₀ j) ∧
      8 ≤ rCount (runExprSteps pref E₀ j) + tCount (runExprSteps pref E₀ j) ∧
      8 ≤ (runExprSteps pref E₀ j).length ∧
      5 ≤ countMuls pref ∧
      5 ≤ countMuls steps ∧
      (tCount (runExprSteps pref E₀ j) = 3 → 7 ≤ rCount (runExprSteps pref E₀ j)) := by
  obtain ⟨E₀, heval₀, hinv₀⟩ := isAKnStart_exists_phase0_five 4 hstart
  have hno₀ := not_hasPrimitiveRow_aknStart (by decide) hstart
  have hnp₀ : ∃ k : Fin 2, ¬ IsPrimitive (r₀ k) := ⟨0, fun h0 => hno₀ ⟨0, h0⟩⟩
  obtain ⟨pref, suff, j, hsplit, hj, hnp, hr4, ht3, hsum8, hm5, ht3_r7⟩ :=
    prePrimInv5_ak4_until_first_primitive steps r₀ E₀ heval₀ hinv₀ hnp₀ hend
  have hlen8 : 8 ≤ (runExprSteps pref E₀ j).length := by
    rw [← rCount_add_tCount_eq_len_ak4]; exact hsum8
  have hm_pref : 5 ≤ countMuls pref := by omega
  have hm_all : 5 ≤ countMuls steps := by
    rw [hsplit, countMuls_append_ak4]; omega
  exact ⟨E₀, pref, suff, j, heval₀, hsplit,
    evalColored_runExprSteps 4 pref r₀ E₀ heval₀ j,
    hj, hnp, hr4, ht3, hsum8, hlen8, hm_pref, hm_all, ht3_r7⟩

/-- **Official `ACPath` Five-Multiplication Lower Bound to First Primitive on `AK(4)`:**
Every official `ACPath` from any `AK(4)` start to any presentation containing a primitive row uses
**at least `5` `Step.mulRight` moves** (`5 ≤ p.mulCount`), and its first primitive relator has
tracked factor count **`8 ≤ rCount + tCount`**. -/
theorem ak4_ac_path_first_primitive_min_five
    {r₀ r_end : Relators 2} (hstart : IsAKnStart 4 r₀)
    (p : ACPath r₀ r_end) (hend : HasPrimitiveRow r_end) :
    5 ≤ p.mulCount ∧
      ∃ (E₀ : Fin 2 → ColoredExpr) (pref suff : List ColoredStep) (j : Fin 2),
        p.toColoredSteps = pref ++ suff ∧
        evalColored 4 (runExprSteps pref E₀ j) = runWordSteps pref r₀ j ∧
        IsPrimitive (runWordSteps pref r₀ j) ∧
        4 ≤ rCount (runExprSteps pref E₀ j) ∧
        3 ≤ tCount (runExprSteps pref E₀ j) ∧
        8 ≤ rCount (runExprSteps pref E₀ j) + tCount (runExprSteps pref E₀ j) ∧
        5 ≤ countMuls pref := by
  have hend' : HasPrimitiveRow (runWordSteps p.toColoredSteps r₀) := by
    rwa [p.run_toColoredSteps]
  obtain ⟨E₀, pref, suff, j, _, hsplit, hev, hj, _, hr4, ht3, hsum8, _, hm_pref, hm_all, _⟩ :=
    ak4_first_primitive_min_five_mults hstart p.toColoredSteps hend'
  rw [p.countMuls_toColoredSteps] at hm_all
  exact ⟨hm_all, E₀, pref, suff, j, hsplit, hev, hj, hr4, ht3, hsum8, hm_pref⟩

/-- **Unconditional `AK(4)` Six-Multiplication Lower Bound to Any Pair of Primitive Rows:**
Reaching any presentation `r_end` where **both** rows are primitive from `IsAKnStart 4 r₀` requires
at least `5` multiplications to create the first primitive row plus at least `1` additional
multiplication to convert the remaining non-primitive row, hence **`6 ≤ countMuls steps`**. -/
theorem ak4_both_primitive_min_six_mults
    {r₀ : Relators 2} (hstart : IsAKnStart 4 r₀)
    (steps : List ColoredStep)
    (hboth : ∀ k : Fin 2, IsPrimitive (runWordSteps steps r₀ k)) :
    6 ≤ countMuls steps := by
  obtain ⟨_, pref, suff, _, _, hsplit, _, _, hnp_pref, _, _, _, _, hm5_pref, _, _⟩ :=
    ak4_first_primitive_min_five_mults hstart steps ⟨0, hboth 0⟩
  have hsuff_pos : 1 ≤ countMuls suff := by
    by_contra h0
    have hsuff0 : countMuls suff = 0 := by omega
    obtain ⟨k, hk_not⟩ :=
      zero_muls_preserves_exists_nonprim suff (runWordSteps pref r₀) hsuff0 hnp_pref
    rw [← runWordSteps_append_ak4 pref suff r₀, ← hsplit] at hk_not
    exact hk_not (hboth k)
  rw [hsplit, countMuls_append_ak4]
  omega

/-- **Unconditional `AK(4)` Six-Multiplication Trivialization Lower Bound:**
Every official `ACPath` from any `AK(4)` starting presentation (in particular `aknCanonicalStart 4`)
to `AC.standard 2` (`(x, y)`) uses **at least `6` `Step.mulRight` moves** (`6 ≤ p.mulCount`). -/
theorem ak4_trivialization_min_six_mults
    {r₀ : Relators 2} (hstart : IsAKnStart 4 r₀)
    (p : ACPath r₀ (AC.standard 2)) :
    6 ≤ p.mulCount := by
  have hboth : ∀ k : Fin 2, IsPrimitive (runWordSteps p.toColoredSteps r₀ k) := by
    rw [p.run_toColoredSteps]
    exact both_rows_primitive_standard
  have hm6 := ak4_both_primitive_min_six_mults hstart p.toColoredSteps hboth
  rwa [p.countMuls_toColoredSteps] at hm6

theorem ak4_canonical_trivialization_min_six_mults
    (p : ACPath (aknCanonicalStart 4) (AC.standard 2)) :
    6 ≤ p.mulCount :=
  ak4_trivialization_min_six_mults (isAKnStart_canonical 4) p

theorem ak4_ac_reachable_min_six_mults
    {r₀ : Relators 2} (hstart : IsAKnStart 4 r₀)
    (hreach : AC.Reachable r₀ (AC.standard 2)) :
    ∃ p : ACPath r₀ (AC.standard 2), 6 ≤ p.mulCount := by
  obtain ⟨p⟩ := ACPath.nonempty_of_reachable hreach
  exact ⟨p, ak4_trivialization_min_six_mults hstart p⟩

end AK4FiveMulLowerBound
