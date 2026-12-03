import AKnTwoTAllN

/-! Three-factor certificates and the cost of a shared one-factor word. -/

namespace AKnThreeTAnalysis

open AC Bluepug
open AKOneT hiding Word
open RelativeQuadratic (IsPrimitive isPrimitive_inv isPrimitive_conj)
open TheoremBAllN
open AKnTwoTAllN

-- ============================================================================
-- Section 1: Closed-Form All-`n` Three-`T` Certificates for `y` and `x`
-- ============================================================================

/-- Prefix of `k` descending `Y`-power conjugates of `relAK`:
`Y^k R y^k · Y^(k-1) R y^(k-1) ⋯ Y R y`. -/
def rPrefixY : ℕ → ColoredExpr
  | 0 => []
  | k + 1 => [⟨false, true, (gy⁻¹) ^ (k + 1)⟩] ++ rPrefixY k

theorem tCount_rPrefixY (k : ℕ) : tCount (rPrefixY k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rPrefixY, tCount_append, ih]; rfl

theorem rCount_rPrefixY (k : ℕ) : rCount (rPrefixY k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [rPrefixY, rCount_append, ih]
      have h1 : rCount [⟨false, true, (gy⁻¹) ^ (k + 1)⟩] = 1 := rfl
      rw [h1]; omega

/-- Closed-form telescope of `rPrefixY (j + 1)` in the free group `Word 2`. -/
theorem evalColored_rPrefixY_succ (n j : ℕ) :
    evalColored n (rPrefixY (j + 1)) =
      (gy⁻¹) ^ (j + 2) * gx⁻¹ * gy⁻¹ * gx ^ (j + 1) * gy * gx * gy := by
  induction j with
  | zero =>
      simp only [rPrefixY, List.append_nil, evalColored, mul_one, evalFactor, baseRelator,
        Bool.false_eq_true, if_false, if_true, relAK]
      group
  | succ j ih =>
      have hstep : rPrefixY (j + 2) = [⟨false, true, (gy⁻¹) ^ (j + 2)⟩] ++ rPrefixY (j + 1) := rfl
      rw [hstep, evalColored_append, ih]
      simp only [evalColored, mul_one, evalFactor, baseRelator,
        Bool.false_eq_true, if_false, if_true, relAK]
      rw [pow_succ (gy⁻¹) (j + 2), pow_succ gx (j + 1)]
      group

/-- Four-factor tail (`1 R + 3 T`) using `T_{(n)} = (gx^n)⁻¹ * TnWord n * gx^n = Y^(n+1) x^n`. -/
def threeTTail (n : ℕ) : ColoredExpr :=
  let cT : Word 2 := (gx ^ n)⁻¹
  [⟨true, false, gy⁻¹ * gx⁻¹ * gy⁻¹ * gx * cT⟩,
   ⟨true, true, gy⁻¹ * gx⁻¹ * gy⁻¹ * gx * gy * cT⟩,
   ⟨false, true, 1⟩,
   ⟨true, false, cT⟩]

theorem tCount_threeTTail (n : ℕ) : tCount (threeTTail n) = 3 := rfl
theorem rCount_threeTTail (n : ℕ) : rCount (threeTTail n) = 1 := rfl

theorem evalColored_threeTTail_succ (k : ℕ) :
    evalColored (k + 1) (threeTTail (k + 1)) =
      gy⁻¹ * gx⁻¹ * gy⁻¹ * (gx⁻¹) ^ k * gy * gx * gy ^ (k + 2) := by
  unfold threeTTail
  simp only [evalColored, mul_one, evalFactor, baseRelator,
    Bool.false_eq_true, if_false, if_true, TnWord, relAK]
  rw [pow_succ gx k, pow_succ (gy⁻¹) (k + 1)]
  group

/-- **All-`n` Three-`T` Certificate for `gy` (`y`):**
Uses `n` copies of `relAK` and `3` copies of `(TnWord n)^±1` (`n ≥ 1`).
At `n = 3`, this gives a six-factor identity for the AK(3) presentation. -/
def certY (n : ℕ) : ColoredExpr :=
  rPrefixY (n - 1) ++ threeTTail n

theorem three_T_certY_exact_all_n {n : ℕ} (hn : 1 ≤ n) :
    evalColored n (certY n) = gy ∧
    tCount (certY n) = 3 ∧
    rCount (certY n) = n := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold certY
    simp only [Nat.add_sub_cancel]
    rw [evalColored_append, evalColored_threeTTail_succ k]
    cases k with
    | zero =>
        simp only [rPrefixY, evalColored, one_mul, pow_zero]
        group
    | succ j =>
        rw [evalColored_rPrefixY_succ (j + 2) j]
        rw [pow_succ gy (j + 2)]
        group
  · unfold certY
    rw [tCount_append, tCount_rPrefixY, tCount_threeTTail]
  · unfold certY
    rw [rCount_append, rCount_rPrefixY, rCount_threeTTail]
    omega

/-- Exact identity `Δ * (y * relAK) * Δ⁻¹ = x` in `Word 2` (`Δ = x y x`). -/
theorem delta_conj_gy_mul_relAK :
    deltaWord * (gy * relAK) * deltaWord⁻¹ = gx := by
  unfold deltaWord relAK
  group

/-- **All-`n` Three-`T` Certificate for `gx` (`x`):**
Uses `n + 1` copies of `relAK` and `3` copies of `(TnWord n)^±1` (`n ≥ 1`).
At `n = 3`, this gives a **7-factor (`4 R + 3 T = x`)** free-group certificate for `AK(3)`. -/
def certX (n : ℕ) : ColoredExpr :=
  conjColored deltaWord (certY n ++ [⟨false, true, 1⟩])

theorem three_T_certX_exact_all_n {n : ℕ} (hn : 1 ≤ n) :
    evalColored n (certX n) = gx ∧
    tCount (certX n) = 3 ∧
    rCount (certX n) = n + 1 := by
  obtain ⟨hy_eval, hy_t, hy_r⟩ := three_T_certY_exact_all_n hn
  refine ⟨?_, ?_, ?_⟩
  · unfold certX
    rw [evalColored_conj, evalColored_append, hy_eval]
    have hR : evalColored n [⟨false, true, (1 : Word 2)⟩] = relAK := by
      simp [evalColored, evalFactor, baseRelator]
    rw [hR]
    exact delta_conj_gy_mul_relAK
  · unfold certX
    rw [tCount_conj, tCount_append, hy_t]
    rfl
  · unfold certX
    rw [rCount_conj, rCount_append, hy_r]
    rfl

/-- The two three-T identities survive every homomorphic image, in particular
every quotient in which the braid relator dies. -/
theorem no_pure_B3_three_T_obstruction {H : Type*} [Group H] (φ : Word 2 →* H)
    {n : ℕ} (hn : 1 ≤ n) :
    φ (evalColored n (certY n)) = φ gy ∧ φ (evalColored n (certX n)) = φ gx :=
  ⟨congrArg φ (three_T_certY_exact_all_n hn).1, congrArg φ (three_T_certX_exact_all_n hn).1⟩

/-- Concrete `AK(3)` specialization (`6` factors for `y`, `7` factors for `x`). -/
theorem ak3_six_and_seven_factor_basis_certificates :
    (evalColored 3 (certY 3) = gy ∧ tCount (certY 3) = 3 ∧ rCount (certY 3) = 3) ∧
    (evalColored 3 (certX 3) = gx ∧ tCount (certX 3) = 3 ∧ rCount (certX 3) = 4) :=
  ⟨three_T_certY_exact_all_n (by decide), three_T_certX_exact_all_n (by decide)⟩

-- ============================================================================
-- Section 2: Simultaneous `(tCount, rCount)` Pareto Optimality (`∀ n ≥ 2`)
-- ============================================================================

theorem abs_rSignedSum_le_rCount (E : ColoredExpr) :
    |rSignedSum E| ≤ (rCount E : ℤ) := by
  induction E with
  | nil => simp [rSignedSum, rCount]
  | cons f fs ih =>
      rcases h : f.isT
      · have hr : rCount (f :: fs) = 1 + rCount fs := by simp [rCount, h, Nat.add_comm]
        rw [rSignedSum, if_neg (by simp [h]), hr, Nat.cast_add, Nat.cast_one]
        have hs : |signInt f.pos| = 1 := by cases f.pos <;> simp [signInt]
        have htri := abs_add_le (signInt f.pos) (rSignedSum fs)
        linarith
      · have hr : rCount (f :: fs) = rCount fs := by simp [rCount, h]
        rw [rSignedSum, if_pos h, zero_add, hr]
        exact ih

theorem tCount_mod_two_eq_tSignedSum_mod_two (E : ColoredExpr) :
    ((tCount E : ℤ) - tSignedSum E) % 2 = 0 := by
  induction E with
  | nil => simp [tCount, tSignedSum]
  | cons f fs ih =>
      rcases h : f.isT
      · have ht : tCount (f :: fs) = tCount fs := by simp [tCount, h]
        rw [ht, tSignedSum, if_neg (by simp [h]), zero_add]
        exact ih
      · have ht : tCount (f :: fs) = 1 + tCount fs := by simp [tCount, h, Nat.add_comm]
        rw [ht, tSignedSum, if_pos h, Nat.cast_add, Nat.cast_one]
        cases f.pos <;> simp only [signInt, if_true, Bool.false_eq_true, if_false] <;> omega

private theorem expSum_of_isConj (i : Fin 2) {u v : Word 2} (h : IsConj u v) :
    expSum i u = expSum i v := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  simp [expSum_mul, expSum_inv]

/-- **Pareto Optimality of `certY n` (`(3, n)`) and `certX n` (`(3, n + 1)`) for All `n ≥ 2`:**
Any colored expression `E` over `AK(n)` (`n ≥ 2`) whose value is conjugate to `gy^±1` (resp. `gx^±1`)
must use **at least `3` `T`-factors** (`3 ≤ tCount E`), and whenever `|tSignedSum E| = 1` (in
particular whenever `tCount E = 3` and `tSignedSum E = ±1`), must use **at least `n` `R`-factors**
for `gy^±1` and **at least `n + 1` `R`-factors** for `gx^±1` (and even when `|tSignedSum E| = 3` at
`tCount E = 3`, requires `3 * n ≥ n` and `3 * n - 1 ≥ n + 1` `R`-factors!). -/
theorem pareto_optimality_certY {n : ℕ} (hn : 2 ≤ n) (E : ColoredExpr)
    (hconj : IsConj (evalColored n E) gy ∨ IsConj (evalColored n E) gy⁻¹) :
    3 ≤ tCount E ∧ (tCount E = 3 → n ≤ rCount E) := by
  have hprim : IsPrimitive (evalColored n E) := by
    rcases hconj with hc | hc
    · obtain ⟨c, hg⟩ := isConj_iff.mp hc
      have hgy : IsPrimitive gy := ⟨autSwapXY, by simp [autSwapXY_gx]⟩
      have heq : evalColored n E = c⁻¹ * gy * (c⁻¹)⁻¹ := by rw [← hg]; group
      rw [heq]; exact isPrimitive_conj hgy
    · obtain ⟨c, hg⟩ := isConj_iff.mp hc
      have hgy : IsPrimitive gy⁻¹ := isPrimitive_inv ⟨autSwapXY, by simp [autSwapXY_gx]⟩
      have heq : evalColored n E = c⁻¹ * gy⁻¹ * (c⁻¹)⁻¹ := by rw [← hg]; group
      rw [heq]; exact isPrimitive_conj hgy
  have hexp := expSum_evalColored n E
  have hpar := tCount_mod_two_eq_tSignedSum_mod_two E
  have hr_abs := abs_rSignedSum_le_rCount E
  rcases hconj with hc | hc
  · have he0 : expSum 0 (evalColored n E) = 0 := by rw [expSum_of_isConj 0 hc]; simp [gy, expSum_of]
    have he1 : expSum 1 (evalColored n E) = 1 := by rw [expSum_of_isConj 1 hc]; simp [gy, expSum_of]
    have hts : tSignedSum E = -1 := by linarith [hexp.1, hexp.2]
    have hrs : rSignedSum E = (n : ℤ) := by rw [hts] at hexp; linarith [hexp.1]
    have ht_ne0 : tCount E ≠ 0 := fun h0 => theoremB0 n _ E hprim rfl h0
    have ht_ne1 : tCount E ≠ 1 := fun h1 => theoremB1 hn _ E hprim rfl h1
    have ht_ne2 : tCount E ≠ 2 := by
      intro h2; rw [h2, hts] at hpar; norm_num at hpar
    refine ⟨by omega, fun _ => ?_⟩
    have hle : (n : ℤ) ≤ (rCount E : ℤ) := by rw [hrs] at hr_abs; linarith [le_abs_self (n : ℤ)]
    exact_mod_cast hle
  · have he0 : expSum 0 (evalColored n E) = 0 := by
      rw [expSum_of_isConj 0 hc]; simp [gy, expSum_inv, expSum_of]
    have he1 : expSum 1 (evalColored n E) = -1 := by
      rw [expSum_of_isConj 1 hc]; simp [gy, expSum_inv, expSum_of]
    have hts : tSignedSum E = 1 := by linarith [hexp.1, hexp.2]
    have hrs : rSignedSum E = -(n : ℤ) := by rw [hts] at hexp; linarith [hexp.1]
    have ht_ne0 : tCount E ≠ 0 := fun h0 => theoremB0 n _ E hprim rfl h0
    have ht_ne1 : tCount E ≠ 1 := fun h1 => theoremB1 hn _ E hprim rfl h1
    have ht_ne2 : tCount E ≠ 2 := by
      intro h2; rw [h2, hts] at hpar; norm_num at hpar
    refine ⟨by omega, fun _ => ?_⟩
    have hle : (n : ℤ) ≤ (rCount E : ℤ) := by
      rw [hrs, abs_neg] at hr_abs; linarith [le_abs_self (n : ℤ)]
    exact_mod_cast hle

theorem pareto_optimality_certX {n : ℕ} (hn : 2 ≤ n) (E : ColoredExpr)
    (hconj : IsConj (evalColored n E) gx ∨ IsConj (evalColored n E) gx⁻¹) :
    3 ≤ tCount E ∧ (tCount E = 3 → n + 1 ≤ rCount E) := by
  have hprim : IsPrimitive (evalColored n E) := by
    rcases hconj with hc | hc
    · obtain ⟨c, hg⟩ := isConj_iff.mp hc
      have hgx : IsPrimitive gx := ⟨MulEquiv.refl (Word 2), rfl⟩
      have heq : evalColored n E = c⁻¹ * gx * (c⁻¹)⁻¹ := by rw [← hg]; group
      rw [heq]; exact isPrimitive_conj hgx
    · obtain ⟨c, hg⟩ := isConj_iff.mp hc
      have hgx : IsPrimitive gx⁻¹ := isPrimitive_inv ⟨MulEquiv.refl (Word 2), rfl⟩
      have heq : evalColored n E = c⁻¹ * gx⁻¹ * (c⁻¹)⁻¹ := by rw [← hg]; group
      rw [heq]; exact isPrimitive_conj hgx
  have hexp := expSum_evalColored n E
  have hpar := tCount_mod_two_eq_tSignedSum_mod_two E
  have hr_abs := abs_rSignedSum_le_rCount E
  rcases hconj with hc | hc
  · have he0 : expSum 0 (evalColored n E) = 1 := by rw [expSum_of_isConj 0 hc]; simp [gx, expSum_of]
    have he1 : expSum 1 (evalColored n E) = 0 := by rw [expSum_of_isConj 1 hc]; simp [gx, expSum_of]
    have hts : tSignedSum E = -1 := by linarith [hexp.1, hexp.2]
    have hrs : rSignedSum E = (n : ℤ) + 1 := by rw [hts] at hexp; linarith [hexp.1]
    have ht_ne0 : tCount E ≠ 0 := fun h0 => theoremB0 n _ E hprim rfl h0
    have ht_ne1 : tCount E ≠ 1 := fun h1 => theoremB1 hn _ E hprim rfl h1
    have ht_ne2 : tCount E ≠ 2 := by
      intro h2; rw [h2, hts] at hpar; norm_num at hpar
    refine ⟨by omega, fun _ => ?_⟩
    have hle : (n : ℤ) + 1 ≤ (rCount E : ℤ) := by
      rw [hrs] at hr_abs; linarith [le_abs_self ((n : ℤ) + 1)]
    exact_mod_cast hle
  · have he0 : expSum 0 (evalColored n E) = -1 := by
      rw [expSum_of_isConj 0 hc]; simp [gx, expSum_inv, expSum_of]
    have he1 : expSum 1 (evalColored n E) = 0 := by
      rw [expSum_of_isConj 1 hc]; simp [gx, expSum_inv, expSum_of]
    have hts : tSignedSum E = 1 := by linarith [hexp.1, hexp.2]
    have hrs : rSignedSum E = -((n : ℤ) + 1) := by rw [hts] at hexp; linarith [hexp.1]
    have ht_ne0 : tCount E ≠ 0 := fun h0 => theoremB0 n _ E hprim rfl h0
    have ht_ne1 : tCount E ≠ 1 := fun h1 => theoremB1 hn _ E hprim rfl h1
    have ht_ne2 : tCount E ≠ 2 := by
      intro h2; rw [h2, hts] at hpar; norm_num at hpar
    refine ⟨by omega, fun _ => ?_⟩
    have hle : (n : ℤ) + 1 ≤ (rCount E : ℤ) := by
      rw [hrs, abs_neg] at hr_abs; linarith [le_abs_self ((n : ℤ) + 1)]
    exact_mod_cast hle

-- ============================================================================
-- Section 3: Abelian bounds for the shared word in Type13 and Type23 (`∀ n ≥ 3`)
-- ============================================================================

private theorem expSum_rConj (bR : Bool) (a : Word 2) :
    expSum 0 (rConj bR a) = signInt bR ∧ expSum 1 (rConj bR a) = -signInt bR := by
  unfold rConj
  cases bR <;> simp [zpowBool, signInt, expSum_mul, expSum_inv, expSum_relAK]

private theorem expSum_sConj (i : Fin 2) (S₀ : Word 2) (bS : Bool) (d : Word 2) :
    expSum i (sConj S₀ bS d) = signInt bS * expSum i S₀ := by
  unfold sConj
  cases bS <;> simp [zpowBool, signInt, expSum_mul, expSum_inv]

private theorem tSignedSum_unit_of_tCount_one {E : ColoredExpr} (h1 : tCount E = 1) :
    tSignedSum E = 1 ∨ tSignedSum E = -1 := by
  have hlen : (tSigns E).length = 1 := by rw [tSigns_length, h1]
  rcases hts : tSigns E with _ | ⟨b₀, _ | ⟨b₁, _⟩⟩
  · rw [hts] at hlen; cases hlen
  · rw [tSignedSum_eq_signsSum, hts]
    cases b₀ <;> simp [signsSum, signInt]
  · rw [hts] at hlen; simp at hlen

/-- Exact abelianization constraint on any `Type13 S₀ w` word (`1 R + 3 S₀`). -/
theorem type13_abelian_bound (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : Type13 S₀ w) :
    (|expSum 0 w + expSum 1 w| = 1 →
      |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| ≤ (rCount E_S0 : ℤ) + 1) ∧
    (rCount E_S0 = 0 →
      (expSum 0 w + expSum 1 w = 1 ∨ expSum 0 w + expSum 1 w = -1 ∨
        expSum 0 w + expSum 1 w = 3 ∨ expSum 0 w + expSum 1 w = -3) ∧
      |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| = 1) := by
  obtain ⟨bR, b₁, b₂, b₃, a, d₁, d₂, d₃, rfl⟩ := hw
  have hexp_S0 := expSum_evalColored n E_S0
  rw [hS0] at hexp_S0
  have hσ_unit := tSignedSum_unit_of_tCount_one h1
  have hr_abs := abs_rSignedSum_le_rCount E_S0
  let s : ℤ := signInt b₁ + signInt b₂ + signInt b₃
  have hs_vals : s = 3 ∨ s = 1 ∨ s = -1 ∨ s = -3 := by
    dsimp [s]; cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]
  have hw0 : expSum 0 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
      signInt bR + s * (rSignedSum E_S0 + (n : ℤ) * tSignedSum E_S0) := by
    simp only [expSum_mul, (expSum_rConj bR a).1, expSum_sConj, hexp_S0.1]
    dsimp [s]; ring
  have hw01 :
      expSum 0 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) +
        expSum 1 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) =
      -(s * tSignedSum E_S0) := by
    simp only [expSum_mul, (expSum_rConj bR a).1, (expSum_rConj bR a).2,
      expSum_sConj, hexp_S0.1, hexp_S0.2]
    dsimp [s]; ring
  have hkey :
      expSum 0 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) +
        (n : ℤ) * (expSum 0 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃) +
          expSum 1 (rConj bR a * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃)) =
      signInt bR + s * rSignedSum E_S0 := by
    rw [hw01, hw0]; ring
  constructor
  · intro habs1
    rw [hkey]
    rw [hw01, abs_neg] at habs1
    have hs_abs1 : |s| = 1 := by
      rcases hσ_unit with hσ | hσ <;> rw [hσ] at habs1 <;> simpa using habs1
    have hs_r : |s * rSignedSum E_S0| = |rSignedSum E_S0| := by
      rw [abs_mul, hs_abs1, one_mul]
    have hbR_abs : |signInt bR| = 1 := by cases bR <;> simp [signInt]
    have htri := abs_add_le (signInt bR) (s * rSignedSum E_S0)
    linarith
  · intro hk0
    have hr0 : rSignedSum E_S0 = 0 := by
      rw [hk0] at hr_abs
      exact abs_nonpos_iff.mp hr_abs
    refine ⟨?_, ?_⟩
    · rw [hw01]
      rcases hσ_unit with hσ | hσ <;> rcases hs_vals with hs | hs | hs | hs <;>
        (rw [hσ, hs]; omega)
    · rw [hkey, hr0, mul_zero, add_zero]
      cases bR <;> simp [signInt]

/-- Exact abelianization constraint on any `Type23 S₀ w` word (`2 R + 3 S₀`). -/
theorem type23_abelian_bound (n : ℕ) {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hw : Type23 S₀ w) :
    (|expSum 0 w + expSum 1 w| = 1 →
      |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| ≤ (rCount E_S0 : ℤ) + 2) ∧
    (rCount E_S0 = 0 →
      (expSum 0 w + expSum 1 w = 1 ∨ expSum 0 w + expSum 1 w = -1 ∨
        expSum 0 w + expSum 1 w = 3 ∨ expSum 0 w + expSum 1 w = -3) ∧
      (|expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| = 0 ∨
        |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| = 2)) := by
  obtain ⟨bR₁, bR₂, b₁, b₂, b₃, a₁, a₂, d₁, d₂, d₃, rfl⟩ := hw
  have hexp_S0 := expSum_evalColored n E_S0
  rw [hS0] at hexp_S0
  have hσ_unit := tSignedSum_unit_of_tCount_one h1
  have hr_abs := abs_rSignedSum_le_rCount E_S0
  let s : ℤ := signInt b₁ + signInt b₂ + signInt b₃
  have hs_vals : s = 3 ∨ s = 1 ∨ s = -1 ∨ s = -3 := by
    dsimp [s]; cases b₁ <;> cases b₂ <;> cases b₃ <;> simp [signInt]
  let W := rConj bR₁ a₁ * rConj bR₂ a₂ * sConj S₀ b₁ d₁ * sConj S₀ b₂ d₂ * sConj S₀ b₃ d₃
  have hw0 : expSum 0 W =
      signInt bR₁ + signInt bR₂ + s * (rSignedSum E_S0 + (n : ℤ) * tSignedSum E_S0) := by
    dsimp [W]
    simp only [expSum_mul, (expSum_rConj bR₁ a₁).1, (expSum_rConj bR₂ a₂).1,
      expSum_sConj, hexp_S0.1]
    dsimp [s]; ring
  have hw01 : expSum 0 W + expSum 1 W = -(s * tSignedSum E_S0) := by
    dsimp [W]
    simp only [expSum_mul, (expSum_rConj bR₁ a₁).1, (expSum_rConj bR₁ a₁).2,
      (expSum_rConj bR₂ a₂).1, (expSum_rConj bR₂ a₂).2,
      expSum_sConj, hexp_S0.1, hexp_S0.2]
    dsimp [s]; ring
  have hkey : expSum 0 W + (n : ℤ) * (expSum 0 W + expSum 1 W) =
      signInt bR₁ + signInt bR₂ + s * rSignedSum E_S0 := by
    rw [hw01, hw0]; ring
  constructor
  · intro habs1
    change |expSum 0 W + (n : ℤ) * (expSum 0 W + expSum 1 W)| ≤ (rCount E_S0 : ℤ) + 2
    rw [hkey]
    change |expSum 0 W + expSum 1 W| = 1 at habs1
    rw [hw01, abs_neg] at habs1
    have hs_abs1 : |s| = 1 := by
      rcases hσ_unit with hσ | hσ <;> rw [hσ] at habs1 <;> simpa using habs1
    have hs_r : |s * rSignedSum E_S0| = |rSignedSum E_S0| := by
      rw [abs_mul, hs_abs1, one_mul]
    have hbR_le2 : |signInt bR₁ + signInt bR₂| ≤ 2 := by
      cases bR₁ <;> cases bR₂ <;> simp [signInt]
    have htri := abs_add_le (signInt bR₁ + signInt bR₂) (s * rSignedSum E_S0)
    linarith
  · intro hk0
    have hr0 : rSignedSum E_S0 = 0 := by
      rw [hk0] at hr_abs
      exact abs_nonpos_iff.mp hr_abs
    refine ⟨?_, ?_⟩
    · change expSum 0 W + expSum 1 W = 1 ∨ _
      rw [hw01]
      rcases hσ_unit with hσ | hσ <;> rcases hs_vals with hs | hs | hs | hs <;>
        (rw [hσ, hs]; omega)
    · change |expSum 0 W + (n : ℤ) * (expSum 0 W + expSum 1 W)| = 0 ∨ _
      rw [hkey, hr0, mul_zero, add_zero]
      cases bR₁ <;> cases bR₂ <;> simp [signInt]

/-- For a generator target, the shared word requires at least n − 2 braid factors
for y and n − 1 for x. Expanding it gives a three-T expression with at least
3n − 4 or 3n − 1 braid factors, respectively. -/
theorem three_T_factor_separation_gy {n : ℕ} (hn : 3 ≤ n)
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hform : Type13 S₀ w ∨ Type23 S₀ w)
    (hconj : IsConj w gy ∨ IsConj w gy⁻¹) :
    n - 2 ≤ rCount E_S0 ∧
      ∃ E_w : ColoredExpr,
        evalColored n E_w = w ∧ tCount E_w = 3 ∧
        3 * n - 4 ≤ rCount E_w ∧ n < rCount E_w := by
  have habs_sum : |expSum 0 w + expSum 1 w| = 1 := by
    rcases hconj with hc | hc
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]; simp [gy, expSum_of]
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]; simp [gy, expSum_inv, expSum_of]
  have habs_lhs : |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| = (n : ℤ) := by
    rcases hconj with hc | hc
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]
      simp [gy, expSum_of, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]
      simp [gy, expSum_inv, expSum_of, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
  rcases hform with h13 | h23
  · have hb := (type13_abelian_bound n hS0 h1 h13).1 habs_sum
    rw [habs_lhs] at hb
    have hk0 : n - 1 ≤ rCount E_S0 := by omega
    obtain ⟨E_w, hEw_eval, hEw_t, hEw_r⟩ := type13_exists_colored n hS0 h1 h13
    exact ⟨by omega, E_w, hEw_eval, hEw_t, by omega, by omega⟩
  · have hb := (type23_abelian_bound n hS0 h1 h23).1 habs_sum
    rw [habs_lhs] at hb
    have hk0 : n - 2 ≤ rCount E_S0 := by omega
    obtain ⟨E_w, hEw_eval, hEw_t, hEw_r⟩ := type23_exists_colored n hS0 h1 h23
    exact ⟨hk0, E_w, hEw_eval, hEw_t, by omega, by omega⟩

theorem three_T_factor_separation_gx {n : ℕ} (hn : 3 ≤ n)
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1)
    {w : Word 2} (hform : Type13 S₀ w ∨ Type23 S₀ w)
    (hconj : IsConj w gx ∨ IsConj w gx⁻¹) :
    n - 1 ≤ rCount E_S0 ∧
      ∃ E_w : ColoredExpr,
        evalColored n E_w = w ∧ tCount E_w = 3 ∧
        3 * n - 1 ≤ rCount E_w ∧ n + 1 < rCount E_w := by
  have habs_sum : |expSum 0 w + expSum 1 w| = 1 := by
    rcases hconj with hc | hc
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]; simp [gx, expSum_of]
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]; simp [gx, expSum_inv, expSum_of]
  have habs_lhs : |expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w)| = (n : ℤ) + 1 := by
    rcases hconj with hc | hc
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]
      simp [gx, expSum_of]
      rw [abs_of_nonneg (by omega)]; omega
    · rw [expSum_of_isConj 0 hc, expSum_of_isConj 1 hc]
      simp [gx, expSum_inv, expSum_of]
      rw [abs_of_nonpos (by omega)]; omega
  rcases hform with h13 | h23
  · have hb := (type13_abelian_bound n hS0 h1 h13).1 habs_sum
    rw [habs_lhs] at hb
    have hk0 : n ≤ rCount E_S0 := by omega
    obtain ⟨E_w, hEw_eval, hEw_t, hEw_r⟩ := type13_exists_colored n hS0 h1 h13
    exact ⟨by omega, E_w, hEw_eval, hEw_t, by omega, by omega⟩
  · have hb := (type23_abelian_bound n hS0 h1 h23).1 habs_sum
    rw [habs_lhs] at hb
    have hk0 : n - 1 ≤ rCount E_S0 := by omega
    obtain ⟨E_w, hEw_eval, hEw_t, hEw_r⟩ := type23_exists_colored n hS0 h1 h23
    exact ⟨hk0, E_w, hEw_eval, hEw_t, by omega, by omega⟩

theorem three_T_k0_zero_excludes_generators {n : ℕ} (hn : 3 ≤ n)
    {S₀ : Word 2} {E_S0 : ColoredExpr}
    (hS0 : evalColored n E_S0 = S₀) (h1 : tCount E_S0 = 1) (hk0 : rCount E_S0 = 0)
    {w : Word 2} (hform : Type13 S₀ w ∨ Type23 S₀ w) :
    ¬ IsConj w gx ∧ ¬ IsConj w gx⁻¹ ∧ ¬ IsConj w gy ∧ ¬ IsConj w gy⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hc
    have h := (three_T_factor_separation_gx hn hS0 h1 hform (Or.inl hc)).1
    omega
  · intro hc
    have h := (three_T_factor_separation_gx hn hS0 h1 hform (Or.inr hc)).1
    omega
  · intro hc
    have h := (three_T_factor_separation_gy hn hS0 h1 hform (Or.inl hc)).1
    omega
  · intro hc
    have h := (three_T_factor_separation_gy hn hS0 h1 hform (Or.inr hc)).1
    omega

/-- At `k₀ = 0`, `(r_w = 0, |t_w| = 3)` (`expSum 0 w = ±3n, expSum 1 w = ∓(3n + 3)`) is divisible
by `3` in `ℤ²` and can **never** be primitive in `Word 2` for any `n : ℕ`. -/
theorem k0_zero_r0_t3_never_primitive (n : ℕ) {w : Word 2}
    (he01 : |expSum 0 w + expSum 1 w| = 3)
    (hr0 : expSum 0 w + (n : ℤ) * (expSum 0 w + expSum 1 w) = 0) :
    ¬ IsPrimitive w := by
  intro hprim
  obtain ⟨b, d, hbez⟩ := isPrimitive_bezout hprim
  have hsum : expSum 0 w + expSum 1 w = 3 ∨ expSum 0 w + expSum 1 w = -3 :=
    abs_eq (by norm_num) |>.mp he01
  rcases hsum with hs | hs
  · rw [hs] at hr0
    have hx : expSum 0 w = -3 * (n : ℤ) := by linarith
    have hy : expSum 1 w = 3 * (n : ℤ) + 3 := by linarith
    have hfac : (-3 * (n : ℤ)) * d - b * (3 * (n : ℤ) + 3) =
        3 * (-(n : ℤ) * d - b * ((n : ℤ) + 1)) := by ring
    rw [hx, hy, hfac] at hbez
    rcases hbez with h1 | h1 <;> omega
  · rw [hs] at hr0
    have hx : expSum 0 w = 3 * (n : ℤ) := by linarith
    have hy : expSum 1 w = -(3 * (n : ℤ) + 3) := by linarith
    have hfac : (3 * (n : ℤ)) * d - b * (-(3 * (n : ℤ) + 3)) =
        3 * ((n : ℤ) * d + b * ((n : ℤ) + 1)) := by ring
    rw [hx, hy, hfac] at hbez
    rcases hbez with h1 | h1 <;> omega

end AKnThreeTAnalysis
