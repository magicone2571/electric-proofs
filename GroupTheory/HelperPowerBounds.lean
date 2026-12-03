import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move-count recurrences for erasing a power with a fixed number of helpers. -/
namespace HelperPowerBounds

def cConst : ℕ → ℕ
  | 0 => 1
  | h + 1 => 5 * cConst h + 8

theorem cConst_closed_form (h : ℕ) : cConst h = 3 * 5 ^ h - 2 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [cConst, ih]
    have hge : 2 ≤ 3 * 5 ^ h := by
      have : 1 ≤ 5 ^ h := Nat.one_le_pow h 5 (by decide)
      omega
    have hexp : 5 ^ (h + 1) = 5 * 5 ^ h := by ring
    omega

/-- Cost bound for shifting a power with the given number of helper rows. -/
def fRec : ℕ → ℕ → ℕ
  | 0, N => N
  | _ + 1, 0 => 0
  | h + 1, N =>
    ((List.range (N - 1)).map (fun k =>
      let m := k + 1
      let q := N / m
      let r := N % m
      2 * fRec h m + 2 * q + fRec h q + fRec h r + 4)).foldl min N

/-- Cost bound for the prepared power-erasure tail, including cleanup. -/
def tRec (h N : ℕ) : ℕ :=
  if N = 0 then 8
  else
    ((List.range N).map (fun k =>
      let m := k + 1
      let q := N / m
      let r := N % m
      2 * fRec (h - 1) m + 2 * q + fRec (h - 1) q + fRec (h - 1) r + 9)).foldl min (N + 8)

private theorem foldl_min_le_init (init : ℕ) (xs : List ℕ) : xs.foldl min init ≤ init := by
  induction xs generalizing init with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (ih (min init x)) (Nat.min_le_left init x)

private theorem foldl_min_le_of_mem (init : ℕ) {xs : List ℕ} {y : ℕ} (hy : y ∈ xs) :
    xs.foldl min init ≤ y := by
  induction xs generalizing init with
  | nil => cases hy
  | cons x xs ih =>
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact le_trans (foldl_min_le_init (min init y) xs) (Nat.min_le_right init y)
    · exact ih (min init x) hy'

private theorem le_foldl_min_iff {B init : ℕ} {xs : List ℕ} :
    B ≤ xs.foldl min init ↔ B ≤ init ∧ ∀ x ∈ xs, B ≤ x := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.le_min, List.mem_cons, forall_eq_or_imp]
    tauto

theorem fRec_zero_right (h : ℕ) : fRec h 0 = 0 := by
  cases h <;> rfl

theorem fRec_le_self (h N : ℕ) : fRec h N ≤ N := by
  cases h with
  | zero => exact le_rfl
  | succ h =>
    cases N with
    | zero => exact le_rfl
    | succ n => exact foldl_min_le_init (n + 1) _

theorem fRec_step_le (h N m : ℕ) (hm1 : 1 ≤ m) (hmN : m < N) :
    fRec (h + 1) N ≤ 2 * fRec h m + 2 * (N / m) + fRec h (N / m) + fRec h (N % m) + 4 := by
  rcases N with _ | n
  · omega
  · have hdef : fRec (h + 1) (n + 1) =
        ((List.range n).map (fun k =>
          2 * fRec h (k + 1) + 2 * ((n + 1) / (k + 1)) + fRec h ((n + 1) / (k + 1)) + fRec h ((n + 1) % (k + 1)) + 4)).foldl min (n + 1) := rfl
    rw [hdef]
    apply foldl_min_le_of_mem
    rw [List.mem_map]
    refine ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
    have hm_sub : m - 1 + 1 = m := by omega
    rw [hm_sub]

theorem tRec_step_le (h N m : ℕ) (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    tRec h N ≤ 2 * fRec (h - 1) m + 2 * (N / m) + fRec (h - 1) (N / m) + fRec (h - 1) (N % m) + 9 := by
  unfold tRec
  rw [if_neg (by omega)]
  apply foldl_min_le_of_mem
  rw [List.mem_map]
  refine ⟨m - 1, List.mem_range.mpr (by omega), ?_⟩
  have hm_sub : m - 1 + 1 = m := by omega
  dsimp only
  rw [hm_sub]

/-- Cleanup adds at most eight moves to the power-shift cost. -/
theorem tRec_le_fRec_add_eight {h : ℕ} (hh : 1 ≤ h) (N : ℕ) :
    tRec h N ≤ fRec h N + 8 := by
  rcases Nat.exists_eq_add_of_le hh with ⟨h', rfl⟩
  have hh1 : 1 + h' - 1 = h' := by omega
  by_cases hN0 : N = 0
  · subst hN0; simp [tRec, fRec_zero_right]
  · have hN1 : 1 ≤ N := by omega
    have hfold : ∀ (init : ℕ) (L : List ℕ), L.foldl min init = init ∨ ∃ y ∈ L, L.foldl min init = y := by
      intro init L; induction L generalizing init with
      | nil => left; rfl
      | cons y L ih =>
        rcases ih (min init y) with hmin | ⟨z, hz, heq⟩
        · by_cases hiy : init ≤ y
          · left; rw [List.foldl_cons, hmin, Nat.min_eq_left hiy]
          · right; refine ⟨y, by simp, ?_⟩; rw [List.foldl_cons, hmin, Nat.min_eq_right (by omega)]
        · right; exact ⟨z, by simp [hz], heq⟩
    have hexists : fRec (1 + h') N = N ∨
        ∃ k ∈ List.range (N - 1),
          fRec (1 + h') N = 2 * fRec h' (k + 1) + 2 * (N / (k + 1)) + fRec h' (N / (k + 1)) + fRec h' (N % (k + 1)) + 4 := by
      rcases N with _ | n
      · omega
      · rw [Nat.add_comm 1 h']
        let xs := (List.range n).map (fun k =>
          2 * fRec h' (k + 1) + 2 * ((n + 1) / (k + 1)) + fRec h' ((n + 1) / (k + 1)) + fRec h' ((n + 1) % (k + 1)) + 4)
        have hdef : fRec (h' + 1) (n + 1) = xs.foldl min (n + 1) := rfl
        rw [hdef]
        rcases hfold (n + 1) xs with h0 | ⟨y, hy, heq⟩
        · left; exact h0
        · right
          dsimp [xs] at hy
          rw [List.mem_map] at hy
          obtain ⟨k, hk, rfl⟩ := hy
          exact ⟨k, hk, heq⟩
    rcases hexists with hdir | ⟨k, hk, hblk⟩
    · rw [hdir]
      unfold tRec; rw [if_neg hN0]
      exact foldl_min_le_init (N + 8) _
    · rw [List.mem_range] at hk
      have hstep := tRec_step_le (1 + h') N (k + 1) hN1 (by omega) (by omega)
      rw [hh1] at hstep
      omega

/-- Integer Minkowski inequality with factor `N`:
if `X^k ≤ a^k * N` and `Y^k ≤ b^k * N` (`k ≥ 1`), then `(X + Y)^k ≤ (a + b)^k * N`. -/
private theorem pow_add_le_of_pow_le_mul {X Y a b N k : ℕ} (hk : 1 ≤ k)
    (hX : X ^ k ≤ a ^ k * N) (hY : Y ^ k ≤ b ^ k * N) :
    (X + Y) ^ k ≤ (a + b) ^ k * N := by
  rw [add_pow, add_pow, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [Finset.mem_range] at hj
  have hjk : j ≤ k := by omega
  have hterm : X ^ j * Y ^ (k - j) ≤ a ^ j * b ^ (k - j) * N := by
    rw [← Nat.pow_le_pow_iff_left (n := k) (by omega)]
    calc (X ^ j * Y ^ (k - j)) ^ k
        = (X ^ k) ^ j * (Y ^ k) ^ (k - j) := by
            rw [Nat.mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
              mul_comm j k, mul_comm (k - j) k]
      _ ≤ (a ^ k * N) ^ j * (b ^ k * N) ^ (k - j) :=
            Nat.mul_le_mul (Nat.pow_le_pow_left hX j) (Nat.pow_le_pow_left hY (k - j))
      _ = (a ^ j * b ^ (k - j) * N) ^ k := by
            have hadd : j + (k - j) = k := by omega
            calc (a ^ k * N) ^ j * (b ^ k * N) ^ (k - j)
                = a ^ (k * j) * N ^ j * (b ^ (k * (k - j)) * N ^ (k - j)) := by
                    rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul]
              _ = a ^ (j * k) * b ^ ((k - j) * k) * (N ^ j * N ^ (k - j)) := by
                    rw [mul_comm k j, mul_comm k (k - j)]; ring
              _ = a ^ (j * k) * b ^ ((k - j) * k) * N ^ k := by rw [← pow_add, hadd]
              _ = (a ^ j * b ^ (k - j) * N) ^ k := by
                    rw [Nat.mul_pow, Nat.mul_pow, ← pow_mul, ← pow_mul]
  calc X ^ j * Y ^ (k - j) * k.choose j
      ≤ (a ^ j * b ^ (k - j) * N) * k.choose j := Nat.mul_le_mul_right _ hterm
    _ = a ^ j * b ^ (k - j) * k.choose j * N := by ring

private theorem exists_root_floor {A k : ℕ} (hk : 1 ≤ k) (hA : 1 ≤ A) :
    ∃ m : ℕ, 1 ≤ m ∧ m ^ k ≤ A ∧ A < (m + 1) ^ k := by
  have hex : ∃ t : ℕ, A < (t + 1) ^ k := by
    refine ⟨A, ?_⟩
    have : A + 1 ≤ (A + 1) ^ k := Nat.le_self_pow (by omega) (A + 1)
    omega
  classical
  let m := Nat.find hex
  have hm_spec : A < (m + 1) ^ k := Nat.find_spec hex
  by_cases hm0 : m = 0
  · rw [hm0] at hm_spec; simp at hm_spec; omega
  · have hm_pos : 1 ≤ m := by omega
    have hm_prev : ¬ A < m ^ k := by
      have hsub : m - 1 < m := by omega
      have h := Nat.find_min hex hsub
      have : m - 1 + 1 = m := by omega
      rwa [this] at h
    exact ⟨m, hm_pos, by omega, hm_spec⟩

/-- The arithmetic recurrence has a uniform bound for every positive exponent. -/
theorem fRec_uniform_upper_bound (h : ℕ) :
    ∀ {N : ℕ}, 1 ≤ N → (fRec h N) ^ (h + 1) ≤ (3 * 5 ^ h - 2) ^ (h + 1) * N := by
  rw [← cConst_closed_form h]
  induction h with
  | zero => intro N _; simp [fRec, cConst]
  | succ h ih =>
    intro N hN1
    by_cases hN2 : N = 1
    · subst hN2
      have hf1 : fRec (h + 1) 1 ≤ 1 := fRec_le_self (h + 1) 1
      have hc1 : 1 ≤ cConst (h + 1) := by rw [cConst_closed_form]; have := Nat.one_le_pow (h + 1) 5 (by decide); omega
      calc (fRec (h + 1) 1) ^ (h + 2)
          ≤ 1 ^ (h + 2) := Nat.pow_le_pow_left hf1 _
        _ = 1 := one_pow _
        _ ≤ (cConst (h + 1)) ^ (h + 2) * 1 := by
            rw [mul_one]; exact Nat.one_le_pow _ _ hc1
    · have hNge2 : 2 ≤ N := by omega
      have hA_pos : 1 ≤ N ^ (h + 1) := Nat.one_le_pow _ _ hN1
      obtain ⟨m, hm1, hm_le, hm_gt⟩ := exists_root_floor (k := h + 2) (by omega) hA_pos
      have hm_lt_N : m < N := by
        by_contra hge
        have hNm : N ≤ m := by omega
        have h1 : N ^ (h + 2) ≤ m ^ (h + 2) := Nat.pow_le_pow_left hNm _
        have h2 : N ^ (h + 2) = N ^ (h + 1) * N := by ring
        have h3 : N ^ (h + 1) * 2 ≤ N ^ (h + 2) := by rw [h2]; exact Nat.mul_le_mul_left _ hNge2
        omega
      let q := N / m
      let r := N % m
      have hq_pos : 1 ≤ q := Nat.div_pos (by omega) (by omega)
      have hqm : q * m ≤ N := Nat.div_mul_le_self N m
      have hq_pow : q ^ (h + 2) ≤ 2 ^ (h + 2) * N := by
        have hm1_le : m + 1 ≤ 2 * m := by omega
        have hmpow : (m + 1) ^ (h + 2) ≤ 2 ^ (h + 2) * m ^ (h + 2) := by
          calc (m + 1) ^ (h + 2)
              ≤ (2 * m) ^ (h + 2) := Nat.pow_le_pow_left hm1_le _
            _ = 2 ^ (h + 2) * m ^ (h + 2) := Nat.mul_pow 2 m (h + 2)
        have hmul_pow : q ^ (h + 2) * m ^ (h + 2) ≤ (2 ^ (h + 2) * N) * m ^ (h + 2) := by
          calc q ^ (h + 2) * m ^ (h + 2)
              = (q * m) ^ (h + 2) := (Nat.mul_pow q m (h + 2)).symm
            _ ≤ N ^ (h + 2) := Nat.pow_le_pow_left hqm _
            _ = N * N ^ (h + 1) := by ring
            _ ≤ N * (m + 1) ^ (h + 2) := Nat.mul_le_mul_left N (by omega)
            _ ≤ N * (2 ^ (h + 2) * m ^ (h + 2)) := Nat.mul_le_mul_left N hmpow
            _ = (2 ^ (h + 2) * N) * m ^ (h + 2) := by ring
        have hm_pow_pos : 0 < m ^ (h + 2) := Nat.pos_of_ne_zero (by positivity)
        exact Nat.le_of_mul_le_mul_right hmul_pow hm_pow_pos
      set C := cConst h
      have hfm : (fRec h m) ^ (h + 2) ≤ C ^ (h + 2) * N := by
        rw [← Nat.pow_le_pow_iff_left (n := h + 1) (by omega)]
        calc ((fRec h m) ^ (h + 2)) ^ (h + 1)
            = ((fRec h m) ^ (h + 1)) ^ (h + 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (C ^ (h + 1) * m) ^ (h + 2) := Nat.pow_le_pow_left (ih hm1) _
          _ = C ^ ((h + 1) * (h + 2)) * m ^ (h + 2) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ C ^ ((h + 1) * (h + 2)) * N ^ (h + 1) := Nat.mul_le_mul_left _ hm_le
          _ = (C ^ (h + 2) * N) ^ (h + 1) := by rw [Nat.mul_pow, ← pow_mul, mul_comm (h + 1) (h + 2)]
      have hfr : (fRec h r) ^ (h + 2) ≤ C ^ (h + 2) * N := by
        by_cases hr0 : r = 0
        · rw [hr0, fRec_zero_right, zero_pow (by omega)]; exact Nat.zero_le _
        · have hr1 : 1 ≤ r := by omega
          have hr_lt : r < m := Nat.mod_lt N (by omega)
          have hr_pow : r ^ (h + 2) ≤ N ^ (h + 1) := le_trans (Nat.pow_le_pow_left (by omega) _) hm_le
          rw [← Nat.pow_le_pow_iff_left (n := h + 1) (by omega)]
          calc ((fRec h r) ^ (h + 2)) ^ (h + 1)
              = ((fRec h r) ^ (h + 1)) ^ (h + 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ (C ^ (h + 1) * r) ^ (h + 2) := Nat.pow_le_pow_left (ih hr1) _
            _ = C ^ ((h + 1) * (h + 2)) * r ^ (h + 2) := by rw [Nat.mul_pow, ← pow_mul]
            _ ≤ C ^ ((h + 1) * (h + 2)) * N ^ (h + 1) := Nat.mul_le_mul_left _ hr_pow
            _ = (C ^ (h + 2) * N) ^ (h + 1) := by rw [Nat.mul_pow, ← pow_mul, mul_comm (h + 1) (h + 2)]
      have h2q : (2 * q) ^ (h + 2) ≤ 4 ^ (h + 2) * N := by
        calc (2 * q) ^ (h + 2)
            = 2 ^ (h + 2) * q ^ (h + 2) := Nat.mul_pow 2 q (h + 2)
          _ ≤ 2 ^ (h + 2) * (2 ^ (h + 2) * N) := Nat.mul_le_mul_left _ hq_pow
          _ = 4 ^ (h + 2) * N := by rw [← mul_assoc, ← Nat.mul_pow]
      have hfq : (fRec h q) ^ (h + 2) ≤ (2 * C) ^ (h + 2) * N := by
        rw [← Nat.pow_le_pow_iff_left (n := h + 1) (by omega)]
        have hN_pow : N ≤ N ^ (h + 1) := Nat.le_self_pow (by omega) N
        have h2_pow : 2 ^ (h + 2) ≤ 2 ^ ((h + 1) * (h + 2)) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
        calc ((fRec h q) ^ (h + 2)) ^ (h + 1)
            = ((fRec h q) ^ (h + 1)) ^ (h + 2) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (C ^ (h + 1) * q) ^ (h + 2) := Nat.pow_le_pow_left (ih hq_pos) _
          _ = C ^ ((h + 1) * (h + 2)) * q ^ (h + 2) := by rw [Nat.mul_pow, ← pow_mul]
          _ ≤ C ^ ((h + 1) * (h + 2)) * (2 ^ (h + 2) * N) := Nat.mul_le_mul_left _ hq_pow
          _ ≤ C ^ ((h + 1) * (h + 2)) * (2 ^ ((h + 1) * (h + 2)) * N ^ (h + 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h2_pow hN_pow)
          _ = ((2 * C) ^ (h + 2) * N) ^ (h + 1) := by
                rw [Nat.mul_pow ((2 * C) ^ (h + 2)) N (h + 1), ← pow_mul (2 * C) (h + 2) (h + 1),
                  Nat.mul_pow 2 C ((h + 2) * (h + 1)), mul_comm (h + 2) (h + 1)]
                ring
      have h4 : 4 ^ (h + 2) ≤ 4 ^ (h + 2) * N := Nat.le_mul_of_pos_right _ hN1
      have hk1 : 1 ≤ h + 2 := by omega
      have hs1 := pow_add_le_of_pow_le_mul hk1 hfm hfm
      have hs2 := pow_add_le_of_pow_le_mul hk1 hs1 h2q
      have hs3 := pow_add_le_of_pow_le_mul hk1 hs2 hfq
      have hs4 := pow_add_le_of_pow_le_mul hk1 hs3 hfr
      have hs5 := pow_add_le_of_pow_le_mul hk1 hs4 h4
      have hstep := fRec_step_le h N m hm1 hm_lt_N
      have hsum_eq : fRec h m + fRec h m + 2 * q + fRec h q + fRec h r + 4 =
          2 * fRec h m + 2 * (N / m) + fRec h (N / m) + fRec h (N % m) + 4 := by
        dsimp [q, r]; omega
      have hC_eq : C + C + 4 + 2 * C + C + 4 = cConst (h + 1) := by
        dsimp [cConst, C]; omega
      rw [hsum_eq, hC_eq] at hs5
      exact le_trans (Nat.pow_le_pow_left hstep _) hs5

end HelperPowerBounds
