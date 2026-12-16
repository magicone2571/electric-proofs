namespace MS15

/-! ## 1. General Peak-Cap Window Equivalence (`k, q ≥ 2`, `1 ≤ m < k`) -/

def Qval (k q : Nat) : Nat := q * (k + 1)

def cand1 (k q m : Nat) : Nat := (m + 1) * Qval k q + 3 * (k - m)

def cand2 (k q m : Nat) : Nat := (k - m + 1) * Qval k q - k - (k - m) - 2

def splitMoves (k q m : Nat) : Nat := 7 * k + m + q - 2

theorem Qval_ge_6 {k q : Nat} (hk : 2 ≤ k) (hq : 2 ≤ q) : 6 ≤ Qval k q := by
  unfold Qval
  have : 2 * 3 ≤ q * (k + 1) := Nat.mul_le_mul hq (by omega)
  omega

theorem cand1_le_H_iff {k q m H : Nat} (hk : 2 ≤ k) (hq : 2 ≤ q) (hm : m < k) :
    cand1 k q m ≤ H ↔
      (H ≥ Qval k q + 3 * k ∧ m * (Qval k q - 3) ≤ H - Qval k q - 3 * k) := by
  unfold cand1
  have hQ : 6 ≤ Qval k q := Qval_ge_6 hk hq
  have hd : 3 * (k - m) + 3 * m = 3 * k := by omega
  have hexp : (m + 1) * Qval k q + 3 * (k - m) = Qval k q + 3 * k + m * (Qval k q - 3) := by
    have h1 : (m + 1) * Qval k q = m * Qval k q + Qval k q := Nat.succ_mul m (Qval k q)
    have h2 : m * Qval k q = m * (Qval k q - 3) + m * 3 := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  rw [hexp]
  constructor
  · intro h; refine ⟨by omega, by omega⟩
  · rintro ⟨_, hle⟩; omega

theorem cand2_le_H_iff {k q m H : Nat} (hk : 2 ≤ k) (hq : 2 ≤ q) (hm : m < k) :
    cand2 k q m ≤ H ↔
      (k + 1) * Qval k q ≤ H + 2 * k + 2 + m * (Qval k q - 1) := by
  unfold cand2
  have hQ : 6 ≤ Qval k q := Qval_ge_6 hk hq
  have hk1Q : (k - m + 1) * Qval k q + m * Qval k q = (k + 1) * Qval k q := by
    rw [← Nat.add_mul]; congr 1; omega
  have hmQ : m * Qval k q = m * (Qval k q - 1) + m := by
    have h1 : m * (Qval k q - 1) + m * 1 = m * ((Qval k q - 1) + 1) := (Nat.mul_add _ _ _).symm
    have h2 : Qval k q - 1 + 1 = Qval k q := by omega
    rw [h2, Nat.mul_one] at h1
    exact h1.symm
  have hge : k + (k - m) + 2 ≤ (k - m + 1) * Qval k q := by
    have h2Q : 2 * 6 ≤ (k - m + 1) * Qval k q := Nat.mul_le_mul (by omega) hQ
    have hsub : 2 * k + 2 ≤ 2 * Qval k q := by
      have : 2 * (k + 1) ≤ q * (k + 1) := Nat.mul_le_mul_right (k + 1) hq
      change 2 * (k + 1) ≤ Qval k q at this
      omega
    have : 2 * Qval k q ≤ (k - m + 1) * Qval k q := Nat.mul_le_mul_right (Qval k q) (by omega)
    omega
  omega

/-- Unique legal split `m = 8` for `k = 16, q = 64, H = 10,000`:
    any `m ∈ [1, 15]` satisfying `max(cand1, cand2) ≤ 10,000` must equal `8`,
    and `m = 8` satisfies `cand1 = 9,816 ≤ 10,000` and `cand2 = 9,766 ≤ 10,000`, `182` moves. -/
theorem k16_q64_unique_m :
    (∀ m : Nat, 1 ≤ m → m < 16 →
      (cand1 16 64 m ≤ 10000 ∧ cand2 16 64 m ≤ 10000 ↔ m = 8)) ∧
    cand1 16 64 8 = 9816 ∧
    cand2 16 64 8 = 9766 ∧
    splitMoves 16 64 8 = 182 ∧
    cand2 16 64 7 = 10853 ∧
    cand1 16 64 9 = 10901 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  intro m hm1 hm16
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : (m + 1) * 1088 + 3 * (16 - m) ≤ 10000 := h1
    have h2' : (16 - m + 1) * 1088 - 16 - (16 - m) - 2 ≤ 10000 := h2
    omega
  · intro hm8; subst hm8; decide

end MS15
