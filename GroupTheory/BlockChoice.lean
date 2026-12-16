import Std
namespace CompositeReview
def count (n h : Nat) : Nat :=
  2 ^ n + 8 * 2 ^ h + 3 * 2 ^ (n - h) + 6 * n - 3 * h + 13 + h % 2 + 2 * ((n - h) % 2) - (if 2 ≤ h then 3 else 0)
theorem dyadicChoice (n : Nat) (hn : 3 ≤ n) :
    count n ((n - 1) / 2) ≤ 2 ^ n + (if n % 2 = 0 then 10 else 14) * 2 ^ (n / 2) + 6 * n + 13 := by
  let h := (n - 1) / 2
  change count n h ≤ _
  unfold count
  have parity : h % 2 + 2 * ((n - h) % 2) ≤ 3 := by omega
  have clip : 3*h ≤ 6*n := by omega
  refine Nat.le_trans (Nat.sub_le _ _) ?_
  rw [Nat.add_sub_assoc clip]
  by_cases even : n % 2 = 0
  · have a : n / 2 = h + 1 := by unfold h; omega
    have b : n - h = h + 2 := by unfold h; omega
    have p : 2 ^ (n - h) = 2 ^ h * 2 * 2 := by rw [b, Nat.pow_succ, Nat.pow_succ]
    have w : 2 ^ (n / 2) = 2 ^ h * 2 := by rw [a, Nat.pow_succ]
    rw [if_pos even, p, w]
    omega
  · have a : n / 2 = h := by unfold h; omega
    have b : n - h = h + 1 := by unfold h; omega
    have p : 2 ^ (n - h) = 2 ^ h * 2 := by rw [b, Nat.pow_succ]
    have w : 2 ^ (n / 2) = 2 ^ h := by rw [a]
    rw [if_neg even, p, w]
    omega
#print axioms dyadicChoice
end CompositeReview
