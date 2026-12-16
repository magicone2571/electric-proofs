import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.End
/- Auxiliary proofs for the 12 December review. No AC reachability hypotheses. -/
namespace ClassReview
variable {G : Type*} [Group G]

/-- Moving a power through an inverse stable letter in the quotient. -/
theorem boundary (x y : G) (n : ℕ)
    (h : y ^ (n+1) * x⁻¹ = x⁻¹ * y ^ n) (c : ℤ) :
    (y ^ (n+1)) ^ c * (x⁻¹ * y ^ c) * ((y ^ (n+1)) ^ c)⁻¹ = x⁻¹ := by
  have e : MulAut.conj x (y ^ (n+1)) = y ^ n := by
    change x * y ^ (n+1) * x⁻¹ = _
    rw [mul_assoc, h, mul_inv_cancel_left]
  have f := congrArg (fun g : G => g ^ c) e
  change (MulAut.conj x (y ^ (n+1))) ^ c = (y ^ n) ^ c at f
  rw [← map_zpow, MulAut.conj_apply] at f
  calc
    _ = x⁻¹ * (x * (y ^ (n+1)) ^ c * x⁻¹) * y ^ c * ((y ^ (n+1)) ^ c)⁻¹ := by group
    _ = x⁻¹ := by rw [f]; group

/-- Collapse on the other edge, after the free cancellation. -/
theorem otherBoundary (x y : G) (n : ℕ)
    (h : y ^ (n+1) * x⁻¹ = x⁻¹ * y ^ n) (a : ℤ) :
    ((y ^ (n+1)) ^ a * x) * ((x⁻¹)^2 * y ^ a * x) *
      ((y ^ (n+1)) ^ a * x)⁻¹ = x⁻¹ := by
  exact (show _ = (y ^ (n+1)) ^ a * (x⁻¹ * y ^ a) * ((y ^ (n+1)) ^ a)⁻¹ by
    group).trans (boundary x y n h a)

/-- Consequence of the two reduced twist relations, without any claim about moves. -/
theorem twist (u y : G) (m : ℕ) (hm : 1 ≤ m)
    (ht : u ^ m = y ^ (2*m-1)) (hs : y * u * y⁻¹ * u = u * y^2) :
    u = 1 ∧ y = 1 := by
  have h : MulAut.conj y u = (MulAut.conj u y)^2 := by
    simp only [MulAut.conj_apply]
    calc
      _ = (y * u * y⁻¹ * u) * u⁻¹ := by group
      _ = _ := by rw [hs, pow_two, pow_two]; group
  have he : (MulAut.conj u y) ^ (2*m) = (MulAut.conj u y) ^ (2*m-1) := by
    rw [pow_mul, ← h, ← map_pow, ← map_pow]
    calc
      MulAut.conj y (u ^ m) = y ^ (2*m-1) := by rw [ht, MulAut.conj_apply]; group
      _ = MulAut.conj u (y ^ (2*m-1)) := by rw [← ht, MulAut.conj_apply]; group
  have hi : (2*m-1) + 1 = 2*m := by omega
  have he' := (congrArg (fun i : ℕ => (MulAut.conj u y)^i) hi).trans he
  simp only [pow_succ, mul_eq_left] at he'
  have hy : y = 1 := (MulAut.conj u).injective (by rw [he', map_one])
  rw [hy] at h
  simpa [MulAut.conj_apply, hy] using And.intro h hy
#print axioms boundary
#print axioms otherBoundary
#print axioms twist
end ClassReview
