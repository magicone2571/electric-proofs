import Mathlib.Tactic.Group
/- A normal-closure certificate only. No statement about atomic AC move counts. -/
namespace TorusReview
variable {G : Type*} [Group G]

/-- Ordered product of exactly k conjugates of D, E or their inverses. -/
inductive Factors (D E : G) : ℕ → G → Prop
  | nil : Factors D E 0 1
  | push {k : ℕ} {v w : G} (g : G)
      (hw : w = D ∨ w = D⁻¹ ∨ w = E ∨ w = E⁻¹)
      (hv : Factors D E k v) : Factors D E (k+1) (g*w*g⁻¹*v)

private theorem peel (x c E z : G) (n k : ℕ)
    (h : Factors (c⁻¹*x) E k z) :
    Factors (c⁻¹*x) E (k+n) ((x^n)⁻¹*c^n*z) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h1 := Factors.push (w := (c⁻¹*x)⁻¹) (x^n)⁻¹ (Or.inr (Or.inl rfl)) ih
    rw [show (x^n)⁻¹ * (c⁻¹*x)⁻¹ * ((x^n)⁻¹)⁻¹ * ((x^n)⁻¹*c^n*z) =
        (x^(n+1))⁻¹*c^(n+1)*z by group] at h1
    exact h1

theorem torus_factors (x y : G) (n : ℕ) :
    Factors (y⁻¹*x*y⁻¹*x⁻¹*y*x) ((y^n)⁻¹*x^(n+1)) (n+3) x := by
  let b := y⁻¹*x
  let c := b*y*b⁻¹
  let D := c⁻¹*x
  let E := (y^n)⁻¹*x^(n+1)
  have he : Factors D E 1 E := by
    simpa using (Factors.push (w:=E) (1:G) (Or.inr (Or.inr (Or.inl rfl))) (Factors.nil (D:=D) (E:=E)))
  have h2 := Factors.push (w:=E⁻¹) y⁻¹ (Or.inr (Or.inr (Or.inr rfl))) he
  have h3 := Factors.push (w:=E) b (Or.inr (Or.inr (Or.inl rfl))) h2
  have h4 := peel x c E _ n 3 h3
  have hc : c^n = b*y^n*b⁻¹ := by
    change (b*y*b⁻¹)^n = _
    clear h4 h3 h2 he E
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ih, pow_succ]; group
  have hd : c⁻¹*x = y⁻¹*x*y⁻¹*x⁻¹*y*x := by unfold c b; group
  rw [hc, hd, Nat.add_comm 3 n] at h4
  unfold E b at h4
  convert h4 using 1
  group
#print axioms torus_factors
end TorusReview
