import Bluepug.Invariant
import Bluepug.Moves

/-! Lower bounds on ordinary word moves by homomorphic images. -/
namespace QuotientBound

open AC Bluepug Function Matrix

def homMove {G : Type*} [Group G] (ρ : Word 2 →* G) (m : ℕ) (p : G × G) : G × G :=
  if m = 0 then (p.1⁻¹, p.2)
  else if m = 1 then (p.1, p.2⁻¹)
  else if m = 2 then (p.1 * p.2, p.2)
  else if m = 3 then (p.1 * p.2⁻¹, p.2)
  else if m = 4 then (p.1, p.2 * p.1)
  else if m = 5 then (p.1, p.2 * p.1⁻¹)
  else if m < 10 then (ρ (conjLetter (m - 6)) * p.1 * (ρ (conjLetter (m - 6)))⁻¹, p.2)
  else if m < 14 then (p.1, ρ (conjLetter (m - 10)) * p.2 * (ρ (conjLetter (m - 10)))⁻¹)
  else p

def applyHomRoute {G : Type*} [Group G] (ρ : Word 2 →* G) (p : G × G) : List ℕ → G × G
  | [] => p
  | m :: ms => applyHomRoute ρ (homMove ρ m p) ms

def homPair {G : Type*} [Group G] (ρ : Word 2 →* G) (R : Relators 2) : G × G :=
  (ρ (R 0), ρ (R 1))

theorem homPair_move {G : Type*} [Group G] (ρ : Word 2 →* G) (m : ℕ) (R : Relators 2) :
    homPair ρ (move m R) = homMove ρ m (homPair ρ R) := by
  unfold move homMove homPair
  split_ifs <;> simp [map_mul, map_inv]

theorem homPair_applyRoute {G : Type*} [Group G] (ρ : Word 2 →* G) (R : Relators 2) (ms : List ℕ) :
    homPair ρ (applyRoute R ms) = applyHomRoute ρ (homPair ρ R) ms := by
  induction ms generalizing R with
  | nil => rfl
  | cons m ms ih => simp only [applyRoute, applyHomRoute, ← homPair_move, ih]

inductive HomReachIn {G : Type*} [Group G] (ρ : Word 2 →* G) : ℕ → G × G → G × G → Prop
  | zero (p : G × G) : HomReachIn ρ 0 p p
  | step {k : ℕ} {p q : G × G} (m : ℕ) (h : HomReachIn ρ k (homMove ρ m p) q) :
      HomReachIn ρ (k + 1) p q

theorem homReachIn_of_applyHomRoute {G : Type*} [Group G] (ρ : Word 2 →* G)
    (p : G × G) (ms : List ℕ) :
    HomReachIn ρ ms.length p (applyHomRoute ρ p ms) := by
  induction ms generalizing p with
  | nil => exact .zero p
  | cons m ms ih => exact .step m (ih (homMove ρ m p))

theorem FL13_homomorphic_lower_bound {G : Type*} [Group G] (ρ : Word 2 →* G)
    {R S : Relators 2} {B : ℕ}
    (h_no_short : ∀ k ≤ B, ¬ HomReachIn ρ k (homPair ρ R) (homPair ρ S))
    {ms : List ℕ} (hroute : applyRoute R ms = S) :
    B < ms.length := by
  by_contra hle
  have hwalk := homReachIn_of_applyHomRoute ρ (homPair ρ R) ms
  rw [← homPair_applyRoute, hroute] at hwalk
  exact h_no_short ms.length (by omega) hwalk

end QuotientBound
