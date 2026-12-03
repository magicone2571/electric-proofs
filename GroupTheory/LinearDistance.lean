import ShearDistance

/-! Matching upper and lower length bounds for the family (xy qᵐ, q), q = yxyxy. -/
namespace LinearDistance

open AC Bluepug Function Matrix

open ShearDistance

def t_r4 : Word 2 := gx * gy
def q_r4 : Word 2 := gy * gx * gy * gx * gy
def R4State (m : ℕ) : Relators 2 := ![t_r4 * q_r4 ^ m, q_r4]
def R4Route (m : ℕ) : List ℕ := List.replicate m 3 ++ [5, 5, 3]

theorem R4Route_length (m : ℕ) : (R4Route m).length = m + 3 := by simp [R4Route]

theorem R4_base_tail : applyRoute ![t_r4, q_r4] [5, 5, 3] = standard 2 := by
  simp only [applyRoute, move_5_pair, move_3_pair, standard_two_eq]
  funext i
  fin_cases i <;> (dsimp [t_r4, q_r4]; group)

theorem R4Route_reaches_standard (m : ℕ) :
    applyRoute (R4State m) (R4Route m) = standard 2 := by
  unfold R4State R4Route
  rw [applyRoute_append, applyRoute_rep3, R4_base_tail]

theorem g_r4_col1 (m : ℕ) : g (2 * m + 1) 2 = m + 2 := by
  rw [g_mul_add_left (by omega) (by omega) m]
  have h12 : g 1 2 = 2 := by decide
  omega

theorem g_r4_col2 (m : ℕ) : g (3 * m + 1) 3 = m + 3 := by
  rw [g_mul_add_left (by omega) (by omega) m]
  have h13 : g 1 3 = 3 := by decide
  omega

theorem expQ_R4State (m : ℕ) :
    expQ (R4State m) = (2 * (m : ℤ) + 1, 3 * (m : ℤ) + 1, 2, 3) := by
  unfold expQ R4State t_r4 q_r4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, expSum_mul, expSum_pow, gx, gy, expSum_of]
  ext <;> dsimp <;> ring

theorem psi_R4State (m : ℕ) : psi (expQ (R4State m)) = m + 3 := by
  rw [expQ_R4State]
  unfold psi G detQ
  dsimp only
  have ha1 : (2 * (m : ℤ) + 1).natAbs = 2 * m + 1 := by omega
  have ha2 : (3 * (m : ℤ) + 1).natAbs = 3 * m + 1 := by omega
  have hc1 : (2 : ℤ).natAbs = 2 := rfl
  have hc2 : (3 : ℤ).natAbs = 3 := rfl
  have hd : (2 * (m : ℤ) + 1) * 3 - (3 * (m : ℤ) + 1) * 2 = 1 := by ring
  rw [ha1, ha2, hc1, hc2, hd, g_r4_col1, g_r4_col2]
  simp only [↓reduceIte, add_zero]
  exact max_eq_right (by omega)

theorem R4_lower (m : ℕ) {ms : List ℕ} (h : applyRoute (R4State m) ms = standard 2) :
    m + 3 ≤ ms.length := by
  have hb := tail_bound_psi h
  rw [psi_R4State] at hb
  omega

theorem R4_exact_distance (m : ℕ) :
    applyRoute (R4State m) (R4Route m) = standard 2 ∧
    (R4Route m).length = m + 3 ∧
    ∀ ms : List ℕ, applyRoute (R4State m) ms = standard 2 → m + 3 ≤ ms.length :=
  ⟨R4Route_reaches_standard m, R4Route_length m, fun _ h => R4_lower m h⟩

end LinearDistance
