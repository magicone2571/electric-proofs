import Bluepug.Invariant
import Bluepug.Moves
import Mathlib.Tactic.Group

/-! A common change of basis for the two-parameter CF04 presentations. -/
namespace CommonBasis

open AC Bluepug Function Matrix

def cf04R0 (p : ℤ) : Word 2 := gy⁻¹ * gx * gy ^ p * gx * gy * gx⁻¹
def cf04R1 (p q : ℤ) : Word 2 :=
  gy⁻¹ * gx * gy ^ (p + 1) * (gy ^ (-p) * gx⁻¹) ^ q * gy ^ (-(p - 1)) * gx⁻¹

theorem FL10_cf04_common_basis (p q : ℤ) :
    let a : Word 2 := gx * gy ^ p
    let b : Word 2 := gy * a ^ (-q)
    let u : Word 2 := a ^ (-q)
    let c0 : Word 2 := b⁻¹ * a ^ (2 : ℕ) * b * a⁻¹
    let c1 : Word 2 := b⁻¹ * a * b ^ (2 : ℕ) * a⁻¹
    cf04R0 p = u * c0 * u⁻¹ ∧ cf04R1 p q = u * c1 * u⁻¹ := by
  dsimp only
  set a : Word 2 := gx * gy ^ p
  have hr0 : cf04R0 p = gy⁻¹ * a * gx * gy * gx⁻¹ := by
    unfold cf04R0; dsimp [a]; group
  have ha_inv : (gy ^ (-p) * gx⁻¹) ^ q = a ^ (-q) := by
    have hbase : gy ^ (-p) * gx⁻¹ = a⁻¹ := by dsimp [a]; rw [zpow_neg]; group
    rw [hbase, inv_zpow, ← zpow_neg]
  have hr1 : cf04R1 p q = gy⁻¹ * a * gy * a ^ (-q) * gy * a⁻¹ := by
    unfold cf04R1
    rw [ha_inv]
    have hp1 : gy ^ (p + 1) = gy ^ p * gy := by rw [zpow_add, zpow_one]
    have hp2 : gy ^ (-(p - 1)) = gy * (gy ^ p)⁻¹ := by
      have : -(p - 1) = 1 + (-p) := by omega
      rw [this, zpow_add, zpow_one, zpow_neg]
    rw [hp1, hp2]; dsimp [a]; group
  refine ⟨?_, ?_⟩
  · rw [hr0]
    have hc : a ^ (-q) * ((gy * a ^ (-q))⁻¹ * a ^ (2 : ℕ) * (gy * a ^ (-q)) * a⁻¹) * (a ^ (-q))⁻¹ =
        gy⁻¹ * a * a * gy * a⁻¹ := by simp only [sq]; group
    rw [hc]; dsimp [a]; group
  · rw [hr1]; simp only [sq]; group

theorem FL10_cf04_basis_generates (p q : ℤ) :
    let a : Word 2 := gx * gy ^ p
    let b : Word 2 := gy * a ^ (-q)
    Subgroup.closure ({a, b} : Set (Word 2)) = ⊤ := by
  dsimp only
  set a : Word 2 := gx * gy ^ p
  set b : Word 2 := gy * a ^ (-q)
  apply eq_top_iff.mpr
  rw [← FreeGroup.closure_range_of]
  rw [Subgroup.closure_le]
  have ha : a ∈ Subgroup.closure ({a, b} : Set (Word 2)) := Subgroup.subset_closure (by simp)
  have hb : b ∈ Subgroup.closure ({a, b} : Set (Word 2)) := Subgroup.subset_closure (by simp)
  have hy_eq : gy = b * a ^ q := by dsimp [a, b]; group
  have hy : gy ∈ Subgroup.closure ({a, b} : Set (Word 2)) := by
    rw [hy_eq]; exact mul_mem hb (zpow_mem ha q)
  have hx_eq : gx = a * (gy ^ p)⁻¹ := by dsimp [a]; group
  have hx : gx ∈ Subgroup.closure ({a, b} : Set (Word 2)) := by
    rw [hx_eq]; exact mul_mem ha (inv_mem (zpow_mem hy p))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

end CommonBasis
