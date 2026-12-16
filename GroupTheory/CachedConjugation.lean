import OneHelper

/-! Conjugation by a stored word in a three-row presentation. -/
namespace CachedConjugation
open AC OneHelper Matrix

theorem I2_S7_cached_conjugations (R B V : Word 3) :
    applyRank3 ![R, B, rz3 * V] [30, 0, 30, 0, 138] = ![V * R * V⁻¹, B, rz3 * V] ∧
    applyRank3 ![R, B, rz3 * V] [137, 29, 0, 29, 0] = ![V⁻¹ * R * V, B, rz3 * V] ∧
    applyRank3 ![R, B, rz3 * V] [30, 0, 30, 138] = ![V * R⁻¹ * V⁻¹, B, rz3 * V] := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    simp only [applyRank3, step3_30, step3_0, step3_138, step3_137, step3_29]
    exact congrArg₂ Matrix.vecCons (by group)
      (congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons rfl rfl)))

end CachedConjugation
