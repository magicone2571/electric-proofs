import Bluepug.Invariant
import Bluepug.Moves

/-! Two free-group identities on arbitrary pairs of words. -/
namespace MoveLaws

open AC Bluepug Function Matrix

theorem five_to_one (R : Relators 2) :
    applyRoute R [2,4,3,4,2] = applyRoute R [4] := by
  funext i
  fin_cases i <;> simp [applyRoute, move, Function.update, mul_assoc]

theorem donor_conjugation (R : Relators 2) :
    applyRoute R [0,3,0,3] = ![R 1 * R 0 * (R 1)⁻¹, R 1] := by
  funext i
  fin_cases i <;> simp [applyRoute, move, Function.update, mul_assoc]

end MoveLaws
