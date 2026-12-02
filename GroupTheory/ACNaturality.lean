import AC

/-! Applying a free-group endomorphism to both endpoints preserves reachability. -/

namespace ACNaturality

variable {n : ℕ}

def mapRelators (φ : AC.Word n →* AC.Word n)
    (R : AC.Relators n) : AC.Relators n := fun i => φ (R i)

@[simp] theorem mapRelators_apply (φ : AC.Word n →* AC.Word n)
    (R : AC.Relators n) (i : Fin n) : mapRelators φ R i = φ (R i) := rfl

theorem mapRelators_update (φ : AC.Word n →* AC.Word n)
    (R : AC.Relators n) (i : Fin n) (w : AC.Word n) :
    mapRelators φ (Function.update R i w) =
      Function.update (mapRelators φ R) i (φ w) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    simp [mapRelators]
  · simp [mapRelators, h]

theorem mapStep (φ : AC.Word n →* AC.Word n)
    {R S : AC.Relators n} (h : AC.Step R S) :
    AC.Step (mapRelators φ R) (mapRelators φ S) := by
  cases h with
  | inv i =>
      simpa only [mapRelators_update, map_inv, mapRelators_apply]
        using AC.Step.inv (mapRelators φ R) i
  | mulRight i j hij =>
      simpa only [mapRelators_update, map_mul, mapRelators_apply]
        using AC.Step.mulRight (mapRelators φ R) i j hij
  | conj i w =>
      simpa only [mapRelators_update, map_mul, map_inv, mapRelators_apply]
        using AC.Step.conj (mapRelators φ R) i (φ w)

theorem mapReachable (φ : AC.Word n →* AC.Word n)
    {R S : AC.Relators n} (h : AC.Reachable R S) :
    AC.Reachable (mapRelators φ R) (mapRelators φ S) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih (mapStep φ hs)

theorem substituteThenFinish (φ : AC.Word n →* AC.Word n)
    {R : AC.Relators n} (h : AC.Reachable R (AC.standard n))
    (finish : AC.Reachable (mapRelators φ (AC.standard n)) (AC.standard n)) :
    AC.Reachable (mapRelators φ R) (AC.standard n) :=
  (mapReachable φ h).trans finish

theorem pullbackSolution (φ : AC.Word n ≃* AC.Word n)
    {R : AC.Relators n}
    (h : AC.Reachable (mapRelators φ.toMonoidHom R) (AC.standard n))
    (basisFinish : AC.Reachable
      (mapRelators φ.symm.toMonoidHom (AC.standard n)) (AC.standard n)) :
    AC.Reachable R (AC.standard n) := by
  have h' := mapReachable φ.symm.toMonoidHom h
  have e : mapRelators φ.symm.toMonoidHom
      (mapRelators φ.toMonoidHom R) = R := by
    funext i
    simp [mapRelators]
  rw [e] at h'
  exact h'.trans basisFinish

end ACNaturality
