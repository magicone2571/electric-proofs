import Bluepug.Moves
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Trace invariance for a guarded path, with a translation for signed competition moves. -/
namespace TraceGuard

variable {K : Type*} [CommRing K]
abbrev SL2 (K : Type*) [CommRing K] := Matrix.SpecialLinearGroup (Fin 2) K

def tr (M : SL2 K) : K := (M : Matrix (Fin 2) (Fin 2) K).trace

theorem tr_inv (M : SL2 K) : tr M⁻¹ = tr M := by
  simp only [tr, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two]
  simp
  ring

theorem tr_conj (g M : SL2 K) : tr (g * M * g⁻¹) = tr M := by
  simp only [tr, Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

def KernelStep (ρ : AC.Word 2 →* SL2 K) (d : Fin 2)
    (R S : AC.Relators 2) : Prop :=
  AC.Step R S ∧ ρ (R d) = 1 ∧ ρ (S d) = 1

def LiteralStep (d : Fin 2) (D : AC.Word 2) (R S : AC.Relators 2) : Prop :=
  AC.Step R S ∧ R d = D ∧ S d = D

theorem kernel_path_is_AC (ρ : AC.Word 2 →* SL2 K) (d : Fin 2)
    {R S : AC.Relators 2} (h : Relation.ReflTransGen (KernelStep ρ d) R S) :
    AC.Reachable R S := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs.1

theorem kernel_step_trace (ρ : AC.Word 2 →* SL2 K) (d o : Fin 2)
    (hod : o ≠ d) {R S : AC.Relators 2} (h : KernelStep ρ d R S) :
    tr (ρ (R o)) = tr (ρ (S o)) := by
  rcases h with ⟨hs, hd, _⟩
  cases hs with
  | inv i =>
    by_cases hoi : o = i
    · subst i
      simp [map_inv, tr_inv]
    · simp [Function.update, hoi]
  | mulRight i j hij =>
    by_cases hoi : o = i
    · subst i
      have hjd : j = d := by omega
      subst j
      simp [map_mul, hd]
    · simp [Function.update, hoi]
  | conj i w =>
    by_cases hoi : o = i
    · subst i
      simp [map_mul, map_inv, tr_conj]
    · simp [Function.update, hoi]

theorem kernel_path_trace (ρ : AC.Word 2 →* SL2 K) (d o : Fin 2)
    (hod : o ≠ d) {R S : AC.Relators 2}
    (h : Relation.ReflTransGen (KernelStep ρ d) R S) :
    tr (ρ (R o)) = tr (ρ (S o)) := by
  induction h with
  | refl => rfl
  | tail _ hs ih => exact ih.trans (kernel_step_trace ρ d o hod hs)

theorem literal_path_trace (ρ : AC.Word 2 →* SL2 K) (d o : Fin 2)
    (hod : o ≠ d) (D : AC.Word 2) (hD : ρ D = 1) {R S : AC.Relators 2}
    (h : Relation.ReflTransGen (LiteralStep d D) R S) :
    tr (ρ (R o)) = tr (ρ (S o)) := by
  induction h with
  | refl => rfl
  | tail _ hs ih =>
    exact ih.trans (kernel_step_trace ρ d o hod
      ⟨hs.1, hs.2.1 ▸ hD, hs.2.2 ▸ hD⟩)

theorem no_literal_path (ρ : AC.Word 2 →* SL2 K) (d o : Fin 2)
    (hod : o ≠ d) (D : AC.Word 2) (hD : ρ D = 1) {R S : AC.Relators 2}
    (hne : tr (ρ (R o)) ≠ tr (ρ (S o))) :
    ¬ Relation.ReflTransGen (LiteralStep d D) R S :=
  fun h => hne (literal_path_trace ρ d o hod D hD h)

theorem no_kernel_path (ρ : AC.Word 2 →* SL2 K) (d o : Fin 2)
    (hod : o ≠ d) {R S : AC.Relators 2}
    (hne : tr (ρ (R o)) ≠ tr (ρ (S o))) :
    ¬ Relation.ReflTransGen (KernelStep ρ d) R S :=
  fun h => hne (kernel_path_trace ρ d o hod h)

theorem inverse_donor_trace (ρ : AC.Word 2 →* SL2 K)
    (A D : AC.Word 2) (hD : ρ D = 1) :
    tr (ρ (A * D⁻¹)) = tr (ρ A) := by simp [map_mul, map_inv, hD]

open AC Bluepug Function Matrix

def GenKernelStep {G : Type*} [Group G] (ρ : Word 2 →* G) (d : Fin 2)
    (R S : Relators 2) : Prop :=
  Step R S ∧ ρ (R d) = 1 ∧ ρ (S d) = 1

variable {G : Type*} [Group G] (ρ : Word 2 →* G) (d : Fin 2)

private theorem inverse_mul (R : Relators 2) (i j : Fin 2) (hij : i ≠ j)
    (hs : ρ (R d) = 1) (he : ρ (update R i (R i * (R j)⁻¹) d) = 1) :
    Relation.ReflTransGen (GenKernelStep ρ d) R (update R i (R i * (R j)⁻¹)) := by
  let T := update R j (R j)⁻¹
  let U := update T i (T i * T j)
  have ht : ρ (T d) = 1 := by
    by_cases hd : d = j
    · subst d; simp [T, map_inv, hs]
    · simpa [T, update_of_ne hd] using hs
  have hu : ρ (U d) = 1 := by
    by_cases hd : d = i
    · subst d; simpa [U, T, update_of_ne hij] using he
    · simpa [U, update_of_ne hd] using ht
  have hend : update U j (U j)⁻¹ = update R i (R i * (R j)⁻¹) := by
    funext k
    by_cases h : k = j
    · subst k; simp [U, T, update_of_ne hij.symm]
    · by_cases h' : k = i
      · subst k; simp [U, T, update_of_ne hij]
      · simp [U, T, update_of_ne h, update_of_ne h']
  rw [← hend] at he ⊢
  exact ((Relation.ReflTransGen.single ⟨Step.inv R j, hs, ht⟩).tail
    ⟨Step.mulRight T i j hij, ht, hu⟩).tail ⟨Step.inv U j, hu, he⟩

private theorem one_move (R : Relators 2) (m : ℕ)
    (hs : ρ (R d) = 1) (he : ρ (move m R d) = 1) :
    Relation.ReflTransGen (GenKernelStep ρ d) R (move m R) := by
  unfold move at he ⊢
  split_ifs at he ⊢
  · exact .single ⟨Step.inv R 0, hs, he⟩
  · exact .single ⟨Step.inv R 1, hs, he⟩
  · exact .single ⟨Step.mulRight R 0 1 (by decide), hs, he⟩
  · exact inverse_mul ρ d R 0 1 (by decide) hs he
  · exact .single ⟨Step.mulRight R 1 0 (by decide), hs, he⟩
  · exact inverse_mul ρ d R 1 0 (by decide) hs he
  · exact .single ⟨Step.conj R 0 _, hs, he⟩
  · exact .single ⟨Step.conj R 1 _, hs, he⟩
  · exact .refl

theorem guarded_tape (R : Relators 2) (ms : List ℕ)
    (h : ∀ k ≤ ms.length, ρ (applyRoute R (ms.take k) d) = 1) :
    Relation.ReflTransGen (GenKernelStep ρ d) R (applyRoute R ms) := by
  induction ms generalizing R with
  | nil => exact .refl
  | cons m ms ih =>
    have hs := h 0 (Nat.zero_le _)
    have he := h 1 (by simp)
    have ht : ∀ k ≤ ms.length, ρ (applyRoute (move m R) (ms.take k) d) = 1 := by
      intro k hk
      simpa [applyRoute] using h (k + 1) (by simp; omega)
    exact (one_move ρ d R m (by simpa [applyRoute] using hs) (by simpa [applyRoute] using he)).trans
      (ih (move m R) ht)

theorem no_guarded_tape {R T : Relators 2} (obstruction : ¬ Relation.ReflTransGen (GenKernelStep ρ d) R T)
    (ms : List ℕ) (h : ∀ k ≤ ms.length, ρ (applyRoute R (ms.take k) d) = 1) :
    applyRoute R ms ≠ T := by
  intro e
  exact obstruction (e ▸ guarded_tape ρ d R ms h)

end TraceGuard
