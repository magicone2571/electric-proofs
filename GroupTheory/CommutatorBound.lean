import ShearDistance
import TwoEvent

/-! A change in commutator class adds one to the relative exponent-matrix distance. -/
namespace CommutatorBound

open AC Bluepug Function Matrix

open ShearDistance

def ConjOrInvConj {G : Type*} [Group G] (u v : G) : Prop :=
  ∃ g : G, v = g * u * g⁻¹ ∨ v = g * u⁻¹ * g⁻¹

theorem ConjOrInvConj.refl {G : Type*} [Group G] (u : G) : ConjOrInvConj u u :=
  ⟨1, Or.inl (by group)⟩

theorem ConjOrInvConj.symm {G : Type*} [Group G] {u v : G} (h : ConjOrInvConj u v) :
    ConjOrInvConj v u := by
  obtain ⟨g, hg | hg⟩ := h
  · exact ⟨g⁻¹, Or.inl (by rw [hg]; group)⟩
  · exact ⟨g⁻¹, Or.inr (by rw [hg]; group)⟩

theorem ConjOrInvConj.trans {G : Type*} [Group G] {u v w : G}
    (h1 : ConjOrInvConj u v) (h2 : ConjOrInvConj v w) : ConjOrInvConj u w := by
  obtain ⟨g1, h1 | h1⟩ := h1 <;> obtain ⟨g2, h2 | h2⟩ := h2
  · exact ⟨g2 * g1, Or.inl (by rw [h2, h1]; group)⟩
  · exact ⟨g2 * g1, Or.inr (by rw [h2, h1]; group)⟩
  · exact ⟨g2 * g1, Or.inr (by rw [h2, h1]; group)⟩
  · exact ⟨g2 * g1, Or.inl (by rw [h2, h1]; group)⟩

def commR (R : Relators 2) : Word 2 :=
  R 0 * R 1 * (R 0)⁻¹ * (R 1)⁻¹

theorem commR_move_mult {m : ℕ} (hm : 2 ≤ m ∧ m < 6) (R : Relators 2) :
    commR (move m R) = commR R := by
  have hc : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  have heta : R = ![R 0, R 1] := by funext i; fin_cases i <;> rfl
  rw [heta]
  rcases hc with rfl | rfl | rfl | rfl <;> (simp [commR, move]; group)

theorem commR_move_lt6 {m : ℕ} (hm : m < 6) (R : Relators 2) :
    ConjOrInvConj (commR R) (commR (move m R)) := by
  by_cases hm2 : 2 ≤ m
  · rw [commR_move_mult ⟨hm2, hm⟩]; exact ConjOrInvConj.refl _
  · have heta : R = ![R 0, R 1] := by funext i; fin_cases i <;> rfl
    have hc : m = 0 ∨ m = 1 := by omega
    rcases hc with rfl | rfl
    · refine ⟨(R 0)⁻¹, Or.inr ?_⟩
      conv_lhs => rw [heta]
      simp [commR, move]; group
    · refine ⟨(R 1)⁻¹, Or.inr ?_⟩
      conv_lhs => rw [heta]
      simp [commR, move]; group

theorem commR_applyRoute_lt6 {ms : List ℕ} (hall : ∀ m ∈ ms, m < 6) (R : Relators 2) :
    ConjOrInvConj (commR R) (commR (applyRoute R ms)) := by
  induction ms generalizing R with
  | nil => exact ConjOrInvConj.refl _
  | cons m ms ih =>
    exact (commR_move_lt6 (hall m (by simp)) R).trans
      (ih (fun x hx => hall x (by simp [hx])) (move m R))

def RelMatPath (q₁ q₂ : Q) (k : ℕ) : Prop :=
  ∃ ms : List ℕ, (∀ m ∈ ms, m < 6) ∧ ms.length = k ∧ applyQ q₁ ms = q₂

noncomputable def D_rel (q₁ q₂ : Q) : ℕ :=
  sInf {k | RelMatPath q₁ q₂ k}

theorem A7_relative_tail_bound {S T : Relators 2} {ms : List ℕ}
    (h : applyRoute S ms = T) :
    D_rel (expQ S) (expQ T) +
      (by classical exact if ConjOrInvConj (commR S) (commR T) then 0 else 1) ≤ ms.length := by
  classical
  have hmat : RelMatPath (expQ S) (expQ T) (ms.filter (fun m => decide (m < 6))).length := by
    refine ⟨_, fun m hm => by simpa using (List.mem_filter.mp hm).2, rfl, ?_⟩
    rw [← expQ_applyRoute, h]
  have hD : D_rel (expQ S) (expQ T) ≤ (ms.filter (fun m => decide (m < 6))).length :=
    Nat.sInf_le hmat
  have hsplit : (ms.filter (fun m => decide (m < 6))).length +
      (ms.filter (fun m => !decide (m < 6))).length = ms.length := by
    clear h hmat hD
    induction ms with
    | nil => simp
    | cons m ms ih => by_cases hm : m < 6 <;> (simp [hm]; omega)
  split_ifs with hcomm
  · omega
  · suffices hpos : 1 ≤ (ms.filter (fun m => !decide (m < 6))).length by omega
    by_contra hzero
    have hnil : ms.filter (fun m => !decide (m < 6)) = [] :=
      List.eq_nil_iff_length_eq_zero.mpr (by omega)
    have hall6 : ∀ m ∈ ms, m < 6 := by
      intro m hm
      by_contra hge
      have hmem : m ∈ ms.filter (fun x => !decide (x < 6)) :=
        List.mem_filter.mpr ⟨hm, by simp [hge]⟩
      rw [hnil] at hmem
      cases hmem
    have hc := commR_applyRoute_lt6 hall6 S
    rw [h] at hc
    exact hcomm hc

end CommutatorBound
