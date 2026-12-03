import FibonacciBound
import ShearDistance
import Bluepug.Words
import StablePowers

/-! Moving the two deletions to the end of a stable walk without generator additions. -/
namespace NoHelper

open AC Bluepug Function Matrix

open FibonacciBound ShearDistance
open StablePowers (natAbs_det_stabilize)

theorem word1_eq_zpow_expSum (w : Word 1) :
    w = (FreeGroup.of 0) ^ (expSum 0 w) := by
  have hind : ∀ L : List (Fin 1 × Bool),
      FreeGroup.mk L = (FreeGroup.of 0 : Word 1) ^ (expSum 0 (FreeGroup.mk L)) := by
    intro L
    induction L with
    | nil =>
      have h1 : (FreeGroup.mk ([] : List (Fin 1 × Bool)) : Word 1) = 1 := rfl
      rw [h1]; simp
    | cons p ps ih =>
      have hcons : (FreeGroup.mk (p :: ps) : Word 1) = FreeGroup.mk [p] * FreeGroup.mk ps := by
        change FreeGroup.mk ([p] ++ ps) = _
        exact FreeGroup.mul_mk.symm
      obtain ⟨idx, b⟩ := p
      have hidx : idx = 0 := Subsingleton.elim idx 0
      subst hidx
      rw [hcons, expSum_mul, zpow_add]
      congr 1
      cases b
      · have hp : (FreeGroup.mk [((0 : Fin 1), false)] : Word 1) = (FreeGroup.of 0)⁻¹ := rfl
        rw [hp]; simp
      · have hp : (FreeGroup.mk [((0 : Fin 1), true)] : Word 1) = FreeGroup.of 0 := rfl
        rw [hp]; simp
  conv_lhs => rw [← FreeGroup.mk_toWord (x := w)]
  rw [hind w.toWord, FreeGroup.mk_toWord]

theorem word1_mul_comm (u v : Word 1) : u * v = v * u := by
  rw [word1_eq_zpow_expSum u, word1_eq_zpow_expSum v, ← zpow_add, ← zpow_add, add_comm]

def swappedStandard : Relators 2 := ![gy, gx]

theorem sacWalk_append {ms₁ ms₂ : List ℕ} {A B C : Presentation}
    (h1 : SacWalk ms₁ A B) (h2 : SacWalk ms₂ B C) : SacWalk (ms₁ ++ ms₂) A C := by
  induction h1 with
  | nil _ => exact h2
  | cons hs _ ih => exact .cons hs (ih h2)

theorem sacStep_of_plain_lt14 {m : ℕ} (hm : m < 14) (R : Relators 2) :
    SacStep m ⟨2, R⟩ ⟨2, move m R⟩ := by
  have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
      m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inv (by decide) rfl (by decide) R
  · exact .inv (by decide) rfl (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R

theorem sacWalk_of_plainRoute {ms : List ℕ} (hall : ∀ m ∈ ms, m < 14) (R : Relators 2) :
    SacWalk ms ⟨2, R⟩ ⟨2, applyRoute R ms⟩ := by
  induction ms generalizing R with
  | nil => exact .nil _
  | cons m ms ih =>
    exact .cons (sacStep_of_plain_lt14 (hall m (by simp)) R)
      (ih (fun x hx => hall x (by simp [hx])) (move m R))

theorem sacWalk_standard2_16_15 :
    SacWalk [16, 15] ⟨2, standard 2⟩ ⟨0, standard 0⟩ := by
  have h12 : standard 2 = AC.stabilize (standard 1) 1 1 := by
    funext k
    rcases k with ⟨_ | _ | k, hk⟩
    · have hc : (⟨0, hk⟩ : Fin 2) = (1 : Fin 2).succAbove 0 := rfl
      rw [hc]; unfold AC.stabilize; rw [Fin.insertNth_apply_succAbove]; rfl
    · have hc : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      rw [hc]; simp [AC.stabilize, standard]
    · omega
  have h01 : standard 1 = AC.stabilize (standard 0) 0 0 := by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · have hc : (⟨0, hk⟩ : Fin 1) = 0 := rfl
      rw [hc]; simp [AC.stabilize, standard]
    · omega
  have s1 : SacStep 16 ⟨2, standard 2⟩ ⟨1, standard 1⟩ := by
    rw [h12]; exact .destab (standard 1) 1 1
  have s2 : SacStep 15 ⟨1, standard 1⟩ ⟨0, standard 0⟩ := by
    rw [h01]; exact .destab (standard 0) 0 0
  exact .cons s1 (.cons s2 (.nil _))

theorem sacWalk_swapped2_16_15 :
    SacWalk [16, 15] ⟨2, swappedStandard⟩ ⟨0, standard 0⟩ := by
  have h12 : swappedStandard = AC.stabilize (standard 1) 0 1 := by
    funext k
    rcases k with ⟨_ | _ | k, hk⟩
    · have hc : (⟨0, hk⟩ : Fin 2) = (1 : Fin 2).succAbove 0 := rfl
      rw [hc]; unfold AC.stabilize; rw [Fin.insertNth_apply_succAbove]; rfl
    · have hc : (⟨1, hk⟩ : Fin 2) = 1 := rfl
      rw [hc]; simp [AC.stabilize, swappedStandard, gx]
    · omega
  have h01 : standard 1 = AC.stabilize (standard 0) 0 0 := by
    funext k
    rcases k with ⟨_ | k, hk⟩
    · have hc : (⟨0, hk⟩ : Fin 1) = 0 := rfl
      rw [hc]; simp [AC.stabilize, standard]
    · omega
  have s1 : SacStep 16 ⟨2, swappedStandard⟩ ⟨1, standard 1⟩ := by
    rw [h12]; exact .destab (standard 1) 0 1
  have s2 : SacStep 15 ⟨1, standard 1⟩ ⟨0, standard 0⟩ := by
    rw [h01]; exact .destab (standard 0) 0 0
  exact .cons s1 (.cons s2 (.nil _))

def okGe15 : RawSacOp → Bool
  | .stabilize => true
  | .destabilize _ => true
  | .inv i => decide (2 ≤ i)
  | .mul i j _ => decide (2 ≤ i ∨ 2 ≤ j)
  | .conj i g _ => decide (2 ≤ i ∨ 2 ≤ g)
  | .noop => true

theorem okGe15_range257 :
    (List.range 257).all (fun m => decide (m < 15) || okGe15 (decodeRawSacOp m)) = true := by
  decide +kernel

theorem okGe15_of_bounds {m : ℕ} (hm15 : 15 ≤ m) (hm257 : m < 257) :
    okGe15 (decodeRawSacOp m) = true := by
  have hall := (List.all_eq_true.mp okGe15_range257) m (List.mem_range.mpr hm257)
  have hnot : decide (m < 15) = false := by simp; omega
  rwa [hnot, Bool.false_or] at hall

theorem sacStep_rank2_noStab {m : ℕ} {R : Relators 2} {Q : Presentation}
    (hm14 : m ≠ 14) (hs : SacStep m ⟨2, R⟩ Q) :
    (m < 14 ∧ Q = ⟨2, move m R⟩) ∨
    ∃ (R₁ : Relators 1) (g i : Fin 2), m = 15 + i.val ∧ R = AC.stabilize R₁ g i ∧ Q = ⟨1, R₁⟩ := by
  by_cases hlt : m < 14
  · left
    refine ⟨hlt, ?_⟩
    have hc : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨
        m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 := by omega
    cases hs with
    | stab => omega
    | destab _ _ i => omega
    | inv _ hd hi _ =>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases hd <;> rfl)
    | mulPos _ hd hi hj _ _ =>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases hd <;> rfl)
    | mulInv _ hd hi hj _ _ =>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases hd <;> rfl)
    | conjPos _ hd hi hg _ =>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases hd <;> rfl)
    | conjNeg _ hd hi hg _ =>
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (cases hd <;> rfl)
  · have hge15 : 15 ≤ m := by omega
    cases hs with
    | stab => exact absurd rfl hm14
    | destab R₁ g i => exact Or.inr ⟨R₁, g, i, rfl, rfl, rfl⟩
    | inv hm257 hd hi _ =>
      have hok := okGe15_of_bounds hge15 hm257
      rw [hd] at hok; simp [okGe15] at hok; omega
    | mulPos hm257 hd hi hj _ _ =>
      have hok := okGe15_of_bounds hge15 hm257
      rw [hd] at hok; simp [okGe15] at hok; omega
    | mulInv hm257 hd hi hj _ _ =>
      have hok := okGe15_of_bounds hge15 hm257
      rw [hd] at hok; simp [okGe15] at hok; omega
    | conjPos hm257 hd hi hg _ =>
      have hok := okGe15_of_bounds hge15 hm257
      rw [hd] at hok; simp [okGe15] at hok; omega
    | conjNeg hm257 hd hi hg _ =>
      have hok := okGe15_of_bounds hge15 hm257
      rw [hd] at hok; simp [okGe15] at hok; omega

theorem sacStep_rank0_noStab_false {m : ℕ} {E : Relators 0} {Q : Presentation}
    (hm14 : m ≠ 14) (hs : SacStep m ⟨0, E⟩ Q) : False := by
  cases hs with
  | stab => exact hm14 rfl
  | inv _ _ hi _ => omega
  | mulPos _ _ hi _ _ _ => omega
  | mulInv _ _ hi _ _ _ => omega
  | conjPos _ _ hi _ _ => omega
  | conjNeg _ _ hi _ _ => omega

theorem sacWalk_rank1_to_empty_bounds {post : List ℕ} {R₁ : Relators 1} {E : Relators 0}
    (hno14 : 14 ∉ post) (hw : SacWalk post ⟨1, R₁⟩ ⟨0, E⟩) :
    1 ≤ post.length ∧ (expSum 0 (R₁ 0) = -1 → 2 ≤ post.length) := by
  have hgen : ∀ (L : List ℕ) (S₁ : Relators 1),
      14 ∉ L → SacWalk L ⟨1, S₁⟩ ⟨0, E⟩ →
      1 ≤ L.length ∧ (expSum 0 (S₁ 0) = -1 → 2 ≤ L.length) := by
    intro L
    induction L with
    | nil =>
      intro S₁ _ hw0
      cases hw0
    | cons m L ih =>
      intro S₁ hno hw1
      have hm14 : m ≠ 14 := fun h => hno (by simp [h])
      have hnoL : 14 ∉ L := fun h => hno (by simp [h])
      cases hw1 with
      | cons hs hrest =>
        refine ⟨by simp, ?_⟩
        intro hexp_neg
        cases hs with
        | stab => exact absurd rfl hm14
        | destab R₀ g i =>
          have hi0 : i = 0 := Fin.ext (by omega)
          have hg0 : g = 0 := Fin.ext (by omega)
          have hS0 : AC.stabilize R₀ g i 0 = FreeGroup.of 0 := by
            rw [hi0, hg0]; simp [AC.stabilize]
          have : expSum 0 (AC.stabilize R₀ g i 0) = 1 := by rw [hS0]; simp
          omega
        | inv _ _ hi _ =>
          have hlen1 := (ih _ hnoL hrest).1
          simp; omega
        | mulPos _ _ hi hj hne _ => exfalso; omega
        | mulInv _ _ hi hj hne _ => exfalso; omega
        | conjPos _ _ hi hg _ =>
          have hlen1 := (ih _ hnoL hrest).1
          simp; omega
        | conjNeg _ _ hi hg _ =>
          have hlen1 := (ih _ hnoL hrest).1
          simp; omega
  exact hgen post R₁ hno14 hw

theorem T4_S5_noStab_lower_bound {ms : List ℕ} {R : Relators 2} {E : Relators 0}
    (hdet : (expMatrix R).det = 1 ∨ (expMatrix R).det = -1)
    (hno14 : 14 ∉ ms)
    (hw : SacWalk ms ⟨2, R⟩ ⟨0, E⟩) :
    ∃ p : List ℕ, (∀ m ∈ p, m < 14) ∧ p.length + 2 ≤ ms.length ∧
      (applyRoute R p = standard 2 ∨ applyRoute R p = swappedStandard) := by
  induction ms generalizing R with
  | nil => cases hw
  | cons m ms ih =>
    have hm14 : m ≠ 14 := fun h => hno14 (by simp [h])
    have hno_ms : 14 ∉ ms := fun h => hno14 (by simp [h])
    cases hw with
    | cons hs hrest =>
      rcases sacStep_rank2_noStab hm14 hs with ⟨hlt, hB⟩ | ⟨R₁, g, i, rfl, hRstab, hB⟩
      · subst hB
        have hreach : Reachable R (move m R) := reachable_move m R
        have hdet' : (expMatrix (move m R)).det = 1 ∨ (expMatrix (move m R)).det = -1 := by
          rcases det_expMatrix_of_reachable hreach with h1 | h1 <;> rcases hdet with h2 | h2 <;>
            (rw [h1, h2]; simp)
        obtain ⟨p, hp14, hplen, hpend⟩ := ih hdet' hno_ms hrest
        refine ⟨m :: p, ?_, by simp; omega, hpend⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact hp14 x hx'
      · subst hB
        have habs1 : (expMatrix R₁).det.natAbs = 1 := by
          have habsR : (expMatrix R).det.natAbs = 1 := by
            rcases hdet with hd | hd <;> simp [hd]
          have hlap : (expMatrix (AC.stabilize R₁ g i)).det.natAbs = (expMatrix R₁).det.natAbs := natAbs_det_stabilize R₁ g i
          rw [← hRstab] at hlap
          omega
        have hdet1_eq : (expMatrix R₁).det = expSum 0 (R₁ 0) := by
          rw [Matrix.det_fin_one]; rfl
        have hexp_pm : expSum 0 (R₁ 0) = 1 ∨ expSum 0 (R₁ 0) = -1 := by
          rw [hdet1_eq] at habs1; omega
        have hw1 := word1_eq_zpow_expSum (R₁ 0)
        have hpost := sacWalk_rank1_to_empty_bounds hno_ms hrest
        rcases hexp_pm with hexp1 | hexp_neg1
        ·
          have hR1_pos : R₁ 0 = FreeGroup.of 0 := by rw [hw1, hexp1, zpow_one]
          refine ⟨[], by simp, by have := hpost.1; simp; omega, ?_⟩
          simp only [applyRoute]
          rw [hRstab]
          fin_cases g <;> fin_cases i
          · left; funext k; fin_cases k
            · simp [AC.stabilize, standard]
            · change FreeGroup.map ((0 : Fin 2).succAbove) (R₁ 0) = gy
              rw [hR1_pos]; rfl
          · right; funext k; fin_cases k
            · change FreeGroup.map ((0 : Fin 2).succAbove) (R₁ 0) = gy
              rw [hR1_pos]; rfl
            · simp [AC.stabilize, swappedStandard, gx]
          · right; funext k; fin_cases k
            · simp [AC.stabilize, swappedStandard, gy]
            · change FreeGroup.map ((1 : Fin 2).succAbove) (R₁ 0) = gx
              rw [hR1_pos]; rfl
          · left; funext k; fin_cases k
            · change FreeGroup.map ((1 : Fin 2).succAbove) (R₁ 0) = gx
              rw [hR1_pos]; rfl
            · simp [AC.stabilize, standard]
        ·
          have hR1_neg : R₁ 0 = (FreeGroup.of 0)⁻¹ := by rw [hw1, hexp_neg1, zpow_neg_one]
          have hlen2 : 2 ≤ ms.length := hpost.2 hexp_neg1
          refine ⟨[if i = 0 then 1 else 0], ?_, by simp; omega, ?_⟩
          · intro x hx
            simp only [List.mem_singleton] at hx
            subst hx; split_ifs <;> omega
          · simp only [applyRoute]
            rw [hRstab]
            fin_cases g <;> fin_cases i
            · left; dsimp
              have h0 : AC.stabilize R₁ 0 0 = ![gx, gy⁻¹] := by
                funext k; fin_cases k
                · simp [AC.stabilize, gx]
                · change FreeGroup.map ((0 : Fin 2).succAbove) (R₁ 0) = gy⁻¹
                  rw [hR1_neg]; rfl
              rw [h0, move_1_pair, inv_inv]
              funext k; fin_cases k <;> rfl
            · right; dsimp
              have h0 : AC.stabilize R₁ 0 1 = ![gy⁻¹, gx] := by
                funext k; fin_cases k
                · change FreeGroup.map ((0 : Fin 2).succAbove) (R₁ 0) = gy⁻¹
                  rw [hR1_neg]; rfl
                · simp [AC.stabilize, gx]
              rw [h0, move_0_pair, inv_inv]; rfl
            · right; dsimp
              have h0 : AC.stabilize R₁ 1 0 = ![gy, gx⁻¹] := by
                funext k; fin_cases k
                · simp [AC.stabilize, gy]
                · change FreeGroup.map ((1 : Fin 2).succAbove) (R₁ 0) = gx⁻¹
                  rw [hR1_neg]; rfl
              rw [h0, move_1_pair, inv_inv]; rfl
            · left; dsimp
              have h0 : AC.stabilize R₁ 1 1 = ![gx⁻¹, gy] := by
                funext k; fin_cases k
                · change FreeGroup.map ((1 : Fin 2).succAbove) (R₁ 0) = gx⁻¹
                  rw [hR1_neg]; rfl
                · simp [AC.stabilize, gy]
              rw [h0, move_0_pair, inv_inv]
              funext k; fin_cases k <;> rfl

theorem T4_S5_noStab_upper_bound {p : List ℕ} {R : Relators 2}
    (hp14 : ∀ m ∈ p, m < 14)
    (hend : applyRoute R p = standard 2 ∨ applyRoute R p = swappedStandard) :
    14 ∉ (p ++ [16, 15]) ∧ (p ++ [16, 15]).length = p.length + 2 ∧
    SacWalk (p ++ [16, 15]) ⟨2, R⟩ ⟨0, standard 0⟩ := by
  refine ⟨?_, by simp, ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rintro (hm | h16 | h15)
    · have := hp14 14 hm; omega
    · omega
    · omega
  · have hw1 := sacWalk_of_plainRoute hp14 R
    rcases hend with hstd | hswap
    · rw [hstd] at hw1; exact sacWalk_append hw1 sacWalk_standard2_16_15
    · rw [hswap] at hw1; exact sacWalk_append hw1 sacWalk_swapped2_16_15

end NoHelper
