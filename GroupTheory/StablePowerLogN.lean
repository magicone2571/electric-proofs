import Ext.StablePowerErasure

/-! Stable power erasure with growing rank.
Build the public Electric proofs project at ff0ab54 and run
lake env lean StablePowerLogN.lean from the project root.
This excerpt uses the public dependency names. -/

namespace Ext.StablePowerLogN

open AC Function Matrix HelperPowerBounds FibonacciBound
open Ext.RankedStableWalk Ext.StablePowerErasure

/-! ## Section 1: Arbitrary-Rank `S7` Cached-Marker Conjugation & Word Helpers -/

private theorem fg_map_of {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β) (a : α) :
    FreeGroup.map f (FreeGroup.of a) = FreeGroup.of (f a) := rfl

private theorem fg_map_comp {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (g : β → γ) (f : α → β) (w : FreeGroup α) :
    FreeGroup.map g (FreeGroup.map f w) = FreeGroup.map (g ∘ f) w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of a => rfl
  | inv_of a _ => simp [map_inv]
  | mul a b ha hb => simp [map_mul, ha, hb]

theorem sl_s7_conjPos {r : ℕ} {R : Relators r} {t c : Fin r} (htc : t ≠ c)
    {V : Word r} (hRc : R c = FreeGroup.of c * V) :
    SLStableWalkRanked 5 r ⟨r, R⟩ ⟨r, update R t (V * R t * V⁻¹)⟩ := by
  let R1 := update R t (R t * (R c)⁻¹)
  let R2 := update R1 t (R1 t)⁻¹
  let R3 := update R2 t (R2 t * (R2 c)⁻¹)
  let R4 := update R3 t (R3 t)⁻¹
  have s1 : SLStableStep ⟨r, R⟩ ⟨r, R1⟩ := .mulInv R t c htc
  have s2 : SLStableStep ⟨r, R1⟩ ⟨r, R2⟩ := .inv R1 t
  have s3 : SLStableStep ⟨r, R2⟩ ⟨r, R3⟩ := .mulInv R2 t c htc
  have s4 : SLStableStep ⟨r, R3⟩ ⟨r, R4⟩ := .inv R3 t
  have s5 : SLStableStep ⟨r, R4⟩ ⟨r, update R4 t ((FreeGroup.of c)⁻¹ * R4 t * FreeGroup.of c)⟩ :=
    .conjNeg R4 t c
  have h1c : R1 c = R c := update_of_ne htc.symm _ _
  have h2c : R2 c = R c := (update_of_ne htc.symm _ _).trans h1c
  have hfin : update R4 t ((FreeGroup.of c)⁻¹ * R4 t * FreeGroup.of c) =
      update R t (V * R t * V⁻¹) := by
    funext i
    by_cases hi : i = t
    · subst hi
      have h4t : R4 i = (R3 i)⁻¹ := update_self _ _ _
      have h3t : R3 i = R2 i * (R2 c)⁻¹ := update_self _ _ _
      have h2t : R2 i = (R1 i)⁻¹ := update_self _ _ _
      have h1t : R1 i = R i * (R c)⁻¹ := update_self _ _ _
      rw [update_self, update_self, h4t, h3t, h2t, h1t, h2c, hRc]
      simp only [mul_inv_rev, inv_inv]
      group
    · simp only [R4, R3, R2, R1, update_of_ne hi]
  rw [hfin] at s5
  exact .cons (le_refl r) s1 (.cons (le_refl r) s2 (.cons (le_refl r) s3
    (.cons (le_refl r) s4 (.cons (le_refl r) s5 (.nil (le_refl r))))))

theorem sl_s7_conjNeg {r : ℕ} {R : Relators r} {t c : Fin r} (htc : t ≠ c)
    {V : Word r} (hRc : R c = FreeGroup.of c * V) :
    SLStableWalkRanked 5 r ⟨r, R⟩ ⟨r, update R t (V⁻¹ * R t * V)⟩ := by
  let R1 := update R t (FreeGroup.of c * R t * (FreeGroup.of c)⁻¹)
  let R2 := update R1 t (R1 t * R1 c)
  let R3 := update R2 t (R2 t)⁻¹
  let R4 := update R3 t (R3 t * R3 c)
  have s1 : SLStableStep ⟨r, R⟩ ⟨r, R1⟩ := .conjPos R t c
  have s2 : SLStableStep ⟨r, R1⟩ ⟨r, R2⟩ := .mulPos R1 t c htc
  have s3 : SLStableStep ⟨r, R2⟩ ⟨r, R3⟩ := .inv R2 t
  have s4 : SLStableStep ⟨r, R3⟩ ⟨r, R4⟩ := .mulPos R3 t c htc
  have s5 : SLStableStep ⟨r, R4⟩ ⟨r, update R4 t (R4 t)⁻¹⟩ := .inv R4 t
  have h1c : R1 c = R c := update_of_ne htc.symm _ _
  have h2c : R2 c = R c := (update_of_ne htc.symm _ _).trans h1c
  have h3c : R3 c = R c := (update_of_ne htc.symm _ _).trans h2c
  have hfin : update R4 t (R4 t)⁻¹ = update R t (V⁻¹ * R t * V) := by
    funext i
    by_cases hi : i = t
    · subst hi
      have h4t : R4 i = R3 i * R3 c := update_self _ _ _
      have h3t : R3 i = (R2 i)⁻¹ := update_self _ _ _
      have h2t : R2 i = R1 i * R1 c := update_self _ _ _
      have h1t : R1 i = FreeGroup.of c * R i * (FreeGroup.of c)⁻¹ := update_self _ _ _
      rw [update_self, update_self, h4t, h3t, h2t, h1t, h3c, h1c, hRc]
      simp only [mul_inv_rev, inv_inv]
      group
    · simp only [R4, R3, R2, R1, update_of_ne hi]
  rw [hfin] at s5
  exact .cons (le_refl r) s1 (.cons (le_refl r) s2 (.cons (le_refl r) s3
    (.cons (le_refl r) s4 (.cons (le_refl r) s5 (.nil (le_refl r))))))

private theorem sl_rep_mulRight_val {r : ℕ} (i j : Fin r) (hij : i ≠ j) (s : Bool) (n : ℕ)
    (R : Relators r) :
    SLStableWalkRanked n r ⟨r, R⟩
      ⟨r, update R i (R i * (if s then R j else (R j)⁻¹) ^ n)⟩ := by
  induction n generalizing R with
  | zero => simpa [update_eq_self] using SLStableWalkRanked.nil (P := ⟨r, R⟩) (le_refl r)
  | succ n ih =>
    let D := if s then R j else (R j)⁻¹
    have h1 : SLStableWalkRanked 1 r ⟨r, R⟩ ⟨r, update R i (R i * D)⟩ := by
      cases s
      · exact .cons (le_refl r) (.mulInv R i j hij) (.nil (le_refl r))
      · exact .cons (le_refl r) (.mulPos R i j hij) (.nil (le_refl r))
    have hrest := ih (update R i (R i * D))
    have hDj : update R i (R i * D) j = R j := update_of_ne hij.symm _ _
    have hupdate : update (update R i (R i * D)) i
        (update R i (R i * D) i * (if s then update R i (R i * D) j else (update R i (R i * D) j)⁻¹) ^ n) =
        update R i (R i * D ^ (n + 1)) := by
      funext x
      by_cases hx : x = i
      · rw [hx, update_self, update_self, update_self, hDj]
        dsimp only [D]
        rw [pow_succ', mul_assoc]
      · rw [update_of_ne hx, update_of_ne hx, update_of_ne hx]
    rw [hupdate] at hrest
    have hcomb := slWalk_append h1 hrest
    rwa [Nat.add_comm 1 n] at hcomb

private theorem sl_rep_mulLeft {r : ℕ} (i j : Fin r) (hij : i ≠ j) (s : Bool) (n : ℕ)
    (R : Relators r) :
    SLStableWalkRanked (n + 2) r ⟨r, R⟩
      ⟨r, update R i ((if s then R j else (R j)⁻¹) ^ n * R i)⟩ := by
  have h1 : SLStableWalkRanked 1 r ⟨r, R⟩ ⟨r, update R i (R i)⁻¹⟩ :=
    .cons (le_refl r) (.inv R i) (.nil (le_refl r))
  have h2 := sl_rep_mulRight_val i j hij (!s) n (update R i (R i)⁻¹)
  let R2 := update (update R i (R i)⁻¹) i
    (update R i (R i)⁻¹ i * (if !s then update R i (R i)⁻¹ j else (update R i (R i)⁻¹ j)⁻¹) ^ n)
  have h3 : SLStableWalkRanked 1 r ⟨r, R2⟩ ⟨r, update R2 i (R2 i)⁻¹⟩ :=
    .cons (le_refl r) (.inv R2 i) (.nil (le_refl r))
  have hfin : update R2 i (R2 i)⁻¹ = update R i ((if s then R j else (R j)⁻¹) ^ n * R i) := by
    funext x
    by_cases hx : x = i
    · subst hx
      dsimp [R2]
      rw [update_self, update_self, update_self, update_of_ne hij.symm]
      cases s <;> simp [inv_pow]
    · dsimp [R2]; simp [update_of_ne hx]
  rw [hfin] at h3
  have hcomb := slWalk_append (slWalk_append h1 h2) h3
  have heq : 1 + n + 1 = n + 2 := by omega
  rwa [heq] at hcomb

private theorem stabilize_last_preserves {r : ℕ} (R : Relators r) (k : Fin (r + 1)) :
    AC.stabilize R (Fin.last r) (Fin.last r) k =
      if h : k.val < r then FreeGroup.map (Fin.last r).succAbove (R ⟨k.val, h⟩)
      else FreeGroup.of (Fin.last r) := by
  refine Fin.succAboveCases (Fin.last r) ?_ ?_ k
  · simp [AC.stabilize]
  · intro j
    have hj : j.val < r := j.isLt
    simp [AC.stabilize, hj]

private def liftRel (r m : ℕ) (hrm : r ≤ m) (R : Relators r) : Relators m :=
  fun k =>
    if hk : k.val < r then FreeGroup.map (Fin.castLE hrm) (R ⟨k.val, hk⟩)
    else FreeGroup.of k

private theorem sl_stab_to : ∀ (d m r : ℕ) (hd : r + d = m) (R : Relators r),
    SLStableWalkRanked d m ⟨r, R⟩ ⟨m, liftRel r m (by omega) R⟩
  | 0, m, r, hd, R => by
    subst hd
    have heq : liftRel r (r + 0) (le_refl r) R = R := by
      funext k
      have hk : k.val < r := k.isLt
      simp [liftRel, hk]
    rw [heq]
    exact .nil (le_refl r)
  | d + 1, m, r, hd, R => by
    have hrm : r ≤ m := by omega
    have hr1m : r + 1 ≤ m := by omega
    have hstep : SLStableWalkRanked 1 m ⟨r, R⟩
        ⟨r + 1, AC.stabilize R (Fin.last r) (Fin.last r)⟩ :=
      .cons hrm (.stabLast R) (.nil hr1m)
    have hih := sl_stab_to d m (r + 1) (by omega) (AC.stabilize R (Fin.last r) (Fin.last r))
    have hfn : liftRel (r + 1) m hr1m (AC.stabilize R (Fin.last r) (Fin.last r)) =
        liftRel r m hrm R := by
      funext k
      by_cases hk : k.val < r
      · have hk1 : k.val < r + 1 := by omega
        simp only [liftRel, hk, hk1, ↓reduceDIte]
        rw [stabilize_last_preserves R ⟨k.val, hk1⟩]
        simp only [hk, ↓reduceDIte, fg_map_comp]
        have hcomp : (Fin.castLE hr1m ∘ (Fin.last r).succAbove) = Fin.castLE hrm := by
          funext j; ext; simp
        rw [hcomp]
      · by_cases hk1 : k.val < r + 1
        · have hkr : k.val = r := by omega
          simp only [liftRel, hk, hk1, ↓reduceDIte]
          rw [stabilize_last_preserves R ⟨k.val, hk1⟩]
          simp only [hk, ↓reduceDIte, fg_map_of]
          congr 1; ext; simp [hkr]
        · simp [liftRel, hk, hk1]
    rw [hfn] at hih
    have happ := slWalk_append hstep hih
    simpa [Nat.add_comm 1 d] using happ

private theorem sl_destab_from_lift : ∀ (d r lo : ℕ) (hd : lo + d = r) (R : Relators lo),
    SLStableWalkRanked d r ⟨r, liftRel lo r (by omega) R⟩ ⟨lo, R⟩
  | 0, r, lo, hd, R => by
    subst hd
    have heq : liftRel lo (lo + 0) (le_refl lo) R = R := by
      funext k
      have hk : k.val < lo := k.isLt
      simp [liftRel, hk]
    rw [heq]
    exact .nil (le_refl lo)
  | d + 1, r, lo, hd, R => by
    cases r with
    | zero => omega
    | succ m =>
      have hlom : lo ≤ m := by omega
      have hlom1 : lo ≤ m + 1 := by omega
      have hstab : AC.stabilize (liftRel lo m hlom R) (Fin.last m) (Fin.last m) =
          liftRel lo (m + 1) hlom1 R := by
        funext k
        refine Fin.succAboveCases (Fin.last m) ?_ ?_ k
        · have hne : ¬ (Fin.last m).val < lo := by simp; omega
          simp only [AC.stabilize, liftRel, Fin.insertNth_apply_same]
          rw [dif_neg hne]
        · intro j
          simp only [AC.stabilize, Fin.insertNth_apply_succAbove]
          have hv : ((Fin.last m).succAbove j).val = j.val := by simp
          by_cases hj : j.val < lo
          · have hjs : ((Fin.last m).succAbove j).val < lo := by omega
            simp only [liftRel, hj, hjs, ↓reduceDIte, fg_map_comp]
            have hcomp : ((Fin.last m).succAbove ∘ Fin.castLE hlom) = Fin.castLE hlom1 := by
              funext x; ext; simp
            rw [hcomp]
            have harg : (⟨j.val, hj⟩ : Fin lo) = ⟨((Fin.last m).succAbove j).val, hjs⟩ := by
              ext; exact hv.symm
            rw [harg]
          · have hjs : ¬ ((Fin.last m).succAbove j).val < lo := by omega
            simp only [liftRel]
            rw [dif_neg hj, dif_neg hjs, fg_map_of]
      rw [← hstab]
      have hstep : SLStableWalkRanked 1 (m + 1)
          ⟨m + 1, AC.stabilize (liftRel lo m hlom R) (Fin.last m) (Fin.last m)⟩
          ⟨m, liftRel lo m hlom R⟩ :=
        .cons (le_refl (m + 1)) (.destab _ (Fin.last m) (Fin.last m)) (.nil (Nat.le_succ m))
      have hih := slWalk_mono_rank (Nat.le_succ m) (sl_destab_from_lift d m lo (by omega) R)
      simpa [Nat.add_comm 1 d] using slWalk_append hstep hih

/-! ## Section 2: `S7`-Cached Marker Ladder (`Θ(log N)` Unbounded-Rank, `O(h · N^{1/(h+1)})` Fixed-Rank) -/

private def stateR (h : ℕ) (r1 : Word (2 * h + 1)) (zFn cFn : ℕ → Word (2 * h + 1)) :
    Relators (2 * h + 1) := fun k =>
  if k.val = 0 then FreeGroup.of ⟨0, by omega⟩
  else if k.val = 1 then r1
  else if k.val < 2 + h then zFn (k.val - 2)
  else cFn (k.val - (2 + h))

private def altSign (j : ℕ) : ℤ := if j % 2 = 0 then 1 else -1

private def gxW (h : ℕ) : Word (2 * h + 1) := FreeGroup.of ⟨0, by omega⟩
private def gyW (h : ℕ) : Word (2 * h + 1) :=
  if hh : 1 ≤ h then FreeGroup.of ⟨1, by omega⟩ else 1
private def gzW (h j : ℕ) (hj : j < h) : Word (2 * h + 1) := FreeGroup.of ⟨2 + j, by omega⟩
private def gcW (h k : ℕ) (hk : k < h - 1) : Word (2 * h + 1) := FreeGroup.of ⟨2 + h + k, by omega⟩

private theorem stateR_x (h : ℕ) (r1 : Word (2 * h + 1)) (zFn cFn : ℕ → Word (2 * h + 1)) :
    stateR h r1 zFn cFn ⟨0, by omega⟩ = gxW h := by simp [stateR, gxW]

private theorem stateR_y (h : ℕ) (hh : 1 ≤ h) (r1 : Word (2 * h + 1))
    (zFn cFn : ℕ → Word (2 * h + 1)) :
    stateR h r1 zFn cFn ⟨1, by omega⟩ = r1 := by simp [stateR]

private theorem stateR_z (h : ℕ) (r1 : Word (2 * h + 1)) (zFn cFn : ℕ → Word (2 * h + 1))
    (j : ℕ) (hj : j < h) :
    stateR h r1 zFn cFn ⟨2 + j, by omega⟩ = zFn j := by
  simp only [stateR]
  have h0 : ¬ (2 + j = 0) := by omega
  have h1 : ¬ (2 + j = 1) := by omega
  have h2 : 2 + j < 2 + h := by omega
  rw [if_neg h0, if_neg h1, if_pos h2]
  simp

private theorem stateR_c (h : ℕ) (r1 : Word (2 * h + 1)) (zFn cFn : ℕ → Word (2 * h + 1))
    (m : ℕ) (hm : m < h - 1) :
    stateR h r1 zFn cFn ⟨2 + h + m, by omega⟩ = cFn m := by
  simp only [stateR]
  have h0 : ¬ (2 + h + m = 0) := by omega
  have h1 : ¬ (2 + h + m = 1) := by omega
  have h2 : ¬ (2 + h + m < 2 + h) := by omega
  rw [if_neg h0, if_neg h1, if_neg h2]
  simp

private theorem update_stateR_y (h : ℕ) (hh : 1 ≤ h) (r1 w : Word (2 * h + 1))
    (zFn cFn : ℕ → Word (2 * h + 1)) :
    update (stateR h r1 zFn cFn) ⟨1, by omega⟩ w = stateR h w zFn cFn := by
  funext k
  by_cases hk1 : k = ⟨1, by omega⟩
  · subst hk1; rw [update_self, stateR_y h hh]
  · have hne : k.val ≠ 1 := fun hval => hk1 (Fin.ext hval)
    rw [update_of_ne hk1]
    simp [stateR, hne]

private theorem update_stateR_z (h : ℕ) (r1 : Word (2 * h + 1)) (zFn cFn : ℕ → Word (2 * h + 1))
    (j : ℕ) (hj : j < h) (w : Word (2 * h + 1)) :
    update (stateR h r1 zFn cFn) ⟨2 + j, by omega⟩ w =
      stateR h r1 (fun t => if t = j then w else zFn t) cFn := by
  funext k
  by_cases hkz : k = ⟨2 + j, by omega⟩
  · subst hkz
    rw [update_self, stateR_z h r1 _ cFn j hj]
    simp
  · rw [update_of_ne hkz]
    by_cases hk0 : k.val = 0
    · simp [stateR, hk0]
    · by_cases hk1 : k.val = 1
      · simp [stateR, hk1]
      · by_cases hlt : k.val < 2 + h
        · have htne : k.val - 2 ≠ j := fun hval => hkz (Fin.ext (by have := k.isLt; dsimp at hval ⊢; omega))
          simp only [stateR]
          rw [if_neg hk0, if_neg hk1, if_pos hlt, if_neg hk0, if_neg hk1, if_pos hlt, if_neg htne]
        · simp [stateR, hk0, hk1, hlt]

private theorem update_stateR_c (h : ℕ) (r1 : Word (2 * h + 1)) (zFn cFn : ℕ → Word (2 * h + 1))
    (m : ℕ) (hm : m < h - 1) (w : Word (2 * h + 1)) :
    update (stateR h r1 zFn cFn) ⟨2 + h + m, by omega⟩ w =
      stateR h r1 zFn (fun t => if t = m then w else cFn t) := by
  funext k
  by_cases hkc : k = ⟨2 + h + m, by omega⟩
  · subst hkc
    rw [update_self, stateR_c h r1 zFn _ m hm]
    simp
  · rw [update_of_ne hkc]
    by_cases hk0 : k.val = 0
    · simp [stateR, hk0]
    · by_cases hk1 : k.val = 1
      · simp [stateR, hk1]
      · by_cases hlt : k.val < 2 + h
        · simp [stateR, hk0, hk1, hlt]
        · have htne : k.val - (2 + h) ≠ m := fun hval => hkc (Fin.ext (by have := k.isLt; dsimp at hval ⊢; omega))
          simp only [stateR]
          rw [if_neg hk0, if_neg hk1, if_neg hlt, if_neg hk0, if_neg hk1, if_neg hlt, if_neg htne]

private def markerW (B h : ℕ) : ℕ → Word (2 * h + 1)
  | 0 => if _ : 0 < h then FreeGroup.of ⟨2, by omega⟩ else 1
  | j + 1 => if _ : j + 1 < h then (markerW B h j)⁻¹ ^ B * FreeGroup.of ⟨2 + (j + 1), by omega⟩ else 1

private theorem markerW_zero (B h : ℕ) (hh : 1 ≤ h) :
    markerW B h 0 = FreeGroup.of ⟨2, by omega⟩ := by
  have h0h : 0 < h := by omega
  simp [markerW, h0h]

private theorem markerW_succ (B h j : ℕ) (hj : j + 1 < h) :
    markerW B h (j + 1) = (markerW B h j)⁻¹ ^ B * FreeGroup.of ⟨2 + (j + 1), by omega⟩ := by
  simp [markerW, hj]

private def powW (B h j : ℕ) : Word (2 * h + 1) :=
  markerW B h j * (gxW h) ^ (altSign j * (B : ℤ) ^ (j + 1))

private theorem conjByM_walk {B h : ℕ} (hh : 1 ≤ h) {rels : Relators (2 * h + 1)}
    (hc : ∀ k (hk : k < h - 1), rels ⟨2 + h + k, by omega⟩ = gcW h k hk * markerW B h (k + 1))
    (t : Fin (2 * h + 1)) (ht : t.val < 2 + h) (j : ℕ) (hj : j < h) (sgn : Bool) :
    ∃ d : ℕ, d ≤ 5 ∧ SLStableWalkRanked d (2 * h + 1) ⟨2 * h + 1, rels⟩
      ⟨2 * h + 1, update rels t (if sgn then markerW B h j * rels t * (markerW B h j)⁻¹
                                else (markerW B h j)⁻¹ * rels t * markerW B h j)⟩ := by
  by_cases hj0 : j = 0
  · subst hj0
    have hm0 := markerW_zero B h hh
    refine ⟨1, by omega, ?_⟩
    cases sgn
    · simpa [hm0] using SLStableWalkRanked.cons (le_refl (2 * h + 1))
        (.conjNeg rels t ⟨2, by omega⟩) (.nil (le_refl (2 * h + 1)))
    · simpa [hm0] using SLStableWalkRanked.cons (le_refl (2 * h + 1))
        (.conjPos rels t ⟨2, by omega⟩) (.nil (le_refl (2 * h + 1)))
  · have hjm : j - 1 < h - 1 := by omega
    have hj_eq : j - 1 + 1 = j := by omega
    have hRc := hc (j - 1) hjm
    rw [hj_eq] at hRc
    have htc : t ≠ ⟨2 + h + (j - 1), by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    refine ⟨5, le_refl 5, ?_⟩
    cases sgn
    · simpa using sl_s7_conjNeg htc hRc
    · simpa using sl_s7_conjPos htc hRc

private def zCleanFn (h : ℕ) : ℕ → Word (2 * h + 1) :=
  fun j => if hj : j < h then gzW h j hj else 1

private def cCleanFn (h : ℕ) : ℕ → Word (2 * h + 1) :=
  fun k => if hk : k < h - 1 then gcW h k hk else 1

private def zBuildMFn (B h u : ℕ) : ℕ → Word (2 * h + 1) :=
  fun j => if j ≤ u then markerW B h j else zCleanFn h j

private def cLoadedFn (B h u : ℕ) : ℕ → Word (2 * h + 1) :=
  fun k => if hk : k < h - 1 then (if k < u then gcW h k hk * markerW B h (k + 1) else gcW h k hk) else 1

private theorem liftRel_shear_eq_stateR (h N : ℕ) (hh : 1 ≤ h) :
    liftRel 2 (2 * h + 1) (by omega) (shearPair N) =
      stateR h (gyW h * (gxW h) ^ N) (zCleanFn h) (cCleanFn h) := by
  funext k
  by_cases hk0 : k.val = 0
  · simp [liftRel, stateR, shearPair, hk0, Fin.castLE]
  · by_cases hk1 : k.val = 1
    · have hk2 : k.val < 2 := by omega
      have harg : (⟨k.val, hk2⟩ : Fin 2) = 1 := Fin.ext hk1
      simp only [liftRel, dif_pos hk2, harg, shearPair, stateR, if_neg hk0, if_pos hk1,
        gyW, dif_pos hh, gxW]
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_pow, fg_map_of, fg_map_of]
      rfl
    · have hk2 : ¬ k.val < 2 := by omega
      simp only [liftRel, stateR, dif_neg hk2, if_neg hk0, if_neg hk1]
      by_cases hlt : k.val < 2 + h
      · simp only [hlt, ↓reduceIte, zCleanFn]
        have hksub : k.val - 2 < h := by omega
        simp only [hksub, ↓reduceDIte, gzW]
        have hkv : 2 ≤ k.val := by omega
        congr 1; ext; dsimp; omega
      · simp only [hlt, ↓reduceIte, cCleanFn]
        have hkv : 2 + h ≤ k.val := by omega
        have hksub : k.val - (2 + h) < h - 1 := by have := k.isLt; omega
        simp only [hksub, ↓reduceDIte, gcW]
        congr 1; ext; dsimp; omega

private theorem buildM_loop (B h : ℕ) (hh : 1 ≤ h) (r1 : Word (2 * h + 1))
    (cFn : ℕ → Word (2 * h + 1)) :
    ∀ u (_hu : u < h),
      SLStableWalkRanked ((B + 2) * u) (2 * h + 1)
        ⟨2 * h + 1, stateR h r1 (zCleanFn h) cFn⟩
        ⟨2 * h + 1, stateR h r1 (zBuildMFn B h u) cFn⟩
  | 0, _ => by
    have heq : zBuildMFn B h 0 = zCleanFn h := by
      funext j
      by_cases hj0 : j = 0
      · subst hj0
        have h0h : 0 < h := by omega
        simp [zBuildMFn, zCleanFn, markerW_zero B h hh, gzW, h0h]
      · simp [zBuildMFn, hj0]
    rw [heq, Nat.mul_zero]
    exact .nil (le_refl (2 * h + 1))
  | u + 1, hu => by
    have ih := buildM_loop B h hh r1 cFn u (by omega)
    let S_u := stateR h r1 (zBuildMFn B h u) cFn
    have hzu1_ne : (⟨2 + (u + 1), by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + u, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1
    have hstep := sl_rep_mulLeft ⟨2 + (u + 1), by omega⟩ ⟨2 + u, by omega⟩ hzu1_ne false B S_u
    have hupd : update S_u ⟨2 + (u + 1), by omega⟩
        ((if false then S_u ⟨2 + u, by omega⟩ else (S_u ⟨2 + u, by omega⟩)⁻¹) ^ B *
          S_u ⟨2 + (u + 1), by omega⟩) =
        stateR h r1 (zBuildMFn B h (u + 1)) cFn := by
      have hzu : S_u ⟨2 + u, by omega⟩ = markerW B h u := by
        dsimp [S_u]; rw [stateR_z h r1 (zBuildMFn B h u) cFn u (by omega)]
        simp [zBuildMFn]
      have hzu1 : S_u ⟨2 + (u + 1), by omega⟩ = gzW h (u + 1) hu := by
        dsimp [S_u]; rw [stateR_z h r1 (zBuildMFn B h u) cFn (u + 1) hu]
        simp [zBuildMFn, zCleanFn, hu]
      have hbool : (if false then S_u ⟨2 + u, by omega⟩ else (S_u ⟨2 + u, by omega⟩)⁻¹) ^ B *
          S_u ⟨2 + (u + 1), by omega⟩ = markerW B h (u + 1) := by
        rw [if_neg Bool.false_ne_true, hzu, hzu1, markerW_succ B h u hu]; rfl
      rw [hbool, update_stateR_z h r1 (zBuildMFn B h u) cFn (u + 1) hu (markerW B h (u + 1))]
      congr 1; funext t
      by_cases ht : t = u + 1
      · subst ht; simp [zBuildMFn]
      · simp [zBuildMFn, ht, (show t ≤ u + 1 ↔ t ≤ u by omega)]
    rw [hupd] at hstep
    have hcomb := slWalk_append ih hstep
    have heq : (B + 2) * u + (B + 2) = (B + 2) * (u + 1) := by ring
    rwa [heq] at hcomb

private theorem copyC_loop (B h : ℕ) (hh : 1 ≤ h) (r1 : Word (2 * h + 1)) :
    ∀ u (_hu : u ≤ h - 1),
      SLStableWalkRanked u (2 * h + 1)
        ⟨2 * h + 1, stateR h r1 (zBuildMFn B h (h - 1)) (cCleanFn h)⟩
        ⟨2 * h + 1, stateR h r1 (zBuildMFn B h (h - 1)) (cLoadedFn B h u)⟩
  | 0, _ => by
    have heq : cLoadedFn B h 0 = cCleanFn h := by
      funext k
      by_cases hk : k < h - 1 <;> simp [cLoadedFn, cCleanFn, hk]
    rw [heq]
    exact .nil (le_refl (2 * h + 1))
  | u + 1, hu => by
    have ih := copyC_loop B h hh r1 u (by omega)
    let S_u := stateR h r1 (zBuildMFn B h (h - 1)) (cLoadedFn B h u)
    have hcz : (⟨2 + h + u, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + (u + 1), by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    have hstep : SLStableWalkRanked 1 (2 * h + 1) ⟨2 * h + 1, S_u⟩
        ⟨2 * h + 1, update S_u ⟨2 + h + u, by omega⟩ (S_u ⟨2 + h + u, by omega⟩ * S_u ⟨2 + (u + 1), by omega⟩)⟩ :=
      .cons (le_refl (2 * h + 1)) (.mulPos S_u ⟨2 + h + u, by omega⟩ ⟨2 + (u + 1), by omega⟩ hcz)
        (.nil (le_refl (2 * h + 1)))
    have hupd : update S_u ⟨2 + h + u, by omega⟩
        (S_u ⟨2 + h + u, by omega⟩ * S_u ⟨2 + (u + 1), by omega⟩) =
        stateR h r1 (zBuildMFn B h (h - 1)) (cLoadedFn B h (u + 1)) := by
      have hcu : S_u ⟨2 + h + u, by omega⟩ = gcW h u (by omega) := by
        dsimp [S_u]; rw [stateR_c h r1 _ (cLoadedFn B h u) u (by omega)]
        simp [cLoadedFn, (by omega : u < h - 1)]
      have hzu1 : S_u ⟨2 + (u + 1), by omega⟩ = markerW B h (u + 1) := by
        dsimp [S_u]; rw [stateR_z h r1 (zBuildMFn B h (h - 1)) _ (u + 1) (by omega)]
        simp [zBuildMFn, (by omega : u + 1 ≤ h - 1)]
      rw [hcu, hzu1, update_stateR_c h r1 (zBuildMFn B h (h - 1)) (cLoadedFn B h u) u (by omega)]
      congr 1; funext k
      by_cases hk : k < h - 1
      · by_cases hku : k = u
        · subst hku; simp [cLoadedFn, hk]
        · have heq_lt : (k < u + 1) ↔ (k < u) := by omega
          simp [cLoadedFn, hk, hku, heq_lt]
      · have hku : k ≠ u := by omega
        simp [cLoadedFn, hk, hku]
    rw [hupd] at hstep
    exact slWalk_append ih hstep

private theorem unwindM_loop (B h : ℕ) (hh : 1 ≤ h) (r1 : Word (2 * h + 1))
    (cFn : ℕ → Word (2 * h + 1)) :
    ∀ u (_hu : u < h),
      SLStableWalkRanked ((B + 2) * u) (2 * h + 1)
        ⟨2 * h + 1, stateR h r1 (zBuildMFn B h u) cFn⟩
        ⟨2 * h + 1, stateR h r1 (zCleanFn h) cFn⟩
  | 0, _ => by
    have heq : zBuildMFn B h 0 = zCleanFn h := by
      funext j
      by_cases hj0 : j = 0
      · subst hj0
        have h0h : 0 < h := by omega
        simp [zBuildMFn, zCleanFn, markerW_zero B h hh, gzW, h0h]
      · simp [zBuildMFn, hj0]
    rw [heq, Nat.mul_zero]
    exact .nil (le_refl (2 * h + 1))
  | u + 1, hu => by
    let S_u1 := stateR h r1 (zBuildMFn B h (u + 1)) cFn
    have hzu1_ne : (⟨2 + (u + 1), by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + u, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1
    have hstep := sl_rep_mulLeft ⟨2 + (u + 1), by omega⟩ ⟨2 + u, by omega⟩ hzu1_ne true B S_u1
    have hupd : update S_u1 ⟨2 + (u + 1), by omega⟩
        ((if true then S_u1 ⟨2 + u, by omega⟩ else (S_u1 ⟨2 + u, by omega⟩)⁻¹) ^ B *
          S_u1 ⟨2 + (u + 1), by omega⟩) =
        stateR h r1 (zBuildMFn B h u) cFn := by
      have hzu : S_u1 ⟨2 + u, by omega⟩ = markerW B h u := by
        dsimp [S_u1]; rw [stateR_z h r1 _ cFn u (by omega)]
        simp [zBuildMFn, (by omega : u ≤ u + 1)]
      have hzu1 : S_u1 ⟨2 + (u + 1), by omega⟩ =
          (markerW B h u)⁻¹ ^ B * gzW h (u + 1) hu := by
        dsimp [S_u1]; rw [stateR_z h r1 _ cFn (u + 1) hu]
        simp [zBuildMFn, markerW_succ B h u hu, gzW]
      have hbool : (if true then S_u1 ⟨2 + u, by omega⟩ else (S_u1 ⟨2 + u, by omega⟩)⁻¹) ^ B *
          S_u1 ⟨2 + (u + 1), by omega⟩ = gzW h (u + 1) hu := by
        rw [if_pos rfl, hzu, hzu1, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
      rw [hbool, update_stateR_z h r1 (zBuildMFn B h (u + 1)) cFn (u + 1) hu (gzW h (u + 1) hu)]
      congr 1; funext t
      by_cases ht : t = u + 1
      · subst ht; simp [zBuildMFn, zCleanFn, hu]
      · simp [zBuildMFn, ht, (show t ≤ u + 1 ↔ t ≤ u by omega)]
    rw [hupd] at hstep
    have ih := unwindM_loop B h hh r1 cFn u (by omega)
    have hcomb := slWalk_append hstep ih
    have heq : B + 2 + (B + 2) * u = (B + 2) * (u + 1) := by ring
    rwa [heq] at hcomb

private theorem phase1_walk (B h N : ℕ) (hh : 1 ≤ h) :
    SLStableWalkRanked ((2 * B + 5) * (h - 1) + (2 * h - 1)) (2 * h + 1)
      ⟨2, shearPair N⟩
      ⟨2 * h + 1, stateR h (gyW h * (gxW h) ^ N) (zCleanFn h) (cLoadedFn B h (h - 1))⟩ := by
  have hstab := sl_stab_to (2 * h - 1) (2 * h + 1) 2 (by omega) (shearPair N)
  rw [liftRel_shear_eq_stateR h N hh] at hstab
  have hb := buildM_loop B h hh (gyW h * (gxW h) ^ N) (cCleanFn h) (h - 1) (by omega)
  have hc := copyC_loop B h hh (gyW h * (gxW h) ^ N) (h - 1) (le_refl _)
  have hu := unwindM_loop B h hh (gyW h * (gxW h) ^ N) (cLoadedFn B h (h - 1)) (h - 1) (by omega)
  have hcomb := slWalk_append hstab (slWalk_append hb (slWalk_append hc hu))
  have heq : 2 * h - 1 + ((B + 2) * (h - 1) + (h - 1 + (B + 2) * (h - 1))) =
      (2 * B + 5) * (h - 1) + (2 * h - 1) := by ring
  rwa [heq] at hcomb

/-! ### Phase 2: Build Cached Power Ladder `H_j` -/

private theorem altSign_zero : altSign 0 = 1 := rfl

private theorem altSign_succ (j : ℕ) : altSign (j + 1) = - altSign j := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · have : (j + 1) % 2 = 1 := by omega
    simp [h0, this]
  · have : (j + 1) % 2 = 0 := by omega
    simp [h1, this]

private theorem altSign_mul_self (j : ℕ) : altSign j * altSign j = 1 := by
  simp only [altSign]
  rcases Nat.mod_two_eq_zero_or_one j with h0 | h1
  · simp [h0]
  · simp [h1]

private def zPowFn (B h upto : ℕ) : ℕ → Word (2 * h + 1) :=
  fun j => if j < upto then powW B h j else zCleanFn h j

private theorem zPowFn_zero (B h : ℕ) : zPowFn B h 0 = zCleanFn h := by
  funext j; simp [zPowFn]

private theorem cLoaded_all {B h : ℕ} {r1 : Word (2 * h + 1)} {zFn : ℕ → Word (2 * h + 1)}
    (k : ℕ) (hk : k < h - 1) :
    stateR h r1 zFn (cLoadedFn B h (h - 1)) ⟨2 + h + k, by omega⟩ =
      gcW h k hk * markerW B h (k + 1) := by
  rw [stateR_c h r1 zFn (cLoadedFn B h (h - 1)) k hk]
  simp [cLoadedFn, hk]

private theorem phase2_rep_step {B h u : ℕ} (hh : 1 ≤ h) (hu : u + 1 < h)
    (r1 : Word (2 * h + 1)) (zFn : ℕ → Word (2 * h + 1)) (hz : zFn u = powW B h u) :
    ∀ (t : ℕ) (w : Word (2 * h + 1)),
      ∃ d, d ≤ 6 * t ∧
        SLStableWalkRanked d (2 * h + 1)
          ⟨2 * h + 1, stateR h r1 (fun j => if j = u + 1 then w else zFn j) (cLoadedFn B h (h - 1))⟩
          ⟨2 * h + 1, stateR h r1
            (fun j => if j = u + 1 then
              (markerW B h u)⁻¹ ^ t * w * (gxW h) ^ (- altSign u * (B : ℤ) ^ (u + 1) * (t : ℤ))
            else zFn j) (cLoadedFn B h (h - 1))⟩
  | 0, w => by
    refine ⟨0, by omega, ?_⟩
    simp only [pow_zero, one_mul, Int.ofNat_zero, mul_zero, zpow_zero, mul_one]
    exact .nil (le_refl (2 * h + 1))
  | t + 1, w => by
    obtain ⟨d1, hd1, hw1⟩ := phase2_rep_step hh hu r1 zFn hz t w
    let S1 := stateR h r1
      (fun j => if j = u + 1 then
        (markerW B h u)⁻¹ ^ t * w * (gxW h) ^ (- altSign u * (B : ℤ) ^ (u + 1) * (t : ℤ))
      else zFn j) (cLoadedFn B h (h - 1))
    have hne : (⟨2 + (u + 1), by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + u, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1
    have hmul : SLStableWalkRanked 1 (2 * h + 1) ⟨2 * h + 1, S1⟩
        ⟨2 * h + 1, update S1 ⟨2 + (u + 1), by omega⟩
          (S1 ⟨2 + (u + 1), by omega⟩ * (S1 ⟨2 + u, by omega⟩)⁻¹)⟩ :=
      .cons (le_refl (2 * h + 1)) (.mulInv S1 ⟨2 + (u + 1), by omega⟩ ⟨2 + u, by omega⟩ hne)
        (.nil (le_refl (2 * h + 1)))
    let S2 := update S1 ⟨2 + (u + 1), by omega⟩
      (S1 ⟨2 + (u + 1), by omega⟩ * (S1 ⟨2 + u, by omega⟩)⁻¹)
    have hc2 : ∀ k (hk : k < h - 1),
        S2 ⟨2 + h + k, by omega⟩ = gcW h k hk * markerW B h (k + 1) := by
      intro k hk
      have hne_c : (⟨2 + h + k, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + (u + 1), by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; simp at h1; omega
      dsimp [S2]; rw [update_of_ne hne_c]; exact cLoaded_all k hk
    obtain ⟨dc, hdc, hconj⟩ :=
      conjByM_walk hh hc2 ⟨2 + (u + 1), by omega⟩ (by dsimp; omega) u (by omega) false
    have hcomb := slWalk_append hw1 (slWalk_append hmul hconj)
    refine ⟨d1 + (1 + dc), by omega, ?_⟩
    have hfin : update S2 ⟨2 + (u + 1), by omega⟩
        (if false then markerW B h u * S2 ⟨2 + (u + 1), by omega⟩ * (markerW B h u)⁻¹
         else (markerW B h u)⁻¹ * S2 ⟨2 + (u + 1), by omega⟩ * markerW B h u) =
        stateR h r1
          (fun j => if j = u + 1 then
            (markerW B h u)⁻¹ ^ (t + 1) * w * (gxW h) ^ (- altSign u * (B : ℤ) ^ (u + 1) * ((t + 1 : ℕ) : ℤ))
          else zFn j) (cLoadedFn B h (h - 1)) := by
      have hs1u : S1 ⟨2 + u, by omega⟩ = powW B h u := by
        dsimp [S1]; rw [stateR_z h r1 _ _ u (by omega)]
        simp [hz]
      have hs1u1 : S1 ⟨2 + (u + 1), by omega⟩ =
          (markerW B h u)⁻¹ ^ t * w * (gxW h) ^ (- altSign u * (B : ℤ) ^ (u + 1) * (t : ℤ)) := by
        dsimp [S1]; rw [stateR_z h r1 _ _ (u + 1) hu]; simp
      have hs2u1 : S2 ⟨2 + (u + 1), by omega⟩ = S1 ⟨2 + (u + 1), by omega⟩ * (powW B h u)⁻¹ := by
        dsimp [S2]; rw [update_self, hs1u]
      rw [if_neg Bool.false_ne_true, hs2u1, hs1u1]
      dsimp [S2]; rw [hs1u]
      rw [update_idem, update_stateR_z h r1 _ _ (u + 1) hu]
      congr 1; funext j
      by_cases hj : j = u + 1
      · subst hj; simp only [↓reduceIte]
        unfold powW
        rw [mul_inv_rev, ← zpow_neg]
        have hexp : - altSign u * (B : ℤ) ^ (u + 1) * (t : ℤ) + -(altSign u * (B : ℤ) ^ (u + 1)) =
            - altSign u * (B : ℤ) ^ (u + 1) * ((t + 1 : ℕ) : ℤ) := by
          push_cast; ring
        have hpow_succ : (markerW B h u)⁻¹ ^ (t + 1) = (markerW B h u)⁻¹ * (markerW B h u)⁻¹ ^ t := by
          rw [pow_succ']
        rw [hpow_succ]
        group
      · simp [hj]
    rwa [hfin] at hcomb

private theorem phase2_loop (B h : ℕ) (hh : 1 ≤ h) (r1 : Word (2 * h + 1)) :
    ∀ u (_hu : u ≤ h),
      ∃ d, d ≤ 6 * B * u ∧
        SLStableWalkRanked d (2 * h + 1)
          ⟨2 * h + 1, stateR h r1 (zCleanFn h) (cLoadedFn B h (h - 1))⟩
          ⟨2 * h + 1, stateR h r1 (zPowFn B h u) (cLoadedFn B h (h - 1))⟩
  | 0, _ => by
    refine ⟨0, by omega, ?_⟩
    rw [zPowFn_zero]; exact .nil (le_refl (2 * h + 1))
  | 1, hu => by
    let S0 := stateR h r1 (zCleanFn h) (cLoadedFn B h (h - 1))
    have hne : (⟨2, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨0, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1
    have hstep := sl_rep_mulRight_val ⟨2, by omega⟩ ⟨0, by omega⟩ hne true B S0
    have hupd : update S0 ⟨2, by omega⟩
        (S0 ⟨2, by omega⟩ * (if true then S0 ⟨0, by omega⟩ else (S0 ⟨0, by omega⟩)⁻¹) ^ B) =
        stateR h r1 (zPowFn B h 1) (cLoadedFn B h (h - 1)) := by
      have hz0 : S0 ⟨2, by omega⟩ = markerW B h 0 := by
        dsimp [S0]; rw [stateR_z h r1 _ _ 0 (by omega)]
        simp [zCleanFn, (by omega : 0 < h), markerW_zero B h hh, gzW]
      have hx0 : S0 ⟨0, by omega⟩ = gxW h := stateR_x h r1 _ _
      rw [if_pos rfl, hz0, hx0, update_stateR_z h r1 _ _ 0 (by omega)]
      congr 1; funext j
      by_cases hj : j = 0
      · subst hj; simp [zPowFn, powW, altSign_zero]
      · simp [zPowFn, hj, (show j < 1 ↔ j = 0 by omega)]
    rw [hupd] at hstep
    exact ⟨B, by omega, hstep⟩
  | u + 2, hu => by
    obtain ⟨d1, hd1, hw1⟩ := phase2_loop B h hh r1 (u + 1) (by omega)
    have hzMid_eq : (fun j => if j = u + 1 then gzW h (u + 1) (by omega) else zPowFn B h (u + 1) j) =
        zPowFn B h (u + 1) := by
      funext j
      by_cases hj : j = u + 1
      · subst hj; simp [zPowFn, zCleanFn, (by omega : u + 1 < h)]
      · simp [hj]
    have hz_prev : zPowFn B h (u + 1) u = powW B h u := by simp [zPowFn]
    obtain ⟨d2, hd2, hw2⟩ :=
      phase2_rep_step hh (by omega : u + 1 < h) r1 (zPowFn B h (u + 1)) hz_prev B (gzW h (u + 1) (by omega))
    rw [hzMid_eq] at hw2
    have hcomb := slWalk_append hw1 hw2
    have heq_fn : (fun j => if j = u + 1 then
        (markerW B h u)⁻¹ ^ B * gzW h (u + 1) (by omega) *
          (gxW h) ^ (- altSign u * (B : ℤ) ^ (u + 1) * (B : ℤ))
        else zPowFn B h (u + 1) j) = zPowFn B h (u + 2) := by
      funext j
      by_cases hj : j = u + 1
      · subst hj; simp only [↓reduceIte, zPowFn, (by omega : u + 1 < u + 2)]
        unfold powW
        dsimp [gzW]
        rw [← markerW_succ B h u (by omega), altSign_succ u]
        have hexp : - altSign u * (B : ℤ) ^ (u + 1) * (B : ℤ) = - altSign u * (B : ℤ) ^ (u + 1 + 1) := by
          rw [pow_succ]; ring
        rw [hexp]
      · simp [zPowFn, hj, (show j < u + 2 ↔ j < u + 1 by omega)]
    rw [heq_fn] at hcomb
    refine ⟨d1 + d2, ?_, hcomb⟩
    have : 6 * B * (u + 1) + 6 * B = 6 * B * (u + 2) := by ring
    omega

/-! ### Phase 3: Top-Down Base-`B` Erasure Using `H_j` -/

private def digitAt (N B j : ℕ) : ℕ := (N % B ^ (j + 2)) / B ^ (j + 1)
private def pushedExp (N B j : ℕ) : ℤ := - altSign j * (digitAt N B j : ℤ)

private def segProd (B h N : ℕ) : ℕ → ℕ → Word (2 * h + 1)
  | _, 0 => 1
  | a, len + 1 => (markerW B h a) ^ (pushedExp N B a) * segProd B h N (a + 1) len

private theorem segProd_snoc (B h N a : ℕ) :
    ∀ len, segProd B h N a (len + 1) =
      segProd B h N a len * (markerW B h (a + len)) ^ (pushedExp N B (a + len))
  | 0 => by simp [segProd]
  | len + 1 => by
    calc segProd B h N a (len + 2)
        = (markerW B h a) ^ (pushedExp N B a) * segProd B h N (a + 1) (len + 1) := rfl
      _ = (markerW B h a) ^ (pushedExp N B a) *
            (segProd B h N (a + 1) len * (markerW B h (a + 1 + len)) ^ (pushedExp N B (a + 1 + len))) := by
          rw [segProd_snoc B h N (a + 1) len]
      _ = segProd B h N a (len + 1) * (markerW B h (a + (len + 1))) ^ (pushedExp N B (a + (len + 1))) := by
          simp only [segProd, mul_assoc, (by omega : a + 1 + len = a + (len + 1))]

private theorem phase3_even_rep {B h j : ℕ} (hh : 1 ≤ h) (hj : j < h) (hpar : j % 2 = 0)
    (W0 : Word (2 * h + 1)) :
    ∀ (t : ℕ), ∃ d, d ≤ 6 * t ∧
      SLStableWalkRanked d (2 * h + 1)
        ⟨2 * h + 1, stateR h W0 (zPowFn B h h) (cLoadedFn B h (h - 1))⟩
        ⟨2 * h + 1, stateR h ((markerW B h j)⁻¹ ^ t * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (t : ℤ))))
          (zPowFn B h h) (cLoadedFn B h (h - 1))⟩
  | 0 => by
    refine ⟨0, by omega, ?_⟩
    simp only [pow_zero, one_mul, Int.ofNat_zero, mul_zero, neg_zero, zpow_zero, mul_one]
    exact .nil (le_refl (2 * h + 1))
  | t + 1 => by
    obtain ⟨d1, hd1, hw1⟩ := phase3_even_rep hh hj hpar W0 t
    let Wt := (markerW B h j)⁻¹ ^ t * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (t : ℤ)))
    let S1 := stateR h Wt (zPowFn B h h) (cLoadedFn B h (h - 1))
    have hne : (⟨1, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + j, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    have hmul : SLStableWalkRanked 1 (2 * h + 1) ⟨2 * h + 1, S1⟩
        ⟨2 * h + 1, update S1 ⟨1, by omega⟩ (S1 ⟨1, by omega⟩ * (S1 ⟨2 + j, by omega⟩)⁻¹)⟩ :=
      .cons (le_refl (2 * h + 1)) (.mulInv S1 ⟨1, by omega⟩ ⟨2 + j, by omega⟩ hne)
        (.nil (le_refl (2 * h + 1)))
    let S2 := update S1 ⟨1, by omega⟩ (S1 ⟨1, by omega⟩ * (S1 ⟨2 + j, by omega⟩)⁻¹)
    have hc2 : ∀ k (hk : k < h - 1),
        S2 ⟨2 + h + k, by omega⟩ = gcW h k hk * markerW B h (k + 1) := by
      intro k hk
      have hne_c : (⟨2 + h + k, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; simp at h1; omega
      dsimp [S2]; rw [update_of_ne hne_c]; exact cLoaded_all k hk
    obtain ⟨dc, hdc, hconj⟩ :=
      conjByM_walk hh hc2 ⟨1, by omega⟩ (by dsimp; omega) j hj false
    have hcomb := slWalk_append hw1 (slWalk_append hmul hconj)
    refine ⟨d1 + (1 + dc), by omega, ?_⟩
    have hs1y : S1 ⟨1, by omega⟩ = Wt := stateR_y h hh Wt _ _
    have hs1z : S1 ⟨2 + j, by omega⟩ = powW B h j := by
      dsimp [S1]; rw [stateR_z h Wt _ _ j hj]; simp [zPowFn, hj]
    have hS2_eq : S2 = stateR h (Wt * (powW B h j)⁻¹) (zPowFn B h h) (cLoadedFn B h (h - 1)) := by
      dsimp [S2]; rw [hs1y, hs1z]; exact update_stateR_y h hh Wt _ _ _
    have hs2y : S2 ⟨1, by omega⟩ = Wt * (powW B h j)⁻¹ := by
      dsimp [S2]; rw [update_self, hs1y, hs1z]
    rw [if_neg Bool.false_ne_true, hs2y, hS2_eq, update_stateR_y h hh] at hcomb
    have halt : altSign j = 1 := by simp [altSign, hpar]
    have hword : (markerW B h j)⁻¹ * (Wt * (powW B h j)⁻¹) * markerW B h j =
        (markerW B h j)⁻¹ ^ (t + 1) * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * ((t + 1 : ℕ) : ℤ))) := by
      dsimp [Wt]
      unfold powW
      rw [halt, one_mul, mul_inv_rev, ← zpow_neg, pow_succ']
      have hexp : -((B : ℤ) ^ (j + 1) * (t : ℤ)) + -((B : ℤ) ^ (j + 1)) =
          -((B : ℤ) ^ (j + 1) * ((t + 1 : ℕ) : ℤ)) := by push_cast; ring
      group
    rwa [hword] at hcomb

private theorem phase3_odd_rep {B h j : ℕ} (hh : 1 ≤ h) (hj : j < h) (hpar : j % 2 = 1)
    (W0 : Word (2 * h + 1)) :
    let zFlip := fun i => if i = j then (gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j else zPowFn B h h i
    ∀ (t : ℕ), ∃ d, d ≤ 6 * t ∧
      SLStableWalkRanked d (2 * h + 1)
        ⟨2 * h + 1, stateR h W0 zFlip (cLoadedFn B h (h - 1))⟩
        ⟨2 * h + 1, stateR h ((markerW B h j) ^ t * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (t : ℤ))))
          zFlip (cLoadedFn B h (h - 1))⟩
  | 0 => by
    refine ⟨0, by omega, ?_⟩
    simp only [pow_zero, one_mul, Int.ofNat_zero, mul_zero, neg_zero, zpow_zero, mul_one]
    exact .nil (le_refl (2 * h + 1))
  | t + 1 => by
    obtain ⟨d1, hd1, hw1⟩ := phase3_odd_rep hh hj hpar W0 t
    let zFlip := fun i => if i = j then (gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j else zPowFn B h h i
    let Wt := (markerW B h j) ^ t * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (t : ℤ)))
    let S1 := stateR h Wt zFlip (cLoadedFn B h (h - 1))
    have hne : (⟨1, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + j, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    have hmul : SLStableWalkRanked 1 (2 * h + 1) ⟨2 * h + 1, S1⟩
        ⟨2 * h + 1, update S1 ⟨1, by omega⟩ (S1 ⟨1, by omega⟩ * S1 ⟨2 + j, by omega⟩)⟩ :=
      .cons (le_refl (2 * h + 1)) (.mulPos S1 ⟨1, by omega⟩ ⟨2 + j, by omega⟩ hne)
        (.nil (le_refl (2 * h + 1)))
    let S2 := update S1 ⟨1, by omega⟩ (S1 ⟨1, by omega⟩ * S1 ⟨2 + j, by omega⟩)
    have hc2 : ∀ k (hk : k < h - 1),
        S2 ⟨2 + h + k, by omega⟩ = gcW h k hk * markerW B h (k + 1) := by
      intro k hk
      have hne_c : (⟨2 + h + k, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have h1 := congrArg Fin.val h; simp at h1; omega
      dsimp [S2]; rw [update_of_ne hne_c]; exact cLoaded_all k hk
    obtain ⟨dc, hdc, hconj⟩ :=
      conjByM_walk hh hc2 ⟨1, by omega⟩ (by dsimp; omega) j hj true
    have hcomb := slWalk_append hw1 (slWalk_append hmul hconj)
    refine ⟨d1 + (1 + dc), by omega, ?_⟩
    have hs1y : S1 ⟨1, by omega⟩ = Wt := stateR_y h hh Wt _ _
    have hs1z : S1 ⟨2 + j, by omega⟩ = (gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j := by
      dsimp [S1]; rw [stateR_z h Wt _ _ j hj]; simp [zFlip]
    have hS2_eq : S2 = stateR h (Wt * ((gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j))
        zFlip (cLoadedFn B h (h - 1)) := by
      dsimp [S2]; rw [hs1y, hs1z]; exact update_stateR_y h hh Wt _ _ _
    have hs2y : S2 ⟨1, by omega⟩ = Wt * ((gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j) := by
      dsimp [S2]; rw [update_self, hs1y, hs1z]
    rw [if_pos rfl, hs2y, hS2_eq, update_stateR_y h hh] at hcomb
    have hword : markerW B h j * (Wt * ((gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j)) * (markerW B h j)⁻¹ =
        (markerW B h j) ^ (t + 1) * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * ((t + 1 : ℕ) : ℤ))) := by
      dsimp [Wt]
      rw [pow_succ']
      have hexp : -((B : ℤ) ^ (j + 1) * (t : ℤ)) + -((B : ℤ) ^ (j + 1)) =
          -((B : ℤ) ^ (j + 1) * ((t + 1 : ℕ) : ℤ)) := by push_cast; ring
      group
    rwa [hword] at hcomb

private theorem phase3_digit_step {B h j d : ℕ} (hh : 1 ≤ h) (hj : j < h) (hd : d < B)
    (W0 : Word (2 * h + 1)) :
    ∃ moves, moves ≤ 6 * B + 4 ∧
      SLStableWalkRanked moves (2 * h + 1)
        ⟨2 * h + 1, stateR h W0 (zPowFn B h h) (cLoadedFn B h (h - 1))⟩
        ⟨2 * h + 1, stateR h
          ((markerW B h j) ^ (- altSign j * (d : ℤ)) * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (d : ℤ))))
          (zPowFn B h h) (cLoadedFn B h (h - 1))⟩ := by
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨0, by omega, ?_⟩
    simp only [Int.ofNat_zero, mul_zero, zpow_zero, one_mul, neg_zero, mul_one]
    exact .nil (le_refl (2 * h + 1))
  · rcases Nat.mod_two_eq_zero_or_one j with hpar | hpar
    · obtain ⟨mv, hmv, hw⟩ := phase3_even_rep hh hj hpar W0 d
      refine ⟨mv, by omega, ?_⟩
      have halt : altSign j = 1 := by simp [altSign, hpar]
      have hzpow : (markerW B h j) ^ (- altSign j * (d : ℤ)) = (markerW B h j)⁻¹ ^ d := by
        rw [halt, neg_one_mul, zpow_neg, zpow_natCast, inv_pow]
      rwa [hzpow]
    · let S0 := stateR h W0 (zPowFn B h h) (cLoadedFn B h (h - 1))
      have hc0 : ∀ k (hk : k < h - 1),
          S0 ⟨2 + h + k, by omega⟩ = gcW h k hk * markerW B h (k + 1) :=
        fun k hk => cLoaded_all k hk
      obtain ⟨dc1, hdc1, hconj1⟩ :=
        conjByM_walk hh hc0 ⟨2 + j, by omega⟩ (by dsimp; omega) j hj false
      have halt : altSign j = -1 := by simp [altSign, hpar]
      have hs0z : S0 ⟨2 + j, by omega⟩ = powW B h j := by
        dsimp [S0]; rw [stateR_z h W0 _ _ j hj]; simp [zPowFn, hj]
      let zFlip := fun i => if i = j then (gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j else zPowFn B h h i
      have hflip1 : update S0 ⟨2 + j, by omega⟩
          (if false then markerW B h j * S0 ⟨2 + j, by omega⟩ * (markerW B h j)⁻¹
           else (markerW B h j)⁻¹ * S0 ⟨2 + j, by omega⟩ * markerW B h j) =
          stateR h W0 zFlip (cLoadedFn B h (h - 1)) := by
        rw [if_neg Bool.false_ne_true, hs0z]
        dsimp [S0]; rw [update_stateR_z h W0 _ _ j hj]
        congr 1; funext i
        by_cases hi : i = j
        · subst hi; simp only [↓reduceIte, zFlip, powW, halt, neg_one_mul]
          group
        · simp [zFlip, hi]
      rw [hflip1] at hconj1
      obtain ⟨dm, hdm, hmid⟩ := phase3_odd_rep hh hj hpar W0 d
      let W1 := (markerW B h j) ^ d * W0 * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (d : ℤ)))
      let S2 := stateR h W1 zFlip (cLoadedFn B h (h - 1))
      have hc2 : ∀ k (hk : k < h - 1),
          S2 ⟨2 + h + k, by omega⟩ = gcW h k hk * markerW B h (k + 1) :=
        fun k hk => cLoaded_all k hk
      obtain ⟨dc2, hdc2, hconj2⟩ :=
        conjByM_walk hh hc2 ⟨2 + j, by omega⟩ (by dsimp; omega) j hj true
      have hs2z : S2 ⟨2 + j, by omega⟩ = (gxW h) ^ (- ((B : ℤ) ^ (j + 1))) * markerW B h j := by
        dsimp [S2]; rw [stateR_z h W1 _ _ j hj]; simp [zFlip]
      have hflip2 : update S2 ⟨2 + j, by omega⟩
          (if true then markerW B h j * S2 ⟨2 + j, by omega⟩ * (markerW B h j)⁻¹
           else (markerW B h j)⁻¹ * S2 ⟨2 + j, by omega⟩ * markerW B h j) =
          stateR h W1 (zPowFn B h h) (cLoadedFn B h (h - 1)) := by
        rw [if_pos rfl, hs2z]
        dsimp [S2]; rw [update_stateR_z h W1 _ _ j hj]
        congr 1; funext i
        by_cases hi : i = j
        · subst hi; simp only [↓reduceIte, zPowFn, hj, powW, halt, neg_one_mul]
          group
        · simp [zFlip, hi]
      rw [hflip2] at hconj2
      have hcomb := slWalk_append hconj1 (slWalk_append hmid hconj2)
      have hzpow : (markerW B h j) ^ (- altSign j * (d : ℤ)) = (markerW B h j) ^ d := by
        rw [halt, neg_neg, one_mul, zpow_natCast]
      refine ⟨dc1 + (dm + dc2), by omega, ?_⟩
      rwa [hzpow]

private theorem phase3_loop (B h N : ℕ) (hh : 1 ≤ h) (hB : 2 ≤ B) (hN : N < B ^ (h + 1)) :
    ∀ k (_hk : k ≤ h),
      ∃ moves, moves ≤ (6 * B + 4) * k ∧
        SLStableWalkRanked moves (2 * h + 1)
          ⟨2 * h + 1, stateR h (gyW h * (gxW h) ^ N) (zPowFn B h h) (cLoadedFn B h (h - 1))⟩
          ⟨2 * h + 1, stateR h
            (segProd B h N (h - k) k * gyW h * (gxW h) ^ (N % B ^ (h - k + 1)))
            (zPowFn B h h) (cLoadedFn B h (h - 1))⟩
  | 0, _ => by
    refine ⟨0, by omega, ?_⟩
    simp only [Nat.sub_zero, segProd, one_mul, Nat.mod_eq_of_lt hN]
    exact .nil (le_refl (2 * h + 1))
  | k + 1, hk => by
    obtain ⟨m1, hm1, hw1⟩ := phase3_loop B h N hh hB hN k (by omega)
    let j := h - (k + 1)
    have hj : j < h := by omega
    have hj_succ : h - k = j + 1 := by omega
    have hlt_pow : N % B ^ (j + 2) < B ^ (j + 1) * B := by
      have hpow : B ^ (j + 2) = B ^ (j + 1) * B := by rw [pow_succ]
      rw [← hpow]
      exact Nat.mod_lt N (Nat.pow_pos (by omega))
    have hd_lt : digitAt N B j < B := by
      dsimp [digitAt]
      exact Nat.div_lt_of_lt_mul hlt_pow
    obtain ⟨m2, hm2, hw2⟩ := phase3_digit_step hh hj hd_lt
      (segProd B h N (h - k) k * gyW h * (gxW h) ^ (N % B ^ (h - k + 1)))
    have hcomb := slWalk_append hw1 hw2
    have hword_eq :
        (markerW B h j) ^ (- altSign j * (digitAt N B j : ℤ)) *
          (segProd B h N (h - k) k * gyW h * (gxW h) ^ (N % B ^ (h - k + 1))) *
          (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (digitAt N B j : ℤ))) =
        segProd B h N (h - (k + 1)) (k + 1) * gyW h * (gxW h) ^ (N % B ^ (h - (k + 1) + 1)) := by
      have hseg : segProd B h N (h - (k + 1)) (k + 1) =
          (markerW B h j) ^ (pushedExp N B j) * segProd B h N (h - k) k := by
        change segProd B h N j (k + 1) = (markerW B h j) ^ (pushedExp N B j) * segProd B h N (h - k) k
        rw [segProd, hj_succ]
      have hdiv_mod : ((N % B ^ (j + 2) : ℕ) : ℤ) - (B : ℤ) ^ (j + 1) * (digitAt N B j : ℤ) =
          ((N % B ^ (j + 1) : ℕ) : ℤ) := by
        have hdm := Nat.div_add_mod (N % B ^ (j + 2)) (B ^ (j + 1))
        have hdvd : B ^ (j + 1) ∣ B ^ (j + 2) := ⟨B, by rw [pow_succ]⟩
        have hmod : (N % B ^ (j + 2)) % B ^ (j + 1) = N % B ^ (j + 1) :=
          Nat.mod_mod_of_dvd N hdvd
        have heq_nat : B ^ (j + 1) * digitAt N B j + N % B ^ (j + 1) = N % B ^ (j + 2) := by
          dsimp [digitAt]; omega
        have hcast : ((B ^ (j + 1) * digitAt N B j + N % B ^ (j + 1) : ℕ) : ℤ) =
            ((N % B ^ (j + 2) : ℕ) : ℤ) := congrArg Nat.cast heq_nat
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at hcast
        linarith
      have hexp_eq : (gxW h) ^ (N % B ^ (h - k + 1)) * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (digitAt N B j : ℤ))) =
          (gxW h) ^ (N % B ^ (h - (k + 1) + 1)) := by
        have h1 : h - k + 1 = j + 2 := by omega
        have h2 : h - (k + 1) + 1 = j + 1 := by omega
        rw [h1, h2, ← zpow_natCast (gxW h), ← zpow_natCast (gxW h), ← zpow_add, ← sub_eq_add_neg, hdiv_mod]
      rw [hseg]
      dsimp [pushedExp]
      have hpart1 : (markerW B h j) ^ (- altSign j * (digitAt N B j : ℤ)) *
            (segProd B h N (h - k) k * gyW h * (gxW h) ^ (N % B ^ (h - k + 1))) *
            (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (digitAt N B j : ℤ))) =
          ((markerW B h j) ^ (- altSign j * (digitAt N B j : ℤ)) * segProd B h N (h - k) k) * gyW h *
            ((gxW h) ^ (N % B ^ (h - k + 1)) * (gxW h) ^ (- ((B : ℤ) ^ (j + 1) * (digitAt N B j : ℤ)))) := by
        group
      rw [hpart1, hexp_eq]
    rw [hword_eq] at hcomb
    refine ⟨m1 + m2, ?_, hcomb⟩
    have : (6 * B + 4) * k + (6 * B + 4) = (6 * B + 4) * (k + 1) := by ring
    omega

private theorem phase3_walk (B h N : ℕ) (hh : 1 ≤ h) (hB : 2 ≤ B) (hN : N < B ^ (h + 1)) :
    ∃ moves, moves ≤ (6 * B + 4) * h + B ∧
      SLStableWalkRanked moves (2 * h + 1)
        ⟨2 * h + 1, stateR h (gyW h * (gxW h) ^ N) (zPowFn B h h) (cLoadedFn B h (h - 1))⟩
        ⟨2 * h + 1, stateR h (segProd B h N 0 h * gyW h) (zPowFn B h h) (cLoadedFn B h (h - 1))⟩ := by
  obtain ⟨m1, hm1, hw1⟩ := phase3_loop B h N hh hB hN h (le_refl h)
  rw [Nat.sub_self, zero_add, pow_one] at hw1
  let S1 := stateR h (segProd B h N 0 h * gyW h * (gxW h) ^ (N % B)) (zPowFn B h h) (cLoadedFn B h (h - 1))
  have hne : (⟨1, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨0, by omega⟩ := by
    intro h; have h1 := congrArg Fin.val h; simp at h1
  have hrem := sl_rep_mulRight_val ⟨1, by omega⟩ ⟨0, by omega⟩ hne false (N % B) S1
  have hupd : update S1 ⟨1, by omega⟩
      (S1 ⟨1, by omega⟩ * (if false then S1 ⟨0, by omega⟩ else (S1 ⟨0, by omega⟩)⁻¹) ^ (N % B)) =
      stateR h (segProd B h N 0 h * gyW h) (zPowFn B h h) (cLoadedFn B h (h - 1)) := by
    have hx : S1 ⟨0, by omega⟩ = gxW h := stateR_x h _ _ _
    have hy : S1 ⟨1, by omega⟩ = segProd B h N 0 h * gyW h * (gxW h) ^ (N % B) := stateR_y h hh _ _ _
    rw [if_neg Bool.false_ne_true, hx, hy, update_stateR_y h hh]
    congr 1
    rw [mul_assoc, inv_pow, mul_inv_cancel, mul_one]
  rw [hupd] at hrem
  have hrem_lt : N % B < B := Nat.mod_lt N (by omega)
  exact ⟨m1 + N % B, by omega, slWalk_append hw1 hrem⟩

/-! ### Phase 4: Unwind Ladder, Clear Caches, Cancel Markers, Destabilize -/

private theorem unwindH_rep_step {B h u : ℕ} (hh : 1 ≤ h) (hu : u + 1 < h)
    (r1 : Word (2 * h + 1)) (zFn : ℕ → Word (2 * h + 1)) (hz : zFn u = powW B h u) :
    ∀ (t : ℕ) (w : Word (2 * h + 1)),
      ∃ d, d ≤ 6 * t ∧
        SLStableWalkRanked d (2 * h + 1)
          ⟨2 * h + 1, stateR h r1 (fun j => if j = u + 1 then w else zFn j) (cLoadedFn B h (h - 1))⟩
          ⟨2 * h + 1, stateR h r1
            (fun j => if j = u + 1 then
              (markerW B h u) ^ t * w * (gxW h) ^ (altSign u * (B : ℤ) ^ (u + 1) * (t : ℤ))
            else zFn j) (cLoadedFn B h (h - 1))⟩
  | 0, w => by
    refine ⟨0, by omega, ?_⟩
    simp only [pow_zero, one_mul, Int.ofNat_zero, mul_zero, zpow_zero, mul_one]
    exact .nil (le_refl (2 * h + 1))
  | t + 1, w => by
    obtain ⟨d1, hd1, hw1⟩ := unwindH_rep_step hh hu r1 zFn hz t w
    let Wt := (markerW B h u) ^ t * w * (gxW h) ^ (altSign u * (B : ℤ) ^ (u + 1) * (t : ℤ))
    let S1 := stateR h r1 (fun j => if j = u + 1 then Wt else zFn j) (cLoadedFn B h (h - 1))
    have hc1 : ∀ k (hk : k < h - 1),
        S1 ⟨2 + h + k, by omega⟩ = gcW h k hk * markerW B h (k + 1) :=
      fun k hk => cLoaded_all k hk
    obtain ⟨dc, hdc, hconj⟩ :=
      conjByM_walk hh hc1 ⟨2 + (u + 1), by omega⟩ (by dsimp; omega) u (by omega) true
    have hs1u1 : S1 ⟨2 + (u + 1), by omega⟩ = Wt := by
      dsimp [S1]; rw [stateR_z h r1 _ _ (u + 1) hu]; simp
    let S2 := update S1 ⟨2 + (u + 1), by omega⟩ (markerW B h u * Wt * (markerW B h u)⁻¹)
    rw [if_pos rfl, hs1u1] at hconj
    have hne : (⟨2 + (u + 1), by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + u, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1
    have hmul : SLStableWalkRanked 1 (2 * h + 1) ⟨2 * h + 1, S2⟩
        ⟨2 * h + 1, update S2 ⟨2 + (u + 1), by omega⟩
          (S2 ⟨2 + (u + 1), by omega⟩ * S2 ⟨2 + u, by omega⟩)⟩ :=
      .cons (le_refl (2 * h + 1)) (.mulPos S2 ⟨2 + (u + 1), by omega⟩ ⟨2 + u, by omega⟩ hne)
        (.nil (le_refl (2 * h + 1)))
    have hs2u1 : S2 ⟨2 + (u + 1), by omega⟩ = markerW B h u * Wt * (markerW B h u)⁻¹ := by
      dsimp [S2]; rw [update_self]
    have hs2u : S2 ⟨2 + u, by omega⟩ = powW B h u := by
      dsimp [S2]; rw [update_of_ne hne.symm]; dsimp [S1]; rw [stateR_z h r1 _ _ u (by omega)]
      simp [hz]
    rw [hs2u1, hs2u] at hmul
    have h2 := slWalk_append hconj hmul
    dsimp [S2, S1] at h2
    rw [update_idem, update_stateR_z h r1 _ _ (u + 1) hu] at h2
    have hcomb := slWalk_append hw1 h2
    refine ⟨d1 + (dc + 1), by omega, ?_⟩
    have heq_fn : (fun j => if j = u + 1 then
        markerW B h u * Wt * (markerW B h u)⁻¹ * powW B h u
        else if j = u + 1 then Wt else zFn j) =
        (fun j => if j = u + 1 then
          (markerW B h u) ^ (t + 1) * w * (gxW h) ^ (altSign u * (B : ℤ) ^ (u + 1) * ((t + 1 : ℕ) : ℤ))
        else zFn j) := by
      funext j
      by_cases hj : j = u + 1
      · subst hj; simp only [↓reduceIte]
        dsimp [Wt]; unfold powW
        rw [pow_succ']
        have hexp : altSign u * (B : ℤ) ^ (u + 1) * (t : ℤ) + altSign u * (B : ℤ) ^ (u + 1) =
            altSign u * (B : ℤ) ^ (u + 1) * ((t + 1 : ℕ) : ℤ) := by push_cast; ring
        group
      · simp [hj]
    rwa [heq_fn] at hcomb

private theorem unwindH_loop (B h : ℕ) (hh : 1 ≤ h) (r1 : Word (2 * h + 1)) :
    ∀ u (_hu : u ≤ h),
      ∃ d, d ≤ 6 * B * u ∧
        SLStableWalkRanked d (2 * h + 1)
          ⟨2 * h + 1, stateR h r1 (zPowFn B h u) (cLoadedFn B h (h - 1))⟩
          ⟨2 * h + 1, stateR h r1 (zCleanFn h) (cLoadedFn B h (h - 1))⟩
  | 0, _ => by
    refine ⟨0, by omega, ?_⟩
    rw [zPowFn_zero]; exact .nil (le_refl (2 * h + 1))
  | 1, _ => by
    let S1 := stateR h r1 (zPowFn B h 1) (cLoadedFn B h (h - 1))
    have hne : (⟨2, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨0, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1
    have hstep := sl_rep_mulRight_val ⟨2, by omega⟩ ⟨0, by omega⟩ hne false B S1
    have hupd : update S1 ⟨2, by omega⟩
        (S1 ⟨2, by omega⟩ * (if false then S1 ⟨0, by omega⟩ else (S1 ⟨0, by omega⟩)⁻¹) ^ B) =
        stateR h r1 (zCleanFn h) (cLoadedFn B h (h - 1)) := by
      have hx : S1 ⟨0, by omega⟩ = gxW h := stateR_x h _ _ _
      have hz0 : S1 ⟨2, by omega⟩ = powW B h 0 := by
        dsimp [S1]; rw [stateR_z h r1 _ _ 0 (by omega)]; simp [zPowFn]
      rw [if_neg Bool.false_ne_true, hx, hz0, update_stateR_z h r1 _ _ 0 (by omega)]
      congr 1; funext j
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, zCleanFn, dif_pos (by omega : 0 < h), gzW, powW, altSign_zero,
          one_mul, markerW_zero B h hh]
        rw [pow_one (B : ℤ), zpow_natCast, mul_assoc, inv_pow, mul_inv_cancel, mul_one]
      · simp [zPowFn, hj, (show j < 1 ↔ j = 0 by omega)]
    rw [hupd] at hstep
    exact ⟨B, by omega, hstep⟩
  | u + 2, hu => by
    have hz_prev : zPowFn B h (u + 2) u = powW B h u := by simp [zPowFn, (by omega : u < u + 2)]
    obtain ⟨d1, hd1, hw1⟩ :=
      unwindH_rep_step hh (by omega : u + 1 < h) r1 (zPowFn B h (u + 2)) hz_prev B (powW B h (u + 1))
    have hinit : (fun j => if j = u + 1 then powW B h (u + 1) else zPowFn B h (u + 2) j) =
        zPowFn B h (u + 2) := by
      funext j
      by_cases hj : j = u + 1
      · subst hj; simp [zPowFn]
      · simp [hj]
    have hmid : (fun j => if j = u + 1 then
        (markerW B h u) ^ B * powW B h (u + 1) * (gxW h) ^ (altSign u * (B : ℤ) ^ (u + 1) * (B : ℤ))
        else zPowFn B h (u + 2) j) = zPowFn B h (u + 1) := by
      funext j
      by_cases hj : j = u + 1
      · subst hj; simp only [↓reduceIte, zPowFn, Nat.lt_irrefl, zCleanFn, dif_pos (by omega : u + 1 < h), gzW]
        unfold powW
        rw [markerW_succ B h u (by omega), altSign_succ u]
        have hexp : - altSign u * (B : ℤ) ^ (u + 1 + 1) + altSign u * (B : ℤ) ^ (u + 1) * (B : ℤ) = 0 := by
          rw [pow_succ]; ring
        have hre : (markerW B h u) ^ B * ((markerW B h u)⁻¹ ^ B * FreeGroup.of ⟨2 + (u + 1), by omega⟩ *
            gxW h ^ (-altSign u * (B : ℤ) ^ (u + 1 + 1))) * gxW h ^ (altSign u * (B : ℤ) ^ (u + 1) * (B : ℤ)) =
            ((markerW B h u) ^ B * (markerW B h u)⁻¹ ^ B) * FreeGroup.of ⟨2 + (u + 1), by omega⟩ *
            (gxW h ^ (-altSign u * (B : ℤ) ^ (u + 1 + 1)) * gxW h ^ (altSign u * (B : ℤ) ^ (u + 1) * (B : ℤ))) := by
          group
        rw [hre, ← zpow_add, hexp, zpow_zero, mul_one, inv_pow, mul_inv_cancel, one_mul]
      · simp [zPowFn, hj, (show j < u + 2 ↔ j < u + 1 by omega)]
    rw [hinit, hmid] at hw1
    obtain ⟨d2, hd2, hw2⟩ := unwindH_loop B h hh r1 (u + 1) (by omega)
    refine ⟨d1 + d2, ?_, slWalk_append hw1 hw2⟩
    have : 6 * B + 6 * B * (u + 1) = 6 * B * (u + 2) := by ring
    omega

private theorem clearC_loop (B h : ℕ) (hh : 1 ≤ h) (r1 : Word (2 * h + 1)) :
    ∀ u (_hu : u ≤ h - 1),
      SLStableWalkRanked u (2 * h + 1)
        ⟨2 * h + 1, stateR h r1 (zBuildMFn B h (h - 1)) (cLoadedFn B h u)⟩
        ⟨2 * h + 1, stateR h r1 (zBuildMFn B h (h - 1)) (cCleanFn h)⟩
  | 0, _ => by
    have heq : cLoadedFn B h 0 = cCleanFn h := by
      funext k
      by_cases hk : k < h - 1 <;> simp [cLoadedFn, cCleanFn, hk]
    rw [heq]; exact .nil (le_refl (2 * h + 1))
  | u + 1, hu => by
    let S := stateR h r1 (zBuildMFn B h (h - 1)) (cLoadedFn B h (u + 1))
    have hcz : (⟨2 + h + u, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + (u + 1), by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    have hstep : SLStableWalkRanked 1 (2 * h + 1) ⟨2 * h + 1, S⟩
        ⟨2 * h + 1, update S ⟨2 + h + u, by omega⟩ (S ⟨2 + h + u, by omega⟩ * (S ⟨2 + (u + 1), by omega⟩)⁻¹)⟩ :=
      .cons (le_refl (2 * h + 1)) (.mulInv S ⟨2 + h + u, by omega⟩ ⟨2 + (u + 1), by omega⟩ hcz)
        (.nil (le_refl (2 * h + 1)))
    have hupd : update S ⟨2 + h + u, by omega⟩
        (S ⟨2 + h + u, by omega⟩ * (S ⟨2 + (u + 1), by omega⟩)⁻¹) =
        stateR h r1 (zBuildMFn B h (h - 1)) (cLoadedFn B h u) := by
      have hcu : S ⟨2 + h + u, by omega⟩ = gcW h u (by omega) * markerW B h (u + 1) := by
        dsimp [S]; rw [stateR_c h r1 _ _ u (by omega)]; simp [cLoadedFn, (by omega : u < h - 1)]
      have hzu1 : S ⟨2 + (u + 1), by omega⟩ = markerW B h (u + 1) := by
        dsimp [S]; rw [stateR_z h r1 _ _ (u + 1) (by omega)]; simp [zBuildMFn, (by omega : u + 1 ≤ h - 1)]
      rw [hcu, hzu1, update_stateR_c h r1 _ _ u (by omega)]
      congr 1; funext k
      by_cases hk : k < h - 1
      · by_cases hku : k = u
        · subst hku
          simp [cLoadedFn, hk]
        · have heq_lt : (k < u) ↔ (k < u + 1) := by omega
          simp [cLoadedFn, hk, hku, heq_lt]
      · have hku : k ≠ u := by omega
        simp [cLoadedFn, hk, hku]
    rw [hupd] at hstep
    have ih := clearC_loop B h hh r1 u (by omega)
    have hcomb := slWalk_append hstep ih
    have heq : 1 + u = u + 1 := Nat.add_comm 1 u
    rwa [heq] at hcomb

private theorem cancel_segProd_loop (B h N : ℕ) (hh : 1 ≤ h) (hB : 2 ≤ B) :
    ∀ u (_hu : u ≤ h),
      ∃ moves, moves ≤ B * u ∧
        SLStableWalkRanked moves (2 * h + 1)
          ⟨2 * h + 1, stateR h (gyW h * segProd B h N 0 u) (zBuildMFn B h (h - 1)) (cCleanFn h)⟩
          ⟨2 * h + 1, stateR h (gyW h) (zBuildMFn B h (h - 1)) (cCleanFn h)⟩
  | 0, _ => by
    refine ⟨0, by omega, ?_⟩
    simp only [segProd, mul_one]; exact .nil (le_refl (2 * h + 1))
  | u + 1, hu => by
    let S := stateR h (gyW h * segProd B h N 0 (u + 1)) (zBuildMFn B h (h - 1)) (cCleanFn h)
    have hne : (⟨1, by omega⟩ : Fin (2 * h + 1)) ≠ ⟨2 + u, by omega⟩ := by
      intro h; have h1 := congrArg Fin.val h; simp at h1; omega
    let d := digitAt N B u
    have hd_lt : d < B := by
      dsimp [d, digitAt]
      have hpow : B ^ (u + 2) = B ^ (u + 1) * B := by rw [pow_succ]
      exact Nat.div_lt_of_lt_mul (hpow ▸ Nat.mod_lt N (Nat.pow_pos (by omega)))
    rcases Nat.mod_two_eq_zero_or_one u with hpar | hpar
    · -- pushedExp = -d, so multiply right by M_u^d (sgn = true)
      have hstep := sl_rep_mulRight_val ⟨1, by omega⟩ ⟨2 + u, by omega⟩ hne true d S
      have hupd : update S ⟨1, by omega⟩
          (S ⟨1, by omega⟩ * (if true then S ⟨2 + u, by omega⟩ else (S ⟨2 + u, by omega⟩)⁻¹) ^ d) =
          stateR h (gyW h * segProd B h N 0 u) (zBuildMFn B h (h - 1)) (cCleanFn h) := by
        have hy : S ⟨1, by omega⟩ = gyW h * segProd B h N 0 (u + 1) := stateR_y h hh _ _ _
        have hz : S ⟨2 + u, by omega⟩ = markerW B h u := by
          dsimp [S]; rw [stateR_z h _ _ _ u (by omega)]; simp [zBuildMFn, (by omega : u ≤ h - 1)]
        rw [if_pos rfl, hy, hz, update_stateR_y h hh]
        congr 1
        rw [segProd_snoc B h N 0 u, zero_add, pushedExp, show altSign u = 1 by simp [altSign, hpar],
          neg_one_mul, ← zpow_natCast, mul_assoc, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      rw [hupd] at hstep
      obtain ⟨m2, hm2, ih⟩ := cancel_segProd_loop B h N hh hB u (by omega)
      have hmulB : B + B * u = B * (u + 1) := by ring
      exact ⟨d + m2, by omega, slWalk_append hstep ih⟩
    · -- pushedExp = +d, so multiply right by M_u^{-d} (sgn = false)
      have hstep := sl_rep_mulRight_val ⟨1, by omega⟩ ⟨2 + u, by omega⟩ hne false d S
      have hupd : update S ⟨1, by omega⟩
          (S ⟨1, by omega⟩ * (if false then S ⟨2 + u, by omega⟩ else (S ⟨2 + u, by omega⟩)⁻¹) ^ d) =
          stateR h (gyW h * segProd B h N 0 u) (zBuildMFn B h (h - 1)) (cCleanFn h) := by
        have hy : S ⟨1, by omega⟩ = gyW h * segProd B h N 0 (u + 1) := stateR_y h hh _ _ _
        have hz : S ⟨2 + u, by omega⟩ = markerW B h u := by
          dsimp [S]; rw [stateR_z h _ _ _ u (by omega)]; simp [zBuildMFn, (by omega : u ≤ h - 1)]
        rw [if_neg Bool.false_ne_true, hy, hz, update_stateR_y h hh]
        congr 1
        rw [segProd_snoc B h N 0 u, zero_add, pushedExp, show altSign u = -1 by simp [altSign, hpar],
          neg_neg, one_mul, inv_pow, ← zpow_natCast, ← zpow_neg, mul_assoc, mul_assoc,
          ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
      rw [hupd] at hstep
      obtain ⟨m2, hm2, ih⟩ := cancel_segProd_loop B h N hh hB u (by omega)
      have hmulB : B + B * u = B * (u + 1) := by ring
      exact ⟨d + m2, by omega, slWalk_append hstep ih⟩

private theorem stateR_clean_eq_liftStandard (h : ℕ) (hh : 1 ≤ h) :
    stateR h (gyW h) (zCleanFn h) (cCleanFn h) =
      liftRel 0 (2 * h + 1) (by omega) (AC.standard 0) := by
  funext k
  simp only [liftRel, Nat.not_lt_zero, ↓reduceDIte]
  by_cases hk0 : k.val = 0
  · simp [stateR, hk0]; exact congrArg FreeGroup.of (Fin.ext hk0.symm)
  · by_cases hk1 : k.val = 1
    · simp only [stateR, if_neg hk0, if_pos hk1, gyW, dif_pos hh]
      exact congrArg FreeGroup.of (Fin.ext hk1.symm)
    · by_cases hlt : k.val < 2 + h
      · simp only [stateR, if_neg hk0, if_neg hk1, if_pos hlt, zCleanFn,
          dif_pos (by omega : k.val - 2 < h), gzW]
        exact congrArg FreeGroup.of (Fin.ext (by dsimp; omega))
      · simp only [stateR, if_neg hk0, if_neg hk1, if_neg hlt, cCleanFn,
          dif_pos (by have := k.isLt; omega : k.val - (2 + h) < h - 1), gcW]
        exact congrArg FreeGroup.of (Fin.ext (by dsimp; omega))

private theorem phase4_walk (B h N : ℕ) (hh : 1 ≤ h) (hB : 2 ≤ B) :
    ∃ moves, moves ≤ (9 * B + 7) * h + 1 ∧
      SLStableWalkRanked moves (2 * h + 1)
        ⟨2 * h + 1, stateR h (segProd B h N 0 h * gyW h) (zPowFn B h h) (cLoadedFn B h (h - 1))⟩
        ⟨0, AC.standard 0⟩ := by
  obtain ⟨m_uh, hm_uh, w_uh⟩ := unwindH_loop B h hh (segProd B h N 0 h * gyW h) h (le_refl h)
  have w_bm := buildM_loop B h hh (segProd B h N 0 h * gyW h) (cLoadedFn B h (h - 1)) (h - 1) (by omega)
  have w_cc := clearC_loop B h hh (segProd B h N 0 h * gyW h) (h - 1) (le_refl _)
  let S_c := stateR h (segProd B h N 0 h * gyW h) (zBuildMFn B h (h - 1)) (cCleanFn h)
  have w_cy : SLStableWalkRanked 1 (2 * h + 1) ⟨2 * h + 1, S_c⟩
      ⟨2 * h + 1, stateR h (gyW h * segProd B h N 0 h) (zBuildMFn B h (h - 1)) (cCleanFn h)⟩ := by
    have hstep := SLStableWalkRanked.cons (le_refl (2 * h + 1))
      (.conjPos S_c ⟨1, by omega⟩ ⟨1, by omega⟩) (.nil (le_refl (2 * h + 1)))
    have hupd : update S_c ⟨1, by omega⟩
        (FreeGroup.of ⟨1, by omega⟩ * S_c ⟨1, by omega⟩ * (FreeGroup.of ⟨1, by omega⟩)⁻¹) =
        stateR h (gyW h * segProd B h N 0 h) (zBuildMFn B h (h - 1)) (cCleanFn h) := by
      have hy : S_c ⟨1, by omega⟩ = segProd B h N 0 h * gyW h := stateR_y h hh _ _ _
      rw [hy, update_stateR_y h hh]
      congr 1; simp only [gyW, dif_pos hh]; group
    rwa [hupd] at hstep
  obtain ⟨m_cs, hm_cs, w_cs⟩ := cancel_segProd_loop B h N hh hB h (le_refl h)
  have w_um := unwindM_loop B h hh (gyW h) (cCleanFn h) (h - 1) (by omega)
  have w_destab := sl_destab_from_lift (2 * h + 1) (2 * h + 1) 0 (by omega) (AC.standard 0)
  rw [← stateR_clean_eq_liftStandard h hh] at w_destab
  have w_tot := slWalk_append w_uh (slWalk_append w_bm (slWalk_append w_cc
    (slWalk_append w_cy (slWalk_append w_cs (slWalk_append w_um w_destab)))))
  refine ⟨m_uh + ((B + 2) * (h - 1) + (h - 1 + (1 + (m_cs + ((B + 2) * (h - 1) + (2 * h + 1)))))), ?_, w_tot⟩
  have h1 : (B + 2) * (h - 1) ≤ (B + 2) * h := Nat.mul_le_mul_left (B + 2) (Nat.sub_le h 1)
  have hsub : h - 1 + 1 = h := by omega
  have hexp : 6 * B * h + (B + 2) * h + (h - 1) + 1 + B * h + (B + 2) * h + (2 * h + 1) =
      (9 * B + 7) * h + 1 := by
    zify [hh]
    have : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by omega
    linarith [show (h : ℤ) = h from rfl]
  linarith

/-- Realized `S7`-cached base-`B` ladder route for `shearPair N` (`N < B^(h+1)`) in rank `2*h + 1`
    and `≤ (23 * B + 18) * h + B + 2` `SLStableStep` moves. -/
theorem cached_marker_baseB_realized {B h N : ℕ} (hB : 2 ≤ B) (hh : 1 ≤ h) (hN : N < B ^ (h + 1)) :
    ∃ T : ℕ, T ≤ (23 * B + 18) * h + B + 2 ∧
      SLStableWalkRanked T (2 * h + 1) ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩ := by
  have w1 := phase1_walk B h N hh
  obtain ⟨m2, hm2, w2⟩ := phase2_loop B h hh (gyW h * (gxW h) ^ N) h (le_refl h)
  obtain ⟨m3, hm3, w3⟩ := phase3_walk B h N hh hB hN
  obtain ⟨m4, hm4, w4⟩ := phase4_walk B h N hh hB
  refine ⟨(2 * B + 5) * (h - 1) + (2 * h - 1) + (m2 + (m3 + m4)), ?_,
    slWalk_append w1 (slWalk_append w2 (slWalk_append w3 w4))⟩
  have hm1 : (2 * B + 5) * (h - 1) + (2 * h - 1) ≤ (2 * B + 7) * h := by
    have hmul : (2 * B + 5) * (h - 1) ≤ (2 * B + 5) * h := Nat.mul_le_mul_left _ (Nat.sub_le h 1)
    have h2h : 2 * h - 1 ≤ 2 * h := Nat.sub_le _ 1
    have hlin : (2 * B + 5) * h + 2 * h = (2 * B + 7) * h := by ring
    linarith
  have htot : (2 * B + 7) * h + 6 * B * h + ((6 * B + 4) * h + B) + ((9 * B + 7) * h + 1) =
      (23 * B + 18) * h + B + 1 := by ring
  linarith

/-- Concrete unbounded-rank `O(log N)` upper bound (`B = 2, h = Nat.log 2 N`) for `2 ≤ N`. -/
theorem shear_logN_upper_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ T : ℕ, T ≤ 64 * Nat.log 2 N + 4 ∧
      SLStableWalkRanked T (2 * Nat.log 2 N + 1) ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩ := by
  have h1 : 1 ≤ Nat.log 2 N := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hN)
  have hlt : N < 2 ^ (Nat.log 2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  obtain ⟨T, hT, hw⟩ := cached_marker_baseB_realized (by norm_num : 2 ≤ 2) h1 hlt
  refine ⟨T, ?_, hw⟩
  omega

/-- Universal `O(log N)` upper bound across all `N : ℕ`. -/
theorem shear_logN_upper_bound_all (N : ℕ) :
    ∃ maxRank T : ℕ, T ≤ 68 * (Nat.log 2 N + 1) ∧
      SLStableWalkRanked T maxRank ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩ := by
  by_cases hN2 : 2 ≤ N
  · obtain ⟨T, hT, hw⟩ := shear_logN_upper_bound N hN2
    exact ⟨2 * Nat.log 2 N + 1, T, by omega, hw⟩
  · have hN : N = 0 ∨ N = 1 := by omega
    rcases hN with rfl | rfl
    · refine ⟨2, 2, by simp, ?_⟩
      have h0 : shearPair 0 = liftRel 0 2 (by omega) (AC.standard 0) := by
        funext i; fin_cases i <;> simp [shearPair, liftRel]
      rw [h0]; exact sl_destab_from_lift 2 2 0 (by omega) (AC.standard 0)
    · refine ⟨2, 3, by simp, ?_⟩
      have hne : (1 : Fin 2) ≠ 0 := by decide
      have hm : SLStableWalkRanked 1 2 ⟨2, shearPair 1⟩ ⟨2, liftRel 0 2 (by omega) (AC.standard 0)⟩ := by
        refine .cons (le_refl 2) (.mulInv (shearPair 1) 1 0 hne) ?_
        have hupd : update (shearPair 1) 1 (shearPair 1 1 * (shearPair 1 0)⁻¹) =
            liftRel 0 2 (by omega) (AC.standard 0) := by
          funext i; fin_cases i <;> simp [shearPair, liftRel, update]
        rw [hupd]; exact .nil (le_refl 2)
      exact slWalk_append hm (sl_destab_from_lift 2 2 0 (by omega) (AC.standard 0))

/-- Exact `Θ(log N)` stable Andrews–Curtis complexity of power erasure `(x, y * x^N)`:
    both a universal `Nat.log 2 (N + 2)` lower bound (from length-doubling across all ranks)
    and a matching `O(log N)` realized upper bound (`SLStableWalkRanked`). -/
theorem shear_exact_theta_logN (N : ℕ) :
    (∀ T maxRank (E : Relators 0),
        SLStableWalkRanked T maxRank ⟨2, shearPair N⟩ ⟨0, E⟩ → Nat.log 2 (N + 2) ≤ T) ∧
      (∃ maxRank T : ℕ, T ≤ 68 * (Nat.log 2 N + 1) ∧
        SLStableWalkRanked T maxRank ⟨2, shearPair N⟩ ⟨0, AC.standard 0⟩) := by
  refine ⟨?_, shear_logN_upper_bound_all N⟩
  intro T maxRank E hw
  have hpow := shear_stable_lower_bound_all_rank N hw
  exact (Nat.log_mono_right hpow).trans_eq (Nat.log_pow (by norm_num : 1 < 2) T)
#print axioms shear_logN_upper_bound
#print axioms shear_exact_theta_logN
end Ext.StablePowerLogN
