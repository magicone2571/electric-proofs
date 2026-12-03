import NoHelper

/-! A rank-three construction with a signed power and one reusable helper. -/
namespace OneHelper

open AC Bluepug Function Matrix

open FibonacciBound ShearDistance NoHelper

abbrev rx3 : Word 3 := FreeGroup.of 0
abbrev ry3 : Word 3 := FreeGroup.of 1
abbrev rz3 : Word 3 := FreeGroup.of 2

def stepRank3 (m : ℕ) (R : Relators 3) : Relators 3 :=
  match decodeRawSacOp m with
  | .inv i => if hi : i < 3 then update R ⟨i, hi⟩ (R ⟨i, hi⟩)⁻¹ else R
  | .mul i j false =>
    if hi : i < 3 then if hj : j < 3 then if i ≠ j then
      update R ⟨i, hi⟩ (R ⟨i, hi⟩ * R ⟨j, hj⟩) else R else R else R
  | .mul i j true =>
    if hi : i < 3 then if hj : j < 3 then if i ≠ j then
      update R ⟨i, hi⟩ (R ⟨i, hi⟩ * (R ⟨j, hj⟩)⁻¹) else R else R else R
  | .conj i g true =>
    if hi : i < 3 then if hg : g < 3 then
      update R ⟨i, hi⟩ (FreeGroup.of ⟨g, hg⟩ * R ⟨i, hi⟩ * (FreeGroup.of ⟨g, hg⟩)⁻¹)
    else R else R
  | .conj i g false =>
    if hi : i < 3 then if hg : g < 3 then
      update R ⟨i, hi⟩ ((FreeGroup.of ⟨g, hg⟩)⁻¹ * R ⟨i, hi⟩ * ((FreeGroup.of ⟨g, hg⟩)⁻¹)⁻¹)
    else R else R
  | _ => R

def applyRank3 (R : Relators 3) : List ℕ → Relators 3
  | [] => R
  | m :: ms => applyRank3 (stepRank3 m R) ms

theorem applyRank3_append (R : Relators 3) (a b : List ℕ) :
    applyRank3 R (a ++ b) = applyRank3 (applyRank3 R a) b := by
  induction a generalizing R with
  | nil => rfl
  | cons m a ih => exact ih (stepRank3 m R)

theorem sacStep_of_stepRank3 {m : ℕ}
    (hm : m ∈ ([0, 1, 5, 12, 29, 30, 41, 42, 53, 54, 55, 56, 137, 138, 150] : List ℕ))
    (R : Relators 3) :
    SacStep m ⟨3, R⟩ ⟨3, stepRank3 m R⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inv (by decide) rfl (by decide) R
  · exact .inv (by decide) rfl (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R

theorem sacWalk_of_applyRank3 {ms : List ℕ}
    (hall : ∀ m ∈ ms, m ∈ ([0, 1, 5, 12, 29, 30, 41, 42, 53, 54, 55, 56, 137, 138, 150] : List ℕ))
    (R : Relators 3) :
    SacWalk ms ⟨3, R⟩ ⟨3, applyRank3 R ms⟩ := by
  induction ms generalizing R with
  | nil => exact .nil _
  | cons m ms ih =>
    exact .cons (sacStep_of_stepRank3 (hall m (by simp)) R)
      (ih (fun x hx => hall x (by simp [hx])) (stepRank3 m R))

@[simp] theorem step3_0 (a b c : Word 3) : stepRank3 0 ![a, b, c] = ![a⁻¹, b, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_5 (a b c : Word 3) : stepRank3 5 ![a, b, c] = ![a, b * a⁻¹, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_12 (a b c : Word 3) : stepRank3 12 ![a, b, c] = ![a, ry3 * b * ry3⁻¹, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_29 (a b c : Word 3) : stepRank3 29 ![a, b, c] = ![a * c, b, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_30 (a b c : Word 3) : stepRank3 30 ![a, b, c] = ![a * c⁻¹, b, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_41 (a b c : Word 3) : stepRank3 41 ![a, b, c] = ![a, b * c, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_42 (a b c : Word 3) : stepRank3 42 ![a, b, c] = ![a, b * c⁻¹, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_53 (a b c : Word 3) : stepRank3 53 ![a, b, c] = ![a, b, c * a] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_54 (a b c : Word 3) : stepRank3 54 ![a, b, c] = ![a, b, c * a⁻¹] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_55 (a b c : Word 3) : stepRank3 55 ![a, b, c] = ![a, b, c * b] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_56 (a b c : Word 3) : stepRank3 56 ![a, b, c] = ![a, b, c * b⁻¹] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_137 (a b c : Word 3) : stepRank3 137 ![a, b, c] = ![rz3 * a * rz3⁻¹, b, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_138 (a b c : Word 3) : stepRank3 138 ![a, b, c] = ![rz3⁻¹ * a * rz3⁻¹⁻¹, b, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_150 (a b c : Word 3) : stepRank3 150 ![a, b, c] = ![a, rz3⁻¹ * b * rz3⁻¹⁻¹, c] := by
  funext i; fin_cases i <;> rfl

theorem applyRank3_rep53 (a b c : Word 3) (m : ℕ) :
    applyRank3 ![a, b, c] (List.replicate m 53) = ![a, b, c * a ^ m] := by
  induction m generalizing c with
  | zero => simp [applyRank3]
  | succ m ih =>
    simp only [List.replicate_succ, applyRank3, step3_53, ih, pow_succ', ← mul_assoc]

theorem applyRank3_rep54 (a b c : Word 3) (m : ℕ) :
    applyRank3 ![a, b, c * a ^ m] (List.replicate m 54) = ![a, b, c] := by
  induction m generalizing c with
  | zero => simp [applyRank3]
  | succ m ih =>
    rw [List.replicate_succ', applyRank3_append, pow_succ', ← mul_assoc, ih (c * a)]
    simp only [applyRank3, step3_54]
    exact congrArg₂ Matrix.vecCons rfl
      (congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons (by group) rfl))

theorem applyRank3_rep5 (a b c : Word 3) (r : ℕ) :
    applyRank3 ![a, b * a ^ r, c] (List.replicate r 5) = ![a, b, c] := by
  induction r generalizing b with
  | zero => simp [applyRank3]
  | succ r ih =>
    rw [List.replicate_succ', applyRank3_append, pow_succ', ← mul_assoc, ih (b * a)]
    simp only [applyRank3, step3_5]
    exact congrArg₂ Matrix.vecCons rfl
      (congrArg₂ Matrix.vecCons (by group) (congrArg₂ Matrix.vecCons rfl rfl))

theorem applyRank3_rep41 (a b c : Word 3) (q : ℕ) :
    applyRank3 ![a, b * (c⁻¹) ^ q, c] (List.replicate q 41) = ![a, b, c] := by
  induction q generalizing b with
  | zero => simp [applyRank3]
  | succ q ih =>
    rw [List.replicate_succ', applyRank3_append, pow_succ', ← mul_assoc, ih (b * c⁻¹)]
    simp only [applyRank3, step3_41]
    exact congrArg₂ Matrix.vecCons rfl
      (congrArg₂ Matrix.vecCons (by group) (congrArg₂ Matrix.vecCons rfl rfl))

def repBlockPeel : ℕ → List ℕ
  | 0 => []
  | q + 1 => [42, 150] ++ repBlockPeel q

theorem repBlockPeel_length (q : ℕ) : (repBlockPeel q).length = 2 * q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [repBlockPeel, ih]; omega

theorem repBlockPeel_mem {q x : ℕ} (hx : x ∈ repBlockPeel q) :
    x ∈ ([0, 1, 5, 12, 29, 30, 41, 42, 53, 54, 55, 56, 137, 138, 150] : List ℕ) := by
  induction q with
  | zero => cases hx
  | succ q ih =>
    simp only [repBlockPeel, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl) | hx'
    · simp
    · simp
    · exact ih hx'

@[simp] theorem step3_4 (a b c : Word 3) : stepRank3 4 ![a, b, c] = ![a, b * a, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_1 (a b c : Word 3) : stepRank3 1 ![a, b, c] = ![a, b⁻¹, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_10 (a b c : Word 3) : stepRank3 10 ![a, b, c] = ![a, rx3 * b * rx3⁻¹, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_11 (a b c : Word 3) : stepRank3 11 ![a, b, c] = ![a, rx3⁻¹ * b * rx3⁻¹⁻¹, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_13 (a b c : Word 3) : stepRank3 13 ![a, b, c] = ![a, ry3⁻¹ * b * ry3⁻¹⁻¹, c] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_163 (a b c : Word 3) : stepRank3 163 ![a, b, c] = ![a, b, ry3 * c * ry3⁻¹] := by
  funext i; fin_cases i <;> rfl
@[simp] theorem step3_164 (a b c : Word 3) : stepRank3 164 ![a, b, c] = ![a, b, ry3⁻¹ * c * ry3⁻¹⁻¹] := by
  funext i; fin_cases i <;> rfl

theorem sacStep_of_stepRank3_ext {m : ℕ}
    (hm : m ∈ ([0, 1, 4, 5, 10, 11, 12, 13, 41, 42, 53, 54, 150, 163, 164] : List ℕ))
    (R : Relators 3) :
    SacStep m ⟨3, R⟩ ⟨3, stepRank3 m R⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inv (by decide) rfl (by decide) R
  · exact .inv (by decide) rfl (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulPos (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .mulInv (by decide) rfl (by decide) (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R
  · exact .conjPos (by decide) rfl (by decide) (by decide) R
  · exact .conjNeg (by decide) rfl (by decide) (by decide) R

theorem sacWalk_of_applyRank3_ext {ms : List ℕ}
    (hall : ∀ m ∈ ms, m ∈ ([0, 1, 4, 5, 10, 11, 12, 13, 41, 42, 53, 54, 150, 163, 164] : List ℕ))
    (R : Relators 3) :
    SacWalk ms ⟨3, R⟩ ⟨3, applyRank3 R ms⟩ := by
  induction ms generalizing R with
  | nil => exact .nil _
  | cons m ms ih =>
    exact .cons (sacStep_of_stepRank3_ext (hall m (by simp)) R)
      (ih (fun x hx => hall x (by simp [hx])) (stepRank3 m R))

private theorem applyRank3_load_signed (a b c : Word 3) (sPos : Bool) (m : ℕ) :
    applyRank3 ![a, b, c] (List.replicate m (if sPos then 53 else 54)) =
      ![a, b, c * (if sPos then a else a⁻¹) ^ m] := by
  cases sPos <;> (
    simp only [↓reduceIte, Bool.false_eq_true]
    induction m generalizing c with
    | zero => simp [applyRank3]
    | succ m ih => simp only [List.replicate_succ, applyRank3, step3_53, step3_54, ih, pow_succ', ← mul_assoc])

private theorem applyRank3_unload_signed (a b c : Word 3) (sPos : Bool) (m : ℕ) :
    applyRank3 ![a, b, c * (if sPos then a else a⁻¹) ^ m]
      (List.replicate m (if sPos then 54 else 53)) = ![a, b, c] := by
  cases sPos <;> (
    simp only [↓reduceIte, Bool.false_eq_true]
    induction m generalizing c with
    | zero => simp [applyRank3]
    | succ m ih =>
      rw [List.replicate_succ', applyRank3_append, pow_succ', ← mul_assoc, ih]
      simp only [applyRank3, step3_54, step3_53]
      exact congrArg₂ Matrix.vecCons rfl
        (congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons (by group) rfl)))

private theorem applyRank3_peel_signed (d : Word 3) (m r : ℕ) (sPos : Bool) :
    ∀ (q : ℕ) (pref : Word 3),
      let ds := if sPos then d else d⁻¹
      applyRank3 ![d, pref * ds ^ (q * m + r), rz3 * ds ^ m] (repBlockPeel q) =
        ![d, (rz3⁻¹) ^ q * pref * ds ^ r, rz3 * ds ^ m] := by
  intro q
  induction q with
  | zero => intro pref; simp [repBlockPeel, applyRank3]
  | succ q ih =>
    intro pref; dsimp only
    set ds := if sPos then d else d⁻¹
    rw [repBlockPeel, applyRank3_append]
    have hexp : (q + 1) * m + r = (q * m + r) + m := by ring
    have hsplit : pref * ds ^ ((q + 1) * m + r) = (pref * ds ^ (q * m + r)) * ds ^ m := by
      rw [hexp, pow_add, mul_assoc]
    have hstep2 : applyRank3 ![d, pref * ds ^ ((q + 1) * m + r), rz3 * ds ^ m] [42, 150] =
        ![d, (rz3⁻¹ * pref) * ds ^ (q * m + r), rz3 * ds ^ m] := by
      rw [hsplit]; simp only [applyRank3, step3_42, step3_150]
      exact congrArg₂ Matrix.vecCons rfl
        (congrArg₂ Matrix.vecCons (by group) (congrArg₂ Matrix.vecCons rfl rfl))
    rw [hstep2]
    have hq := ih (rz3⁻¹ * pref)
    dsimp only at hq
    rw [hq]
    exact congrArg₂ Matrix.vecCons rfl
      (congrArg₂ Matrix.vecCons (by rw [pow_succ]; group) (congrArg₂ Matrix.vecCons rfl rfl))

private theorem applyRank3_rem_signed (d b c : Word 3) (sPos : Bool) (r : ℕ) :
    applyRank3 ![d, b * (if sPos then d else d⁻¹) ^ r, c]
      (List.replicate r (if sPos then 5 else 4)) = ![d, b, c] := by
  cases sPos <;> (
    simp only [↓reduceIte, Bool.false_eq_true]
    induction r generalizing b with
    | zero => simp [applyRank3]
    | succ r ih =>
      rw [List.replicate_succ', applyRank3_append, pow_succ', ← mul_assoc, ih]
      simp only [applyRank3, step3_5, step3_4]
      exact congrArg₂ Matrix.vecCons rfl
        (congrArg₂ Matrix.vecCons (by group) (congrArg₂ Matrix.vecCons rfl rfl)))

def s1ClearHelper (ePos : Bool) : List ℕ :=
  if ePos then [164, 164, 54, 163, 163] else [163, 163, 54, 164, 164]

def s1Body (sPos ePos : Bool) (m q r : ℕ) : List ℕ :=
  s1ClearHelper ePos ++
  List.replicate m (if sPos then 53 else 54) ++
  repBlockPeel q ++
  List.replicate r (if sPos then 5 else 4) ++
  List.replicate m (if sPos then 54 else 53) ++
  [12] ++
  List.replicate q 41

def s1Route (sPos ePos : Bool) (m q r : ℕ) : List ℕ :=
  s1Body sPos ePos m q r ++ [17, 16, 15]

theorem S1_reused_helper_tail_valid (sPos ePos : Bool) (m q r : ℕ) :
    let xs := if sPos then rx3 else rx3⁻¹
    let yc := if ePos then ry3 ^ 2 else (ry3⁻¹) ^ 2
    (s1Route sPos ePos m q r).length = 2 * m + 3 * q + r + 9 ∧
    SacWalk (s1Route sPos ePos m q r)
      ⟨3, ![rx3, ry3 * xs ^ (q * m + r), rz3 * yc * rx3 * yc⁻¹]⟩ ⟨0, standard 0⟩ := by
  dsimp only
  set xs := if sPos then rx3 else rx3⁻¹
  set yc := if ePos then ry3 ^ 2 else (ry3⁻¹) ^ 2
  have hlen : (s1Route sPos ePos m q r).length = 2 * m + 3 * q + r + 9 := by
    have hc : (s1ClearHelper ePos).length = 5 := by cases ePos <;> rfl
    simp only [s1Route, s1Body, List.length_append, hc, List.length_replicate,
      repBlockPeel_length, List.length_cons, List.length_nil]
    omega
  refine ⟨hlen, ?_⟩
  have hmem : ∀ x ∈ s1Body sPos ePos m q r,
      x ∈ ([0, 1, 4, 5, 10, 11, 12, 13, 41, 42, 53, 54, 150, 163, 164] : List ℕ) := by
    intro x hx
    simp only [s1Body, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with ((((((hx | hx) | hx) | hx) | hx) | rfl) | hx)
    · cases ePos <;> (simp [s1ClearHelper] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp)
    · rw [List.eq_of_mem_replicate hx]; cases sPos <;> simp
    · clear hlen
      induction q with
      | zero => cases hx
      | succ q ih =>
        simp [repBlockPeel] at hx
        rcases hx with rfl | rfl | hx'
        · simp
        · simp
        · exact ih hx'
    · rw [List.eq_of_mem_replicate hx]; cases sPos <;> simp
    · rw [List.eq_of_mem_replicate hx]; cases sPos <;> simp
    · simp
    · rw [List.eq_of_mem_replicate hx]; simp
  have s_body := sacWalk_of_applyRank3_ext hmem ![rx3, ry3 * xs ^ (q * m + r), rz3 * yc * rx3 * yc⁻¹]
  have hclear : applyRank3 ![rx3, ry3 * xs ^ (q * m + r), rz3 * yc * rx3 * yc⁻¹] (s1ClearHelper ePos) =
      ![rx3, ry3 * xs ^ (q * m + r), rz3] := by
    cases ePos <;> (
      dsimp [s1ClearHelper, yc]
      simp only [applyRank3, step3_164, step3_163, step3_54]
      exact congrArg₂ Matrix.vecCons rfl
        (congrArg₂ Matrix.vecCons rfl (congrArg₂ Matrix.vecCons (by rw [pow_two]; group) rfl)))
  have hbody_end : applyRank3 ![rx3, ry3 * xs ^ (q * m + r), rz3 * yc * rx3 * yc⁻¹]
      (s1Body sPos ePos m q r) = ![rx3, ry3, rz3] := by
    unfold s1Body
    simp only [applyRank3_append]
    rw [hclear]
    rw [applyRank3_load_signed rx3 (ry3 * xs ^ (q * m + r)) rz3 sPos m]
    have hpeel := applyRank3_peel_signed rx3 m r sPos q ry3
    dsimp only at hpeel
    rw [show (if sPos then rx3 else rx3⁻¹) = xs from rfl] at hpeel ⊢
    rw [hpeel]
    have hrem := applyRank3_rem_signed rx3 ((rz3⁻¹) ^ q * ry3) (rz3 * xs ^ m) sPos r
    rw [show (if sPos then rx3 else rx3⁻¹) = xs from rfl] at hrem
    rw [hrem]
    have hunload := applyRank3_unload_signed rx3 ((rz3⁻¹) ^ q * ry3) rz3 sPos m
    rw [show (if sPos then rx3 else rx3⁻¹) = xs from rfl] at hunload
    rw [hunload]
    have h12 : applyRank3 ![rx3, (rz3⁻¹) ^ q * ry3, rz3] [12] = ![rx3, ry3 * (rz3⁻¹) ^ q, rz3] := by
      simp only [applyRank3, step3_12]
      exact congrArg₂ Matrix.vecCons rfl
        (congrArg₂ Matrix.vecCons (by group) (congrArg₂ Matrix.vecCons rfl rfl))
    rw [h12, applyRank3_rep41]
  rw [hbody_end] at s_body
  have hstab_std : AC.stabilize (standard 2) (Fin.last 2) (Fin.last 2) = ![rx3, ry3, rz3] := by
    funext k
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · have hc : (⟨0, hk⟩ : Fin 3) = (Fin.last 2).succAbove 0 := rfl
      rw [hc]; unfold AC.stabilize; rw [Fin.insertNth_apply_succAbove]; rfl
    · have hc : (⟨1, hk⟩ : Fin 3) = (Fin.last 2).succAbove 1 := rfl
      rw [hc]; unfold AC.stabilize; rw [Fin.insertNth_apply_succAbove]; rfl
    · have hc : (⟨2, hk⟩ : Fin 3) = Fin.last 2 := rfl
      rw [hc]; simp [AC.stabilize, rz3]
    · omega
  have s_17 : SacStep 17 ⟨3, ![rx3, ry3, rz3]⟩ ⟨2, standard 2⟩ := by
    rw [← hstab_std]; exact .destab (standard 2) (Fin.last 2) (Fin.last 2)
  exact sacWalk_append s_body (.cons s_17 sacWalk_standard2_16_15)

end OneHelper
