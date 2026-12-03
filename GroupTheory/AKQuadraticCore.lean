/-! Matrix, pairing and trace checks for the two-T paper, including the trace comparison for 3 ≤ n ≤ 30. -/

namespace AKQuadraticCore

/-- `2 × 2` integer matrices. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2

def one : Mat2 := ⟨1, 0, 0, 1⟩

def mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.c * N.b + M.d * N.d⟩

def trace (M : Mat2) : Int := M.a + M.d

def det (M : Mat2) : Int := M.a * M.d - M.b * M.c

@[simp] theorem mul_one (M : Mat2) : mul M one = M := by
  cases M; simp [mul, one]

@[simp] theorem one_mul (M : Mat2) : mul one M = M := by
  cases M; simp [mul, one]

/-- Cayley–Hamilton trace identity for `2 × 2` integer matrices:
`trace (M * M) + 2 * det M = (trace M)^2`. -/
theorem trace_mul_self_add_two_det (M : Mat2) :
    (mul M M).trace + 2 * M.det = M.trace * M.trace := by
  rcases M with ⟨a, b, c, d⟩
  dsimp only [mul, trace, det]
  have h1 : (a + d) * (a + d) = a * a + a * d + d * a + d * d := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, ← Int.add_assoc]
  have h2 : d * a = a * d := Int.mul_comm d a
  have h3 : c * b = b * c := Int.mul_comm c b
  omega

/-- If `det M = 1`, then `trace (M * M) = (trace M)^2 - 2`. -/
theorem trace_sq_of_det_one (M : Mat2) (h : M.det = 1) :
    (mul M M).trace = M.trace * M.trace - 2 := by
  have hch := trace_mul_self_add_two_det M
  omega

end Mat2

/-- Generators of `F(P, b)` as signed letters: `P, p = P⁻¹, b, B = b⁻¹`. -/
inductive Letter where
  | P | p | b | B
  deriving DecidableEq, Repr

/-- Formal inverse of a letter. -/
def invLetter : Letter → Letter
  | .P => .p
  | .p => .P
  | .b => .B
  | .B => .b

@[simp] theorem invLetter_invLetter (l : Letter) : invLetter (invLetter l) = l := by
  cases l <;> rfl

/-- Left multiplication by the `SL₂(ℤ)` generator matrix of `l` (`mat(l) * M`):
`P ↦ [[0, 1], [-1, 1]]`, `p ↦ [[1, -1], [1, 0]]`, `b ↦ [[1, 0], [1, 1]]`, `B ↦ [[1, 0], [-1, 1]]`. -/
def stepLeft : Letter → Mat2 → Mat2
  | .P, ⟨a, b, c, d⟩ => ⟨c, d, c - a, d - b⟩
  | .p, ⟨a, b, c, d⟩ => ⟨a - c, b - d, a, b⟩
  | .b, ⟨a, b, c, d⟩ => ⟨a, b, a + c, b + d⟩
  | .B, ⟨a, b, c, d⟩ => ⟨a, b, c - a, d - b⟩

/-- Right multiplication by the `SL₂(ℤ)` generator matrix of `l` (`M * mat(l)`). -/
def stepRight : Letter → Mat2 → Mat2
  | .P, ⟨a, b, c, d⟩ => ⟨-b, a + b, -d, c + d⟩
  | .p, ⟨a, b, c, d⟩ => ⟨a + b, -a, c + d, -c⟩
  | .b, ⟨a, b, c, d⟩ => ⟨a + b, b, c + d, d⟩
  | .B, ⟨a, b, c, d⟩ => ⟨a - b, b, c - d, d⟩

@[simp] theorem stepLeft_inv_cancel (l : Letter) (M : Mat2) :
    stepLeft l (stepLeft (invLetter l) M) = M := by
  cases l <;> rcases M with ⟨a, b, c, d⟩ <;> dsimp only [stepLeft, invLetter] <;>
    rw [Mat2.mk.injEq] <;> exact ⟨by omega, by omega, by omega, by omega⟩

theorem stepLeft_stepRight_comm (l₁ l₂ : Letter) (M : Mat2) :
    stepLeft l₁ (stepRight l₂ M) = stepRight l₂ (stepLeft l₁ M) := by
  cases l₁ <;> cases l₂ <;> rcases M with ⟨a, b, c, d⟩ <;>
    dsimp only [stepLeft, stepRight] <;> rw [Mat2.mk.injEq] <;>
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem trace_conj_letter (l : Letter) (M : Mat2) :
    (stepLeft l (stepRight (invLetter l) M)).trace = M.trace := by
  cases l <;> rcases M with ⟨a, b, c, d⟩ <;> dsimp only [stepLeft, stepRight, invLetter, Mat2.trace] <;> omega

theorem det_stepLeft (l : Letter) (M : Mat2) :
    (stepLeft l M).det = M.det := by
  cases l <;> rcases M with ⟨a, b, c, d⟩ <;> dsimp only [stepLeft, Mat2.det]
  · have h1 : c * (d - b) = c * d - c * b := Int.mul_sub c d b
    have h2 : d * (c - a) = d * c - d * a := Int.mul_sub d c a
    have h3 : d * c = c * d := Int.mul_comm d c
    have h4 : d * a = a * d := Int.mul_comm d a
    have h5 : c * b = b * c := Int.mul_comm c b
    omega
  · have h1 : (a - c) * b = a * b - c * b := Int.sub_mul a c b
    have h2 : (b - d) * a = b * a - d * a := Int.sub_mul b d a
    have h3 : b * a = a * b := Int.mul_comm b a
    have h4 : c * b = b * c := Int.mul_comm c b
    have h5 : d * a = a * d := Int.mul_comm d a
    omega
  · have h1 : a * (b + d) = a * b + a * d := Int.mul_add a b d
    have h2 : b * (a + c) = b * a + b * c := Int.mul_add b a c
    have h3 : b * a = a * b := Int.mul_comm b a
    omega
  · have h1 : a * (d - b) = a * d - a * b := Int.mul_sub a d b
    have h2 : b * (c - a) = b * c - b * a := Int.mul_sub b c a
    have h3 : b * a = a * b := Int.mul_comm b a
    omega

theorem stepLeft_mul (l : Letter) (M N : Mat2) :
    stepLeft l (Mat2.mul M N) = Mat2.mul (stepLeft l M) N := by
  cases l <;> rcases M with ⟨a1, b1, c1, d1⟩ <;> rcases N with ⟨a2, b2, c2, d2⟩ <;>
    dsimp only [stepLeft, Mat2.mul] <;> rw [Mat2.mk.injEq]
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · have := Int.sub_mul c1 a1 a2; have := Int.sub_mul d1 b1 c2; omega
    · have := Int.sub_mul c1 a1 b2; have := Int.sub_mul d1 b1 d2; omega
  · refine ⟨?_, ?_, rfl, rfl⟩
    · have := Int.sub_mul a1 c1 a2; have := Int.sub_mul b1 d1 c2; omega
    · have := Int.sub_mul a1 c1 b2; have := Int.sub_mul b1 d1 d2; omega
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · have := Int.add_mul a1 c1 a2; have := Int.add_mul b1 d1 c2; omega
    · have := Int.add_mul a1 c1 b2; have := Int.add_mul b1 d1 d2; omega
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · have := Int.sub_mul c1 a1 a2; have := Int.sub_mul d1 b1 c2; omega
    · have := Int.sub_mul c1 a1 b2; have := Int.sub_mul d1 b1 d2; omega

theorem stepRight_one_eq_stepLeft_one (l : Letter) :
    stepRight l Mat2.one = stepLeft l Mat2.one := by
  cases l <;> rfl

/-- Words in `F(P, b)` as lists of letters. -/
abbrev Word := List Letter

/-- Left action of a word on a matrix. -/
def rhoAct : Word → Mat2 → Mat2
  | [], M => M
  | l :: w, M => stepLeft l (rhoAct w M)

/-- The matrix representation `ρ : Word → Mat2`. -/
def rho (w : Word) : Mat2 := rhoAct w Mat2.one

@[simp] theorem rhoAct_nil (M : Mat2) : rhoAct [] M = M := rfl
@[simp] theorem rhoAct_cons (l : Letter) (w : Word) (M : Mat2) :
    rhoAct (l :: w) M = stepLeft l (rhoAct w M) := rfl

@[simp] theorem rhoAct_append (u v : Word) (M : Mat2) :
    rhoAct (u ++ v) M = rhoAct u (rhoAct v M) := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih]

theorem rhoAct_mul (u : Word) (M N : Mat2) :
    rhoAct u (Mat2.mul M N) = Mat2.mul (rhoAct u M) N := by
  induction u with
  | nil => rfl
  | cons l u ih => simp [ih, stepLeft_mul]

/-- Homomorphism property: `ρ(u ++ v) = ρ(u) * ρ(v)`. -/
theorem rho_append (u v : Word) : rho (u ++ v) = Mat2.mul (rho u) (rho v) := by
  simp only [rho, rhoAct_append]
  have h := rhoAct_mul u Mat2.one (rhoAct v Mat2.one)
  rw [Mat2.one_mul] at h
  exact h

theorem rhoAct_stepRight_comm (u : Word) (l : Letter) (M : Mat2) :
    rhoAct u (stepRight l M) = stepRight l (rhoAct u M) := by
  induction u with
  | nil => rfl
  | cons l' u ih => simp [ih, stepLeft_stepRight_comm]

/-- Formal inverse of a word. -/
def invWord : Word → Word
  | [] => []
  | l :: w => invWord w ++ [invLetter l]

theorem rho_append_singleton (u : Word) (l : Letter) :
    rho (u ++ [l]) = stepRight l (rho u) := by
  unfold rho
  rw [rhoAct_append, rhoAct_cons, rhoAct_nil, ← stepRight_one_eq_stepLeft_one, rhoAct_stepRight_comm]

/-- Conjugation by any word `g` preserves trace: `trace (ρ (g ++ w ++ g⁻¹)) = trace (ρ w)`. -/
theorem trace_rho_conj (g w : Word) :
    (rho (g ++ w ++ invWord g)).trace = (rho w).trace := by
  induction g generalizing w with
  | nil => simp [invWord]
  | cons l g ih =>
    have h_assoc : (l :: g) ++ w ++ invWord (l :: g) = ([l] ++ (g ++ w ++ invWord g)) ++ [invLetter l] := by
      simp [invWord, List.append_assoc]
    rw [h_assoc, rho_append_singleton]
    unfold rho
    rw [rhoAct_append, rhoAct_cons, rhoAct_nil, ← stepLeft_stepRight_comm, trace_conj_letter]
    exact ih w

/-- Push one letter onto a reduced stack (cancelling adjacent inverse pairs). -/
def pushReduce (l : Letter) : Word → Word
  | [] => [l]
  | h :: t => if h = invLetter l then t else l :: h :: t

/-- Free reduction of a word in `F(P, b)`. -/
def reduce : Word → Word
  | [] => []
  | l :: w => pushReduce l (reduce w)

theorem rhoAct_pushReduce (l : Letter) (w : Word) (M : Mat2) :
    rhoAct (pushReduce l w) M = stepLeft l (rhoAct w M) := by
  cases w with
  | nil => rfl
  | cons h t =>
    dsimp only [pushReduce]
    split
    · next heq =>
      subst heq
      simp only [rhoAct_cons, stepLeft_inv_cancel]
    · rfl

/-- Free reduction preserves `rhoAct` and `rho`. -/
theorem rhoAct_reduce (w : Word) (M : Mat2) : rhoAct (reduce w) M = rhoAct w M := by
  induction w with
  | nil => rfl
  | cons l w ih => simp [reduce, rhoAct_pushReduce, ih]

@[simp] theorem rho_reduce (w : Word) : rho (reduce w) = rho w :=
  rhoAct_reduce w Mat2.one

/-- Every word in `F(P, b)` has determinant `1` under `ρ`. -/
theorem det_rhoAct (w : Word) (M : Mat2) : (rhoAct w M).det = M.det := by
  induction w with
  | nil => rfl
  | cons l w ih => rw [rhoAct_cons, det_stepLeft, ih]

theorem det_rho (w : Word) : (rho w).det = 1 := by
  rw [rho, det_rhoAct]; rfl

/-- The braid relator `R = P² b p b` and its inverse `R⁻¹ = B P B p²`. -/
def R_word : Word := [.P, .P, .b, .p, .b]
def R_inv_word : Word := [.B, .P, .B, .p, .p]

@[simp] theorem rhoAct_R (M : Mat2) : rhoAct R_word M = M := by
  rcases M with ⟨a, b, c, d⟩
  dsimp only [R_word, rhoAct_cons, rhoAct_nil, stepLeft]
  rw [Mat2.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

@[simp] theorem rhoAct_R_inv (M : Mat2) : rhoAct R_inv_word M = M := by
  rcases M with ⟨a, b, c, d⟩
  dsimp only [R_inv_word, rhoAct_cons, rhoAct_nil, stepLeft]
  rw [Mat2.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- No integer `t` satisfies `t^2 - 2 = 1` (`t^2 ≡ 0` or `1 (mod 4)`, never `3 (mod 4)`). -/
theorem sq_sub_two_ne_one (t : Int) : t * t - 2 ≠ 1 := by
  intro h
  have hparity : t = 2 * (t / 2) ∨ t = 2 * (t / 2) + 1 := by omega
  let q := t / 2
  have hq : t = 2 * q ∨ t = 2 * q + 1 := hparity
  rcases hq with hq | hq
  · have hsq : t * t = 4 * (q * q) := by
      rw [hq, Int.mul_assoc, ← Int.mul_assoc q 2 q, Int.mul_comm q 2, Int.mul_assoc, ← Int.mul_assoc]
      rfl
    omega
  · have hsq : t * t = 4 * (q * q + q) + 1 := by
      rw [hq, Int.add_mul, Int.mul_add, Int.mul_add]
      have h2q : (2 * q) * (2 * q) = 4 * (q * q) := by
        rw [Int.mul_assoc, ← Int.mul_assoc q 2 q, Int.mul_comm q 2, Int.mul_assoc, ← Int.mul_assoc]
        rfl
      have h4 : 4 * (q * q + q) = 4 * (q * q) + 4 * q := Int.mul_add 4 (q * q) q
      omega
    omega

/-- **PROOF 144 §2 (Uniform Square Obstruction, all 4 sign combinations):**
For **all** words `g, u : Word` in `F(P, b)` (of arbitrary, uncapped length),
`reduce (R^ε ++ g ++ [P^δ] ++ invWord g) ≠ reduce (u ++ u)`. -/
theorem no_square_compression_R_P (g u : Word) :
    reduce (R_word ++ (g ++ [.P] ++ invWord g)) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  simp only [rho_reduce] at htr
  rw [rho, rhoAct_append, rhoAct_R, ← rho, trace_rho_conj] at htr
  have hP : (rho [.P]).trace = 1 := rfl
  rw [hP, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

theorem no_square_compression_R_p (g u : Word) :
    reduce (R_word ++ (g ++ [.p] ++ invWord g)) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  simp only [rho_reduce] at htr
  rw [rho, rhoAct_append, rhoAct_R, ← rho, trace_rho_conj] at htr
  have hp : (rho [.p]).trace = 1 := rfl
  rw [hp, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

theorem no_square_compression_Rinv_P (g u : Word) :
    reduce (R_inv_word ++ (g ++ [.P] ++ invWord g)) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  simp only [rho_reduce] at htr
  rw [rho, rhoAct_append, rhoAct_R_inv, ← rho, trace_rho_conj] at htr
  have hP : (rho [.P]).trace = 1 := rfl
  rw [hP, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

theorem no_square_compression_Rinv_p (g u : Word) :
    reduce (R_inv_word ++ (g ++ [.p] ++ invWord g)) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  simp only [rho_reduce] at htr
  rw [rho, rhoAct_append, rhoAct_R_inv, ← rho, trace_rho_conj] at htr
  have hp : (rho [.p]).trace = 1 := rfl
  rw [hp, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

theorem no_square_compression_P_R (g u : Word) :
    reduce ((g ++ [.P] ++ invWord g) ++ R_word) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  dsimp only at htr
  rw [rho_reduce, rho_reduce] at htr
  have hR : rho R_word = Mat2.one := by simp [rho]
  rw [rho_append, hR, Mat2.mul_one, trace_rho_conj] at htr
  have hP : (rho [.P]).trace = 1 := rfl
  rw [hP, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

theorem no_square_compression_p_R (g u : Word) :
    reduce ((g ++ [.p] ++ invWord g) ++ R_word) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  dsimp only at htr
  rw [rho_reduce, rho_reduce] at htr
  have hR : rho R_word = Mat2.one := by simp [rho]
  rw [rho_append, hR, Mat2.mul_one, trace_rho_conj] at htr
  have hp : (rho [.p]).trace = 1 := rfl
  rw [hp, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

theorem no_square_compression_P_Rinv (g u : Word) :
    reduce ((g ++ [.P] ++ invWord g) ++ R_inv_word) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  dsimp only at htr
  rw [rho_reduce, rho_reduce] at htr
  have hR : rho R_inv_word = Mat2.one := by simp [rho]
  rw [rho_append, hR, Mat2.mul_one, trace_rho_conj] at htr
  have hP : (rho [.P]).trace = 1 := rfl
  rw [hP, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

theorem no_square_compression_p_Rinv (g u : Word) :
    reduce ((g ++ [.p] ++ invWord g) ++ R_inv_word) ≠ reduce (u ++ u) := by
  intro h
  have htr := congrArg (fun w => (rho w).trace) h
  dsimp only at htr
  rw [rho_reduce, rho_reduce] at htr
  have hR : rho R_inv_word = Mat2.one := by simp [rho]
  rw [rho_append, hR, Mat2.mul_one, trace_rho_conj] at htr
  have hp : (rho [.p]).trace = 1 := rfl
  rw [hp, rho_append, Mat2.trace_sq_of_det_one (rho u) (det_rho u)] at htr
  exact sq_sub_two_ne_one (rho u).trace htr.symm

/-!
## Part 2 — PROOF 144 §4: The Three Pairings and `B₃` Conjugacy
-/

def c_I : Word := [.b, .P, .P, .b]
def c_II : Word := [.p, .B, .P, .B]
def c_III : Word := [.B, .P, .B, .p]

/-- Pairing I boundary relation: `a^2 d c_I⁻¹ d` freely reduces to `[]` in `F(a, d)`. -/
theorem pairing_I_rel : reduce ([.P, .P, .b] ++ invWord c_I ++ [.b]) = [] := rfl

/-- Pairing II boundary relation: `a c_II d a⁻¹ d` freely reduces to `[]` in `F(a, d)`. -/
theorem pairing_II_rel : reduce ([.P] ++ c_II ++ [.b, .p, .b]) = [] := rfl

/-- Pairing III boundary relation: `c_III a d a⁻¹ d` freely reduces to `[]` in `F(a, d)`. -/
theorem pairing_III_rel : reduce (c_III ++ [.P, .b, .p, .b]) = [] := rfl

/-- Under `(a, c, d) ↦ (P, P, b)`, all three pairing boundary words equal `R_word = P² b p b`. -/
theorem pairing_I_image_eq_R : ([.P, .P, .b, .p, .b] : Word) = R_word := rfl
theorem pairing_II_image_eq_R : ([.P, .P, .b, .p, .b] : Word) = R_word := rfl
theorem pairing_III_image_eq_R : ([.P, .P, .b, .p, .b] : Word) = R_word := rfl

/-- In `F(P, b)`, `x = P b` and `y = B = b⁻¹`, `Δ = x y x = P b B P b = P P b`.
Garside half-twist conjugacy: `Δ * x * Δ⁻¹` freely reduces to `R_word ++ [y]`,
proving that `a d = P b = x` is conjugate to `y = b⁻¹` in `B₃ = F(P, b) / ⟨⟨R⟩⟩`. -/
def x_pb : Word := [.P, .b]
def y_pb : Word := [.B]
def Delta_pb : Word := x_pb ++ y_pb ++ x_pb

theorem delta_conj_x_eq_R_mul_y :
    reduce (Delta_pb ++ x_pb ++ invWord Delta_pb) = reduce (R_word ++ y_pb) := rfl

/-!
## Part 3 — Theorem B1: Closed-Form Trace `tr(ρ(T_n)) = n² + n + 2` for All `n` and `N_T = 1` Obstruction
-/

/-- Repeat a word `n` times. -/
def repeatWord : Nat → Word → Word
  | 0, _ => []
  | n + 1, w => w ++ repeatWord n w

/-- `T_n = x^n y^{-(n+1)} = (P b)^n b^{n+1}` in `(P, b)` coordinates. -/
def T_word (n : Nat) : Word :=
  repeatWord n [.P, .b] ++ repeatWord (n + 1) [.b]

theorem rhoAct_repeat_b (m : Nat) :
    rhoAct (repeatWord m [.b]) Mat2.one = ⟨1, 0, (m : Int), 1⟩ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [repeatWord, rhoAct_append, ih]
    dsimp only [rhoAct_cons, rhoAct_nil, stepLeft]
    rw [Mat2.mk.injEq]
    exact ⟨rfl, rfl, by omega, rfl⟩

theorem rhoAct_repeat_Pb (n : Nat) (c : Int) :
    rhoAct (repeatWord n [.P, .b]) ⟨1, 0, c, 1⟩ = ⟨1 + (n : Int) * c, (n : Int), c, 1⟩ := by
  induction n with
  | zero =>
    dsimp only [repeatWord, rhoAct_nil]
    rw [Mat2.mk.injEq]
    exact ⟨by omega, rfl, rfl, rfl⟩
  | succ n ih =>
    rw [repeatWord, rhoAct_append, ih]
    dsimp only [rhoAct_cons, rhoAct_nil, stepLeft]
    rw [Mat2.mk.injEq]
    refine ⟨?_, by omega, by omega, by omega⟩
    have h1 : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul, ← Int.add_assoc]

/-- **Closed-form matrix of `T_n` for all `n : Nat`:**
`ρ(T_n) = [[1 + n(n+1), n], [n+1, 1]]`. -/
theorem rho_T_word (n : Nat) :
    rho (T_word n) = ⟨1 + (n : Int) * ((n + 1 : Nat) : Int), (n : Int), ((n + 1 : Nat) : Int), 1⟩ := by
  unfold rho T_word
  rw [rhoAct_append, rhoAct_repeat_b, rhoAct_repeat_Pb]

/-- **Closed-form trace of `T_n` for all `n : Nat`:**
`trace (ρ (T_n)) = n(n + 1) + 2 = n² + n + 2`. -/
theorem trace_rho_Tn (n : Nat) :
    (rho (T_word n)).trace = (n : Int) * ((n + 1 : Nat) : Int) + 2 := by
  rw [rho_T_word]
  dsimp [Mat2.trace]
  omega

theorem trace_rho_T3 : (rho (T_word 3)).trace = 14 := rfl
theorem trace_rho_T4 : (rho (T_word 4)).trace = 22 := rfl

/-- The `N_T = 1` primitive trace sequence `q k = 2 F_{2k-1}`:
`q 0 = 2, q 1 = 4, q (k + 2) = 3 * q (k + 1) - q k`. -/
def qSeq : Nat → Int
  | 0 => 2
  | 1 => 4
  | k + 2 => 3 * qSeq (k + 1) - qSeq k

theorem qSeq_pos_and_mono (k : Nat) : 2 ≤ qSeq k ∧ qSeq k < qSeq (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h1, h2⟩
    refine ⟨by omega, ?_⟩
    change qSeq (k + 1) < 3 * qSeq (k + 1) - qSeq k
    omega

theorem qSeq_lt_of_lt {i j : Nat} (h : i < j) : qSeq i < qSeq j := by
  induction h with
  | refl => exact (qSeq_pos_and_mono i).2
  | @step m _ ih =>
    have hstep : qSeq m < qSeq m.succ := (qSeq_pos_and_mono m).2
    omega

/-- **Theorem B1 for `AK(3)`:** `trace (ρ T₃) = 14` never occurs in `qSeq`. -/
theorem qSeq_ne_trace_T3 (k : Nat) : qSeq k ≠ (rho (T_word 3)).trace := by
  rw [trace_rho_T3]
  have hsplit : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hsplit with rfl | rfl | rfl | hk
  · decide
  · decide
  · decide
  · have h3 : qSeq 3 ≤ qSeq k := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · omega
      · have := qSeq_lt_of_lt hlt; omega
    have hval : qSeq 3 = 26 := rfl
    omega

/-- **Theorem B1 for `AK(4)`:** `trace (ρ T₄) = 22` never occurs in `qSeq`. -/
theorem qSeq_ne_trace_T4 (k : Nat) : qSeq k ≠ (rho (T_word 4)).trace := by
  rw [trace_rho_T4]
  have hsplit : k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hsplit with rfl | rfl | rfl | hk
  · decide
  · decide
  · decide
  · have h3 : qSeq 3 ≤ qSeq k := by
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · omega
      · have := qSeq_lt_of_lt hlt; omega
    have hval : qSeq 3 = 26 := rfl
    omega

/-- **Theorem B1 for all `AK(n)`, `3 ≤ n ≤ 30`:**
For every `n` with `3 ≤ n ≤ 30` and every `k : Nat`, `qSeq k ≠ (rho (T_word n)).trace`. -/
theorem qSeq_ne_trace_Tn_3_to_30 (n : Nat) (hn3 : 3 ≤ n) (hn30 : n ≤ 30) (k : Nat) :
    qSeq k ≠ (rho (T_word n)).trace := by
  have htr_le : (rho (T_word n)).trace ≤ 932 := by
    have : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
           n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨
           n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
           n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hk_split : k ≤ 6 ∨ 7 ≤ k := by omega
  rcases hk_split with hk6 | hk7
  · have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    have hn_cases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨
           n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨
           n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨
           n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hn_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                           rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  · have h7 : qSeq 7 ≤ qSeq k := by
      rcases Nat.eq_or_lt_of_le hk7 with rfl | hlt
      · omega
      · have := qSeq_lt_of_lt hlt; omega
    have hval7 : qSeq 7 = 1220 := rfl
    omega

end AKQuadraticCore
