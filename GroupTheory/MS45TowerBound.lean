/-
  Formal Lean 4.29.1 audit of MS-45 (`pivot-review.tex` §§3, 6):
  1. `SL_2(Z)` / `PSL_2(Z)` free-product (`Z_2 * Z_3`) ping-pong on integer cones,
     uniqueness of minimal positive shear words, and `SL_2(F_2)` (`S_3`) shear parity.
  2. Exact finish lower bound `≥ N + 2` (shears + inversions) on the literal 101
     checkpoint exponent matrix `M_101 N = [[-1, 1], [N-1, -N]]` for all `N ≥ 2`,
     yielding `(2N - 2) + (N + 2) + 1 = 3N + 1` once paired with build + conjugation.
  3. Three-phase tower finish bound `≥ N - 1` shears plus disjoint inversion accounting
     for both `δ = +1` and `δ = -1`, yielding `3N + 1` for all `N ≥ 2`.

  Zero external dependencies; compiled with `-DautoImplicit=false -DwarningAsError=true`
  and verified via `leanchecker` + `collectAxioms`.
-/

namespace MS45

/-! ## 1. 2×2 Integer Matrices, Shears, and Inversions -/

structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

namespace Mat2

def id : Mat2 := ⟨1, 0, 0, 1⟩
def negId : Mat2 := ⟨-1, 0, 0, -1⟩
def inv0 : Mat2 := ⟨-1, 0, 0, 1⟩
def inv1 : Mat2 := ⟨1, 0, 0, -1⟩

def mul (x y : Mat2) : Mat2 :=
  ⟨ x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
    x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d ⟩

instance : Mul Mat2 := ⟨mul⟩

theorem mul_def (x y : Mat2) : x * y = mul x y := rfl

def neg (x : Mat2) : Mat2 := ⟨-x.a, -x.b, -x.c, -x.d⟩

def det (x : Mat2) : Int := x.a * x.d - x.b * x.c

theorem mul_assoc (x y z : Mat2) : (x * y) * z = x * (y * z) := by
  cases x; cases y; cases z
  simp only [mul_def, mul, Mat2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega

theorem id_mul (x : Mat2) : id * x = x := by
  cases x; simp [id, mul_def, mul]

theorem mul_id (x : Mat2) : x * id = x := by
  cases x; simp [id, mul_def, mul]

theorem negId_mul (x : Mat2) : negId * x = neg x := by
  cases x; simp [negId, neg, mul_def, mul]

theorem mul_negId (x : Mat2) : x * negId = neg x := by
  cases x; simp [negId, neg, mul_def, mul]

theorem neg_neg (x : Mat2) : neg (neg x) = x := by
  cases x; simp [neg]

theorem neg_mul (x y : Mat2) : neg x * y = neg (x * y) := by
  cases x; cases y
  simp only [neg, mul_def, mul, Mat2.mk.injEq, Int.neg_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem mul_neg (x y : Mat2) : x * neg y = neg (x * y) := by
  cases x; cases y
  simp only [neg, mul_def, mul, Mat2.mk.injEq, Int.mul_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem neg_eq_neg_iff (x y : Mat2) : neg x = neg y ↔ x = y := by
  cases x; cases y; simp only [neg, Mat2.mk.injEq]; constructor <;> intro h <;> omega

theorem neg_ne_self_of_det_one {x : Mat2} (hdet : det x = 1) : neg x ≠ x := by
  intro h
  cases x with | mk a b c d =>
  simp only [neg, Mat2.mk.injEq] at h
  have ha : a = 0 := by omega
  have hb : b = 0 := by omega
  rw [ha, hb] at hdet
  simp [det] at hdet

private theorem swap4 (u v w z : Int) :
    (u * v) * (w * z) = (u * z) * (w * v) := by
  have h1 : v * (w * z) = z * (w * v) := by
    rw [← Int.mul_assoc, Int.mul_comm (v * w) z, Int.mul_comm v w]
  rw [Int.mul_assoc, h1, ← Int.mul_assoc]

private theorem pair4 (u v w z : Int) :
    (u * v) * (w * z) = (u * w) * (v * z) := by
  rw [Int.mul_assoc, Int.mul_left_comm v w z, ← Int.mul_assoc]

theorem det_mul (x y : Mat2) : det (x * y) = det x * det y := by
  cases x with | mk a b c d =>
  cases y with | mk a1 b1 c1 d1 =>
  simp only [det, mul_def, mul, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have e1 : (a * a1) * (c * b1) = (a * b1) * (c * a1) := swap4 a a1 c b1
  have e2 : (b * c1) * (d * d1) = (b * d1) * (d * c1) := swap4 b c1 d d1
  have e3 : (a * a1) * (d * d1) = (a * d) * (a1 * d1) := pair4 a a1 d d1
  have e4 : (b * c1) * (c * b1) = (b * c) * (b1 * c1) := by
    rw [pair4 b c1 c b1, Int.mul_comm c1 b1]
  have e5 : (a * b1) * (d * c1) = (a * d) * (b1 * c1) := pair4 a b1 d c1
  have e6 : (b * d1) * (c * a1) = (b * c) * (a1 * d1) := by
    rw [pair4 b d1 c a1, Int.mul_comm d1 a1]
  omega

theorem det_id : det id = 1 := by decide
theorem det_negId : det negId = 1 := by decide
theorem det_inv0 : det inv0 = -1 := by decide
theorem det_inv1 : det inv1 = -1 := by decide

-- Free product generators of PSL_2(Z)
def A : Mat2 := ⟨0, -1, 1, 0⟩
def B : Mat2 := ⟨0, 1, -1, 1⟩
def B2 : Mat2 := ⟨-1, 1, -1, 0⟩

-- Four elementary shears
def U : Mat2 := ⟨1, 1, 0, 1⟩
def L : Mat2 := ⟨1, 0, 1, 1⟩
def Uinv : Mat2 := ⟨1, -1, 0, 1⟩
def Linv : Mat2 := ⟨1, 0, -1, 1⟩

theorem AA : A * A = negId := by decide
theorem BB : B * B = B2 := by decide
theorem B_B2 : B * B2 = negId := by decide
theorem B2_B : B2 * B = negId := by decide
theorem B2_B2 : B2 * B2 = neg B := by decide

theorem U_eq : U = B2 * A := by decide
theorem L_eq : L = B * A := by decide
theorem Uinv_eq : Uinv = A * B := by decide
theorem Linv_eq : Linv = A * B2 := by decide

theorem det_U : det U = 1 := by decide
theorem det_L : det L = 1 := by decide
theorem det_Uinv : det Uinv = 1 := by decide
theorem det_Linv : det Linv = 1 := by decide

end Mat2

inductive ShearOp where
  | U | L | Uinv | Linv
  deriving DecidableEq, Repr

def ShearOp.mat : ShearOp → Mat2
  | .U => Mat2.U
  | .L => Mat2.L
  | .Uinv => Mat2.Uinv
  | .Linv => Mat2.Linv

/-- `evalShears (s :: ss) = s.mat * evalShears ss` (left-to-right product). -/
def evalShears : List ShearOp → Mat2
  | [] => Mat2.id
  | s :: ss => s.mat * evalShears ss

theorem evalShears_append (xs ys : List ShearOp) :
    evalShears (xs ++ ys) = evalShears xs * evalShears ys := by
  induction xs with
  | nil => simp [evalShears, Mat2.id_mul]
  | cons x xs ih => simp [List.cons_append, evalShears, ih, Mat2.mul_assoc]

theorem det_evalShears (xs : List ShearOp) : Mat2.det (evalShears xs) = 1 := by
  induction xs with
  | nil => exact Mat2.det_id
  | cons x xs ih =>
    rw [evalShears, Mat2.det_mul, ih]
    cases x <;> simp [ShearOp.mat, Mat2.det_U, Mat2.det_L, Mat2.det_Uinv, Mat2.det_Linv]

/-! ## 2. Mod-2 Shear Parity (`SL_2(Z) → SL_2(F_2) ≅ S_3 → Z_2`) -/

abbrev Mod2Mat := Bool × Bool × Bool × Bool

def oddBool (z : Int) : Bool := decide (z % 2 = 1)

def Mat2.mod2 (x : Mat2) : Mod2Mat :=
  (oddBool x.a, oddBool x.b, oddBool x.c, oddBool x.d)

def mulMod2 (x y : Mod2Mat) : Mod2Mat :=
  let (a, b, c, d) := x
  let (a1, b1, c1, d1) := y
  ( xor (a && a1) (b && c1), xor (a && b1) (b && d1),
    xor (c && a1) (d && c1), xor (c && b1) (d && d1) )

def detMod2 (x : Mod2Mat) : Bool :=
  let (a, b, c, d) := x
  xor (a && d) (b && c)

private theorem int_mul_mod_two (u v : Int) : (u * v) % 2 = ((u % 2) * (v % 2)) % 2 := by
  have hu : u = 2 * (u / 2) + u % 2 := by omega
  have hv : v = 2 * (v / 2) + v % 2 := by omega
  have hq : (2 * (u / 2)) * (2 * (v / 2)) = 2 * (2 * ((u / 2) * (v / 2))) := by
    rw [Int.mul_assoc 2 (u / 2) (2 * (v / 2)), Int.mul_left_comm (u / 2) 2 (v / 2)]
  have hm1 : (2 * (u / 2)) * (v % 2) = 2 * ((u / 2) * (v % 2)) := Int.mul_assoc _ _ _
  have hm2 : (u % 2) * (2 * (v / 2)) = 2 * ((u % 2) * (v / 2)) := Int.mul_left_comm _ _ _
  have h2 : (2 * (u / 2) + u % 2) * (2 * (v / 2) + v % 2) =
      2 * (2 * ((u / 2) * (v / 2)) + (u / 2) * (v % 2) + (u % 2) * (v / 2)) +
      (u % 2) * (v % 2) := by
    simp only [Int.mul_add, Int.add_mul, hq, hm1, hm2]
    omega
  have h3 : u * v = 2 * (2 * ((u / 2) * (v / 2)) + (u / 2) * (v % 2) + (u % 2) * (v / 2)) +
      (u % 2) * (v % 2) := by
    have := h2
    rwa [← hu, ← hv] at this
  rw [h3]; omega

private theorem odd_add_mul (x y u v : Int) :
    oddBool (x * y + u * v) = xor (oddBool x && oddBool y) (oddBool u && oddBool v) := by
  have hrm : ∀ z : Int, z % 2 = 0 ∨ z % 2 = 1 := fun z => by omega
  have hadd : (x * y + u * v) % 2 = ((x * y) % 2 + (u * v) % 2) % 2 := by omega
  rw [oddBool, oddBool, oddBool, oddBool, oddBool, hadd, int_mul_mod_two x y, int_mul_mod_two u v]
  rcases hrm x with h1 | h1 <;> rcases hrm y with h2 | h2 <;>
  rcases hrm u with h3 | h3 <;> rcases hrm v with h4 | h4 <;>
  simp [h1, h2, h3, h4]

private theorem odd_sub_mul (x y u v : Int) :
    oddBool (x * y - u * v) = xor (oddBool x && oddBool y) (oddBool u && oddBool v) := by
  have hrm : ∀ z : Int, z % 2 = 0 ∨ z % 2 = 1 := fun z => by omega
  have hsub : (x * y - u * v) % 2 = ((x * y) % 2 - (u * v) % 2) % 2 := by omega
  rw [oddBool, oddBool, oddBool, oddBool, oddBool, hsub, int_mul_mod_two x y, int_mul_mod_two u v]
  rcases hrm x with h1 | h1 <;> rcases hrm y with h2 | h2 <;>
  rcases hrm u with h3 | h3 <;> rcases hrm v with h4 | h4 <;>
  simp [h1, h2, h3, h4]

theorem Mat2.mod2_mul (x y : Mat2) : (x * y).mod2 = mulMod2 x.mod2 y.mod2 := by
  cases x with | mk a b c d =>
  cases y with | mk a1 b1 c1 d1 =>
  simp only [Mat2.mod2, Mat2.mul_def, Mat2.mul, mulMod2]
  rw [odd_add_mul a a1 b c1, odd_add_mul a b1 b d1, odd_add_mul c a1 d c1, odd_add_mul c b1 d d1]

theorem Mat2.detMod2_of_det_one {x : Mat2} (hdet : Mat2.det x = 1) :
    detMod2 x.mod2 = true := by
  cases x with | mk a b c d =>
  have h1 : oddBool (a * d - b * c) = true := by
    change oddBool (Mat2.det ⟨a, b, c, d⟩) = true
    rw [hdet]; decide
  simpa [detMod2, Mat2.mod2] using (odd_sub_mul a d b c).symm.trans h1

def s3Sign : Mod2Mat → Bool
  | (true, false, false, true) => false
  | (false, true, true, true) => false
  | (true, true, true, false) => false
  | (true, true, false, true) => true
  | (true, false, true, true) => true
  | (false, true, true, false) => true
  | _ => false

private theorem s3Sign_mulMod2_shears : ∀ (m : Mod2Mat), detMod2 m = true →
    s3Sign (mulMod2 Mat2.U.mod2 m) = !(s3Sign m) ∧
    s3Sign (mulMod2 Mat2.L.mod2 m) = !(s3Sign m) ∧
    s3Sign (mulMod2 Mat2.Uinv.mod2 m) = !(s3Sign m) ∧
    s3Sign (mulMod2 Mat2.Linv.mod2 m) = !(s3Sign m) := by
  rintro ⟨a, b, c, d⟩ h
  cases a <;> cases b <;> cases c <;> cases d <;> revert h <;> decide

private theorem bool_xor_eq_s3Sign_left_step (s : ShearOp) (x : Mat2)
    (hdet : Mat2.det x = 1) :
    s3Sign (s.mat * x).mod2 = !(s3Sign x.mod2) := by
  rw [Mat2.mod2_mul]
  have h := s3Sign_mulMod2_shears x.mod2 (Mat2.detMod2_of_det_one hdet)
  cases s with
  | U => exact h.1
  | L => exact h.2.1
  | Uinv => exact h.2.2.1
  | Linv => exact h.2.2.2

private theorem oddBool_neg (z : Int) : oddBool (-z) = oddBool z := by
  have h0 : z % 2 = 0 ∨ z % 2 = 1 := by omega
  rcases h0 with h | h
  · have hn : (-z) % 2 = 0 := by omega
    simp [oddBool, h, hn]
  · have hn : (-z) % 2 = 1 := by omega
    simp [oddBool, h, hn]

theorem mod2_neg (x : Mat2) : (Mat2.neg x).mod2 = x.mod2 := by
  cases x with | mk a b c d =>
  simp only [Mat2.neg, Mat2.mod2, oddBool_neg]

theorem s3Sign_evalShears (xs : List ShearOp) :
    s3Sign (evalShears xs).mod2 = decide (xs.length % 2 = 1) := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [evalShears, bool_xor_eq_s3Sign_left_step x _ (det_evalShears xs), ih]
    simp only [List.length_cons]
    have hrm : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
    rcases hrm with h | h
    · have h1 : (xs.length + 1) % 2 = 1 := by omega
      simp [h, h1]
    · have h1 : (xs.length + 1) % 2 = 0 := by omega
      simp [h, h1]

theorem shear_length_parity_eq {xs ys : List ShearOp}
    (h : evalShears xs = evalShears ys ∨ evalShears xs = Mat2.neg (evalShears ys)) :
    xs.length % 2 = ys.length % 2 := by
  have hs : s3Sign (evalShears xs).mod2 = s3Sign (evalShears ys).mod2 := by
    rcases h with h | h
    · rw [h]
    · rw [h, mod2_neg]
  rw [s3Sign_evalShears, s3Sign_evalShears] at hs
  have hx : xs.length % 2 = 0 ∨ xs.length % 2 = 1 := by omega
  have hy : ys.length % 2 = 0 ∨ ys.length % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all

/-! ## 3. `PSL_2(Z) ≅ Z_2 * Z_3` Ping-Pong and Unique Minimal Normal Forms -/

inductive Syll where
  | A | B | B2
  deriving DecidableEq, Repr, Inhabited

def Syll.mat : Syll → Mat2
  | .A => Mat2.A
  | .B => Mat2.B
  | .B2 => Mat2.B2

def Syll.isB : Syll → Bool
  | .A => false
  | .B => true
  | .B2 => true

def Syll.inv : Syll → Syll
  | .A => .A
  | .B => .B2
  | .B2 => .B

theorem Syll.inv_isB (s : Syll) : s.inv.isB = s.isB := by
  cases s <;> rfl

theorem Syll.inv_mul_mat (s : Syll) : s.inv.mat * s.mat = Mat2.negId := by
  cases s <;> decide

theorem Syll.mul_inv_mat (s : Syll) : s.mat * s.inv.mat = Mat2.negId := by
  cases s <;> decide

def evalSylls : List Syll → Mat2
  | [] => Mat2.id
  | s :: ss => s.mat * evalSylls ss

theorem evalSylls_append (xs ys : List Syll) :
    evalSylls (xs ++ ys) = evalSylls xs * evalSylls ys := by
  induction xs with
  | nil => simp [evalSylls, Mat2.id_mul]
  | cons x xs ih => simp [List.cons_append, evalSylls, ih, Mat2.mul_assoc]

def invSylls (w : List Syll) : List Syll := (w.map Syll.inv).reverse

theorem evalSylls_invSylls_left (w : List Syll) :
    evalSylls (invSylls w) * evalSylls w = Mat2.id ∨
    evalSylls (invSylls w) * evalSylls w = Mat2.negId := by
  induction w with
  | nil => left; decide
  | cons s ss ih =>
    have hinv : invSylls (s :: ss) = invSylls ss ++ [s.inv] := by
      simp [invSylls, List.map_cons, List.reverse_cons]
    rw [hinv, evalSylls_append, evalSylls, evalSylls, evalSylls, Mat2.mul_id]
    have hassoc : (evalSylls (invSylls ss) * s.inv.mat) * (s.mat * evalSylls ss) =
        evalSylls (invSylls ss) * (s.inv.mat * s.mat) * evalSylls ss := by
      simp [Mat2.mul_assoc]
    rw [hassoc, s.inv_mul_mat, Mat2.mul_negId, Mat2.neg_mul]
    rcases ih with ih | ih
    · right; rw [ih]; decide
    · left; rw [ih]; decide

def Mat2.act (m : Mat2) (v : Int × Int) : Int × Int :=
  (m.a * v.1 + m.b * v.2, m.c * v.1 + m.d * v.2)

theorem Mat2.act_mul (m n : Mat2) (v : Int × Int) :
    (m * n).act v = m.act (n.act v) := by
  cases m; cases n; cases v
  simp only [act, mul_def, mul, Prod.mk.injEq]
  refine ⟨?_, ?_⟩ <;>
  · simp only [Int.mul_add, Int.add_mul, Int.mul_assoc]; omega

theorem Mat2.act_id (v : Int × Int) : Mat2.id.act v = v := by
  cases v; simp [act, id]

theorem Mat2.act_neg (m : Mat2) (v : Int × Int) :
    (Mat2.neg m).act v = (-(m.act v).1, -(m.act v).2) := by
  cases m; cases v; simp only [act, neg, Prod.mk.injEq, Int.neg_mul]; constructor <;> omega

def posCone (v : Int × Int) : Prop :=
  (0 < v.1 ∧ 0 < v.2) ∨ (v.1 < 0 ∧ v.2 < 0)

def negCone (v : Int × Int) : Prop :=
  (v.1 < 0 ∧ 0 < v.2) ∨ (0 < v.1 ∧ v.2 < 0)

theorem posCone_neg {v : Int × Int} (h : posCone v) : posCone (-v.1, -v.2) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; omega
  · left; omega

theorem negCone_neg {v : Int × Int} (h : negCone v) : negCone (-v.1, -v.2) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; omega
  · left; omega

theorem cone_disjoint {v : Int × Int} : posCone v → negCone v → False := by
  intro hp hn
  rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hn with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

theorem A_pos {v : Int × Int} (h : posCone v) : negCone (Mat2.A.act v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Mat2.A, Mat2.act]
  · left; omega
  · right; omega

theorem A_neg {v : Int × Int} (h : negCone v) : posCone (Mat2.A.act v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Mat2.A, Mat2.act]
  · right; omega
  · left; omega

theorem B_neg {v : Int × Int} (h : negCone v) : posCone (Mat2.B.act v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Mat2.B, Mat2.act]
  · left; omega
  · right; omega

theorem B2_neg {v : Int × Int} (h : negCone v) : posCone (Mat2.B2.act v) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [Mat2.B2, Mat2.act]
  · left; omega
  · right; omega

def headSyll : List Syll → Syll
  | [] => .A
  | x :: _ => x

def lastSyll : List Syll → Syll
  | [] => .A
  | [x] => x
  | _ :: y :: ys => lastSyll (y :: ys)

theorem lastSyll_append_singleton (xs : List Syll) (z : Syll) :
    lastSyll (xs ++ [z]) = z := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs => simpa [List.cons_append, lastSyll] using ih

theorem lastSyll_cons_ne {a : Syll} {xs : List Syll} (h : xs ≠ []) :
    lastSyll (a :: xs) = lastSyll xs := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons b bs => rfl

def isAlt : List Syll → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x.isB ≠ y.isB ∧ isAlt (y :: rest)

theorem isAlt_tail {x : Syll} {xs : List Syll} (h : isAlt (x :: xs)) : isAlt xs := by
  cases xs with
  | nil => trivial
  | cons _ _ => exact h.2

theorem isAlt_append_singleton {xs : List Syll} {z : Syll}
    (hne : xs ≠ []) (halt : isAlt xs) (hdiff : (lastSyll xs).isB ≠ z.isB) :
    isAlt (xs ++ [z]) := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => exact ⟨hdiff, trivial⟩
    | cons b bs =>
      have hne' : b :: bs ≠ [] := by simp
      have hlast : (lastSyll (b :: bs)).isB ≠ z.isB := by simpa [lastSyll] using hdiff
      exact ⟨halt.1, ih hne' halt.2 hlast⟩

theorem isAlt_append {xs ys : List Syll} (hx : isAlt xs) (hy : isAlt ys)
    (hneX : xs ≠ []) (hneY : ys ≠ []) (hjoin : (lastSyll xs).isB ≠ (headSyll ys).isB) :
    isAlt (xs ++ ys) := by
  induction xs with
  | nil => exact False.elim (hneX rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      cases ys with
      | nil => exact False.elim (hneY rfl)
      | cons y yrest => exact ⟨hjoin, hy⟩
    | cons b bs =>
      have hne' : b :: bs ≠ [] := by simp
      exact ⟨hx.1, ih hx.2 hne' (by simpa [lastSyll] using hjoin)⟩

theorem invSylls_isAlt {w : List Syll} (h : isAlt w) : isAlt (invSylls w) := by
  induction w with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => simp [invSylls, isAlt]
    | cons b bs =>
      have ih1 := ih h.2
      have hinv : invSylls (a :: b :: bs) = invSylls (b :: bs) ++ [a.inv] := by
        simp [invSylls, List.map_cons, List.reverse_cons]
      rw [hinv]
      have hne : invSylls (b :: bs) ≠ [] := by simp [invSylls]
      have hlast : lastSyll (invSylls (b :: bs)) = b.inv := by
        simp [invSylls, List.map_cons, List.reverse_cons, lastSyll_append_singleton]
      apply isAlt_append_singleton hne ih1
      rw [hlast, Syll.inv_isB, Syll.inv_isB]
      exact h.1.symm

theorem invSylls_head {w : List Syll} (hne : w ≠ []) :
    headSyll (invSylls w) = (lastSyll w).inv := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      have hinv : invSylls (a :: b :: bs) = invSylls (b :: bs) ++ [a.inv] := by
        simp [invSylls, List.map_cons, List.reverse_cons]
      have hne' : b :: bs ≠ [] := by simp
      have hne_inv : invSylls (b :: bs) ≠ [] := by simp [invSylls]
      rw [hinv]
      cases hcases : invSylls (b :: bs) with
      | nil => exact False.elim (hne_inv hcases)
      | cons hd tl =>
        have ih1 := ih hne'
        rw [hcases] at ih1
        exact ih1

theorem invSylls_last (a : Syll) (rest : List Syll) :
    lastSyll (invSylls (a :: rest)) = a.inv := by
  simp [invSylls, List.map_cons, List.reverse_cons, lastSyll_append_singleton]

theorem ping_pong_B_ends : ∀ (w : List Syll),
    w ≠ [] → isAlt w → (headSyll w).isB = true → (lastSyll w).isB = true →
    ∀ v, negCone v → posCone ((evalSylls w).act v)
  | [], hne, _, _, _, _, _ => False.elim (hne rfl)
  | [x], _, _, hb, _, v, hv => by
    cases x with
    | A => simp [headSyll, Syll.isB] at hb
    | B => simpa [evalSylls, Syll.mat] using B_neg hv
    | B2 => simpa [evalSylls, Syll.mat] using B2_neg hv
  | [x, y], _, halt, hb, hl, _, _ => by
    have hxB : x.isB = true := hb
    have hyB : y.isB = true := hl
    have hxy : x.isB ≠ y.isB := halt.1
    rw [hxB, hyB] at hxy; exact False.elim (hxy rfl)
  | x :: y :: z :: rest, _, halt, hb, hl, v, hv => by
    have hxy : x.isB ≠ y.isB := halt.1
    have hyz : y.isB ≠ z.isB := halt.2.1
    have hrest : isAlt (z :: rest) := halt.2.2
    have hxB : x.isB = true := hb
    have hyA : y = .A := by cases y <;> cases x <;> simp [Syll.isB] at hxB hxy ⊢
    have hzB : z.isB = true := by subst hyA; cases z <;> simp [Syll.isB] at hyz ⊢
    have hl2 : (lastSyll (z :: rest)).isB = true := hl
    have hz_pos : posCone ((evalSylls (z :: rest)).act v) :=
      ping_pong_B_ends (z :: rest) (by simp) hrest hzB hl2 v hv
    have hy_neg : negCone ((evalSylls (y :: z :: rest)).act v) := by
      rw [evalSylls, Mat2.act_mul, hyA]
      exact A_pos hz_pos
    rw [evalSylls, Mat2.act_mul]
    cases x with
    | A => simp [Syll.isB] at hxB
    | B => exact B_neg hy_neg
    | B2 => exact B2_neg hy_neg

private theorem split_last_A : ∀ (xs : List Syll),
    xs ≠ [] → lastSyll xs = Syll.A → ∃ init, xs = init ++ [Syll.A]
  | [], hne, _ => False.elim (hne rfl)
  | [x], _, hl => ⟨[], by have : x = .A := hl; subst this; rfl⟩
  | x :: y :: ys, _, hl => by
    have hsub := split_last_A (y :: ys) (by simp) hl
    rcases hsub with ⟨init, hinit⟩
    exact ⟨x :: init, by rw [hinit]; rfl⟩

private theorem isAlt_dropLast {xs : List Syll} {z : Syll} (h : isAlt (xs ++ [z])) : isAlt xs := by
  induction xs with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil => trivial
    | cons b bs => exact ⟨h.1, ih h.2⟩

private theorem last_of_isAlt_append_A {xs : List Syll} (hne : xs ≠ [])
    (h : isAlt (xs ++ [Syll.A])) : (lastSyll xs).isB = true := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons a rest ih =>
    cases rest with
    | nil =>
      have h1 : a.isB ≠ (Syll.A).isB := h.1
      cases a <;> simp [Syll.isB, lastSyll] at h1 ⊢
    | cons b bs =>
      have h1 := ih (by simp) h.2
      simpa [lastSyll] using h1

theorem ping_pong_A_ends {w : List Syll}
    (hne : w ≠ []) (halt : isAlt w) (ha1 : headSyll w = .A) (ha2 : lastSyll w = .A)
    {v : Int × Int} (hv : posCone v) : negCone ((evalSylls w).act v) := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons x xs =>
    have hxA : x = .A := ha1
    subst hxA
    cases xs with
    | nil => simpa [evalSylls, Syll.mat] using A_pos hv
    | cons y ys =>
      have hmid : lastSyll (y :: ys) = .A := ha2
      cases ys with
      | nil =>
        have hyA : y = .A := hmid
        subst hyA
        exact False.elim (halt.1 rfl)
      | cons z zs =>
        rcases split_last_A (y :: z :: zs) (by simp) hmid with ⟨init, hinit⟩
        have hinit_ne : init ≠ [] := by intro h0; rw [h0] at hinit; simp at hinit
        have halt_all : isAlt (.A :: init ++ [.A]) := by
          have := halt; rw [hinit] at this; simpa using this
        have hinit_head : (headSyll init).isB = true := by
          cases hi : init with
          | nil => exact False.elim (hinit_ne hi)
          | cons i0 ir =>
            rw [hi] at halt_all
            have h1 : (Syll.A).isB ≠ i0.isB := halt_all.1
            cases i0 <;> simp [headSyll, Syll.isB] at h1 ⊢
        have hinit_alt : isAlt init := isAlt_dropLast (isAlt_tail halt_all)
        have hinit_last : (lastSyll init).isB = true :=
          last_of_isAlt_append_A hinit_ne (isAlt_tail halt_all)
        have hA_neg : negCone (Mat2.A.act v) := A_pos hv
        have hmid_pos : posCone ((evalSylls init).act (Mat2.A.act v)) :=
          ping_pong_B_ends init hinit_ne hinit_alt hinit_head hinit_last _ hA_neg
        have hfull : evalSylls (.A :: y :: z :: zs) = Mat2.A * evalSylls init * Mat2.A := by
          rw [evalSylls, hinit, evalSylls_append, evalSylls, evalSylls, Mat2.mul_id, Mat2.mul_assoc]
          rfl
        rw [hfull, Mat2.act_mul, Mat2.act_mul]
        exact A_pos hmid_pos

private theorem B_head_A_last_ne_pm_id : ∀ (w : List Syll),
    w ≠ [] → isAlt w → (headSyll w).isB = true → lastSyll w = Syll.A →
    evalSylls w ≠ Mat2.id ∧ evalSylls w ≠ Mat2.negId
  | [], hne, _, _, _ => False.elim (hne rfl)
  | x :: xs, _, halt, hb, hl => by
    have hxB : x.isB = true := hb
    have hx : x = .B ∨ x = .B2 := by cases x <;> simp [Syll.isB] at hxB ⊢
    cases xs with
    | nil =>
      have hlA : x = .A := hl
      subst hlA; simp [Syll.isB] at hxB
    | cons y ys =>
      have hxy : x.isB ≠ y.isB := halt.1
      have hyA : y = .A := by cases y <;> cases x <;> simp [Syll.isB] at hxB hxy ⊢
      have hxs_alt : isAlt (y :: ys) := halt.2
      have hxs_last : lastSyll (y :: ys) = .A := hl
      rcases hx with rfl | rfl
      · let other : Syll := .B2
        have hother_B : other.isB = true := rfl
        have hinv_B : (Syll.B).inv.isB = true := rfl
        have hxx : (Syll.B).mat * (Syll.B).mat = other.mat := by decide
        let w' : List Syll := [other] ++ ((y :: ys) ++ [(Syll.B).inv])
        have hw'_alt : isAlt w' := by
          have htail : isAlt ((y :: ys) ++ [(Syll.B).inv]) :=
            isAlt_append_singleton (by simp) hxs_alt (by rw [hxs_last, hinv_B]; decide)
          exact isAlt_append (by trivial) htail (by simp) (by simp)
            (by simp [lastSyll, headSyll, hyA, hother_B]; decide)
        have hw'_ne : w' ≠ [] := by simp [w']
        have hw'_hb : (headSyll w').isB = true := hother_B
        have hw'_hl : (lastSyll w').isB = true := by
          have h1 : lastSyll w' = (Syll.B).inv := by
            simp only [w', List.singleton_append]
            rw [lastSyll_cons_ne (by simp), lastSyll_append_singleton]
          rw [h1]; exact hinv_B
        have hconj : ∀ s, evalSylls (.B :: y :: ys) = s →
            (s = Mat2.id ∨ s = Mat2.negId) → False := by
          intro s hs hpm
          have hbase : evalSylls w' = other.mat * evalSylls (y :: ys) * (Syll.B).inv.mat := by
            simp [w', evalSylls_append, evalSylls, Mat2.mul_id, Mat2.mul_assoc]
          have h1 : evalSylls w' = (Syll.B).mat * evalSylls (.B :: y :: ys) * (Syll.B).inv.mat := by
            rw [hbase, ← hxx]; simp [evalSylls, Mat2.mul_assoc]
          have hpm_w' : evalSylls w' = Mat2.id ∨ evalSylls w' = Mat2.negId := by
            rw [h1, hs]
            rcases hpm with rfl | rfl
            · right; rw [Mat2.mul_id, (Syll.B).mul_inv_mat]
            · left; rw [Mat2.mul_negId, Mat2.neg_mul, (Syll.B).mul_inv_mat]; decide
          have hneg : negCone ((1 : Int), (-1 : Int)) := Or.inr ⟨by decide, by decide⟩
          have hpp := ping_pong_B_ends w' hw'_ne hw'_alt hw'_hb hw'_hl (1, -1) hneg
          rcases hpm_w' with h2 | h2
          · rw [h2, Mat2.act_id] at hpp; exact cone_disjoint hpp hneg
          · have : Mat2.negId.act (1, -1) = (-1, 1) := by decide
            rw [h2, this] at hpp; exact cone_disjoint hpp (Or.inl ⟨by decide, by decide⟩)
        exact ⟨fun h => hconj Mat2.id h (Or.inl rfl), fun h => hconj Mat2.negId h (Or.inr rfl)⟩
      · let other : Syll := .B
        have hother_B : other.isB = true := rfl
        have hinv_B : (Syll.B2).inv.isB = true := rfl
        have hxx : (Syll.B2).mat * (Syll.B2).mat = Mat2.neg other.mat := by decide
        let w' : List Syll := [other] ++ ((y :: ys) ++ [(Syll.B2).inv])
        have hw'_alt : isAlt w' := by
          have htail : isAlt ((y :: ys) ++ [(Syll.B2).inv]) :=
            isAlt_append_singleton (by simp) hxs_alt (by rw [hxs_last, hinv_B]; decide)
          exact isAlt_append (by trivial) htail (by simp) (by simp)
            (by simp [lastSyll, headSyll, hyA, hother_B]; decide)
        have hw'_ne : w' ≠ [] := by simp [w']
        have hw'_hb : (headSyll w').isB = true := hother_B
        have hw'_hl : (lastSyll w').isB = true := by
          have h1 : lastSyll w' = (Syll.B2).inv := by
            simp only [w', List.singleton_append]
            rw [lastSyll_cons_ne (by simp), lastSyll_append_singleton]
          rw [h1]; exact hinv_B
        have hconj : ∀ s, evalSylls (.B2 :: y :: ys) = s →
            (s = Mat2.id ∨ s = Mat2.negId) → False := by
          intro s hs hpm
          have hbase : evalSylls w' = other.mat * evalSylls (y :: ys) * (Syll.B2).inv.mat := by
            simp [w', evalSylls_append, evalSylls, Mat2.mul_id, Mat2.mul_assoc]
          have h3 : other.mat = Mat2.neg ((Syll.B2).mat * (Syll.B2).mat) := by
            have := congrArg Mat2.neg hxx; rw [Mat2.neg_neg] at this; exact this.symm
          have h1 : evalSylls w' = Mat2.neg ((Syll.B2).mat * evalSylls (.B2 :: y :: ys) * (Syll.B2).inv.mat) := by
            rw [hbase, h3, Mat2.neg_mul, Mat2.neg_mul]; simp [evalSylls, Mat2.mul_assoc]
          have hpm_w' : evalSylls w' = Mat2.id ∨ evalSylls w' = Mat2.negId := by
            rw [h1, hs]
            rcases hpm with rfl | rfl
            · left; rw [Mat2.mul_id, (Syll.B2).mul_inv_mat]; decide
            · right; rw [Mat2.mul_negId, Mat2.neg_mul, (Syll.B2).mul_inv_mat, Mat2.neg_neg]
          have hneg : negCone ((1 : Int), (-1 : Int)) := Or.inr ⟨by decide, by decide⟩
          have hpp := ping_pong_B_ends w' hw'_ne hw'_alt hw'_hb hw'_hl (1, -1) hneg
          rcases hpm_w' with h2 | h2
          · rw [h2, Mat2.act_id] at hpp; exact cone_disjoint hpp hneg
          · have : Mat2.negId.act (1, -1) = (-1, 1) := by decide
            rw [h2, this] at hpp; exact cone_disjoint hpp (Or.inl ⟨by decide, by decide⟩)
        exact ⟨fun h => hconj Mat2.id h (Or.inl rfl), fun h => hconj Mat2.negId h (Or.inr rfl)⟩

theorem evalSylls_ne_pm_id {w : List Syll} (hne : w ≠ []) (halt : isAlt w) :
    evalSylls w ≠ Mat2.id ∧ evalSylls w ≠ Mat2.negId := by
  have hneg_pt : negCone ((1 : Int), (-1 : Int)) := Or.inr ⟨by decide, by decide⟩
  have hpos_pt : posCone ((1 : Int), (1 : Int)) := Or.inl ⟨by decide, by decide⟩
  by_cases h1 : (headSyll w).isB = true <;> by_cases h2 : (lastSyll w).isB = true
  · constructor <;> intro h
    · have hpp := ping_pong_B_ends w hne halt h1 h2 (1, -1) hneg_pt
      rw [h, Mat2.act_id] at hpp; exact cone_disjoint hpp hneg_pt
    · have hpp := ping_pong_B_ends w hne halt h1 h2 (1, -1) hneg_pt
      have hact : Mat2.negId.act (1, -1) = (-1, 1) := by decide
      rw [h, hact] at hpp; exact cone_disjoint hpp (Or.inl ⟨by decide, by decide⟩)
  · have hlA : lastSyll w = Syll.A := by cases hl : lastSyll w <;> simp_all [Syll.isB]
    exact B_head_A_last_ne_pm_id w hne halt h1 hlA
  · have hinv_ne : invSylls w ≠ [] := by simp [invSylls, hne]
    have hinv_alt : isAlt (invSylls w) := invSylls_isAlt halt
    have hinv_hb : (headSyll (invSylls w)).isB = true := by
      rw [invSylls_head hne, Syll.inv_isB]; exact h2
    have hinv_hl : lastSyll (invSylls w) = Syll.A := by
      cases w with
      | nil => exact False.elim (hne rfl)
      | cons a rest =>
        rw [invSylls_last]
        have ha : a = .A := by cases a <;> simp [headSyll, Syll.isB] at h1 ⊢
        subst ha; rfl
    have hinv_ne_pm := B_head_A_last_ne_pm_id (invSylls w) hinv_ne hinv_alt hinv_hb hinv_hl
    have hm := evalSylls_invSylls_left w
    constructor <;> intro h
    · rw [h, Mat2.mul_id] at hm
      rcases hm with hm | hm
      · exact hinv_ne_pm.1 hm
      · exact hinv_ne_pm.2 hm
    · rw [h, Mat2.mul_negId] at hm
      rcases hm with hm | hm
      · have h3 := congrArg Mat2.neg hm; rw [Mat2.neg_neg] at h3
        exact hinv_ne_pm.2 (h3.trans (by decide))
      · have h3 := congrArg Mat2.neg hm; rw [Mat2.neg_neg] at h3
        exact hinv_ne_pm.1 (h3.trans (by decide))
  · have ha1 : headSyll w = Syll.A := by cases hh : headSyll w <;> simp_all [Syll.isB]
    have ha2 : lastSyll w = Syll.A := by cases hl : lastSyll w <;> simp_all [Syll.isB]
    constructor <;> intro h
    · have hpp := ping_pong_A_ends hne halt ha1 ha2 hpos_pt
      rw [h, Mat2.act_id] at hpp; exact cone_disjoint hpos_pt hpp
    · have hpp := ping_pong_A_ends hne halt ha1 ha2 hpos_pt
      have hact : Mat2.negId.act (1, 1) = (-1, -1) := by decide
      rw [h, hact] at hpp; exact cone_disjoint (Or.inr ⟨by decide, by decide⟩) hpp

theorem evalSylls_unique : ∀ (w₁ w₂ : List Syll),
    isAlt w₁ → isAlt w₂ →
    (evalSylls w₁ = evalSylls w₂ ∨ evalSylls w₁ = Mat2.neg (evalSylls w₂)) →
    w₁ = w₂
  | [], [], _, _, _ => rfl
  | [], y :: ys, _, hy, h => by
    exfalso
    have hne : y :: ys ≠ [] := by simp
    rcases h with h | h
    · exact (evalSylls_ne_pm_id hne hy).1 (by simpa [evalSylls] using h.symm)
    · have h3 := congrArg Mat2.neg h
      rw [Mat2.neg_neg] at h3
      exact (evalSylls_ne_pm_id hne hy).2 (h3.symm.trans (by decide))
  | x :: xs, [], hx, _, h => by
    exfalso
    have hne : x :: xs ≠ [] := by simp
    rcases h with h | h
    · exact (evalSylls_ne_pm_id hne hx).1 (by simpa [evalSylls] using h)
    · exact (evalSylls_ne_pm_id hne hx).2 (h.trans (by decide))
  | x :: xs, y :: ys, hx, hy, h => by
    by_cases hxy : x = y
    · subst hxy
      congr 1
      apply evalSylls_unique xs ys (isAlt_tail hx) (isAlt_tail hy)
      have hl : x.inv.mat * evalSylls (x :: xs) = x.inv.mat * evalSylls (x :: ys) ∨
          x.inv.mat * evalSylls (x :: xs) = x.inv.mat * Mat2.neg (evalSylls (x :: ys)) := by
        rcases h with h | h
        · left; rw [h]
        · right; rw [h]
      simp only [evalSylls, ← Mat2.mul_assoc, x.inv_mul_mat, Mat2.mul_neg, Mat2.negId_mul] at hl
      rcases hl with hl | hl
      · left; exact (Mat2.neg_eq_neg_iff _ _).mp hl
      · right
        rw [Mat2.neg_neg] at hl
        have hneg := congrArg Mat2.neg hl
        rw [Mat2.neg_neg] at hneg
        exact hneg
    · by_cases hsame : x.isB = y.isB
      · have hBB2 : (x = .B ∧ y = .B2) ∨ (x = .B2 ∧ y = .B) := by
          cases x <;> cases y <;> simp [Syll.isB] at hxy hsame ⊢
        exfalso
        rcases hBB2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hl : Mat2.B2 * evalSylls (.B :: xs) = Mat2.B2 * evalSylls (.B2 :: ys) ∨
              Mat2.B2 * evalSylls (.B :: xs) = Mat2.B2 * Mat2.neg (evalSylls (.B2 :: ys)) := by
            rcases h with h | h
            · left; rw [h]
            · right; rw [h]
          simp only [evalSylls, Syll.mat, ← Mat2.mul_assoc, Mat2.B2_B, Mat2.B2_B2, Mat2.negId_mul,
            Mat2.mul_neg, Mat2.neg_mul, Mat2.neg_neg] at hl
          have hyB : isAlt (.B :: ys) := by
            cases ys with
            | nil => trivial
            | cons z zs => exact ⟨by simpa [Syll.isB] using hy.1, hy.2⟩
          have hxs_match : xs = .B :: ys := by
            apply evalSylls_unique xs (.B :: ys) (isAlt_tail hx) hyB
            rcases hl with hl | hl
            · left; exact (Mat2.neg_eq_neg_iff _ _).mp hl
            · right
              have hneg := congrArg Mat2.neg hl
              rw [Mat2.neg_neg] at hneg
              exact hneg
          cases xs with
          | nil => contradiction
          | cons a rest =>
            simp only [List.cons.injEq] at hxs_match
            have ha := hxs_match.1
            have hxa : (Syll.B).isB ≠ a.isB := hx.1
            subst ha; contradiction
        · have hl : Mat2.B * evalSylls (.B2 :: xs) = Mat2.B * evalSylls (.B :: ys) ∨
              Mat2.B * evalSylls (.B2 :: xs) = Mat2.B * Mat2.neg (evalSylls (.B :: ys)) := by
            rcases h with h | h
            · left; rw [h]
            · right; rw [h]
          simp only [evalSylls, Syll.mat, ← Mat2.mul_assoc, Mat2.B_B2, Mat2.BB, Mat2.negId_mul,
            Mat2.mul_neg] at hl
          have hyB2 : isAlt (.B2 :: ys) := by
            cases ys with
            | nil => trivial
            | cons z zs => exact ⟨by simpa [Syll.isB] using hy.1, hy.2⟩
          have hxs_match : xs = .B2 :: ys := by
            apply evalSylls_unique xs (.B2 :: ys) (isAlt_tail hx) hyB2
            rcases hl with hl | hl
            · right
              have hneg := congrArg Mat2.neg hl
              rw [Mat2.neg_neg] at hneg
              exact hneg
            · left; exact (Mat2.neg_eq_neg_iff _ _).mp hl
          cases xs with
          | nil => contradiction
          | cons a rest =>
            simp only [List.cons.injEq] at hxs_match
            have ha := hxs_match.1
            have hxa : (Syll.B2).isB ≠ a.isB := hx.1
            subst ha; contradiction
      · exfalso
        let comb := invSylls (y :: ys) ++ (x :: xs)
        have hcomb_ne : comb ≠ [] := by simp [comb]
        have hcomb_alt : isAlt comb :=
          isAlt_append (invSylls_isAlt hy) hx (by simp [invSylls]) (by simp)
            (by rw [invSylls_last, Syll.inv_isB]; exact fun eq => hsame eq.symm)
        have hm := evalSylls_invSylls_left (y :: ys)
        have hev : evalSylls comb = Mat2.id ∨ evalSylls comb = Mat2.negId := by
          rw [evalSylls_append]
          rcases h with h | h
          · rw [h]; exact hm
          · rw [h, Mat2.mul_neg]
            rcases hm with hm | hm
            · right; rw [hm]; decide
            · left; rw [hm]; decide
        rcases hev with hev | hev
        · exact (evalSylls_ne_pm_id hcomb_ne hcomb_alt).1 hev
        · exact (evalSylls_ne_pm_id hcomb_ne hcomb_alt).2 hev

/-! ## 4. Reducing Shear Lists to `Z_2 * Z_3` Normal Form (`nf.length ≤ 2 * ops.length`) -/

def consSyll (s : Syll) : List Syll → Bool × List Syll
  | [] => (false, [s])
  | t :: rest =>
    match s, t with
    | .A, .A => (true, rest)
    | .B, .B2 => (true, rest)
    | .B2, .B => (true, rest)
    | .B, .B => (false, .B2 :: rest)
    | .B2, .B2 => (true, .B :: rest)
    | _, _ => (false, s :: t :: rest)

theorem consSyll_isAlt {s : Syll} {w : List Syll} (h : isAlt w) :
    isAlt (consSyll s w).2 := by
  cases w with
  | nil => simp [consSyll, isAlt]
  | cons t rest =>
    cases s <;> cases t <;> simp [consSyll]
    all_goals first
      | exact isAlt_tail h
      | exact ⟨by decide, h⟩
      | (cases rest with | nil => trivial | cons u us => exact ⟨h.1, h.2⟩)

theorem consSyll_length {s : Syll} {w : List Syll} :
    (consSyll s w).2.length ≤ w.length + 1 := by
  cases w with
  | nil => simp [consSyll]
  | cons t rest => cases s <;> cases t <;> simp [consSyll] <;> omega

theorem consSyll_eval (s : Syll) (w : List Syll) :
    evalSylls (consSyll s w).2 =
      if (consSyll s w).1 then Mat2.neg (s.mat * evalSylls w) else s.mat * evalSylls w := by
  cases w with
  | nil => simp [consSyll, evalSylls]
  | cons t rest =>
    cases s <;> cases t <;> simp [consSyll, evalSylls, Syll.mat, ← Mat2.mul_assoc]
    · rw [Mat2.AA, Mat2.negId_mul, Mat2.neg_neg]
    · rw [Mat2.BB]
    · rw [Mat2.B_B2, Mat2.negId_mul, Mat2.neg_neg]
    · rw [Mat2.B2_B, Mat2.negId_mul, Mat2.neg_neg]
    · rw [Mat2.B2_B2, Mat2.neg_mul, Mat2.neg_neg]

def ShearOp.sylls : ShearOp → Syll × Syll
  | .U => (.B2, .A)
  | .L => (.B, .A)
  | .Uinv => (.A, .B)
  | .Linv => (.A, .B2)

theorem ShearOp.sylls_eval (s : ShearOp) :
    s.mat = s.sylls.1.mat * s.sylls.2.mat := by
  cases s <;> decide

def normalizeShears : List ShearOp → Bool × List Syll
  | [] => (false, [])
  | s :: ss =>
    let res := normalizeShears ss
    let c2 := consSyll s.sylls.2 res.2
    let c1 := consSyll s.sylls.1 c2.2
    (xor res.1 (xor c1.1 c2.1), c1.2)

theorem normalizeShears_isAlt (ops : List ShearOp) : isAlt (normalizeShears ops).2 := by
  induction ops with
  | nil => trivial
  | cons s ss ih => exact consSyll_isAlt (consSyll_isAlt ih)

theorem normalizeShears_length (ops : List ShearOp) :
    (normalizeShears ops).2.length ≤ 2 * ops.length := by
  induction ops with
  | nil => simp [normalizeShears]
  | cons s ss ih =>
    simp only [normalizeShears, List.length_cons]
    have h1 := consSyll_length (s := s.sylls.2) (w := (normalizeShears ss).2)
    have h2 := consSyll_length (s := s.sylls.1) (w := (consSyll s.sylls.2 (normalizeShears ss).2).2)
    omega

theorem normalizeShears_eval (ops : List ShearOp) :
    evalSylls (normalizeShears ops).2 =
      if (normalizeShears ops).1 then Mat2.neg (evalShears ops) else evalShears ops := by
  induction ops with
  | nil => simp [normalizeShears, evalSylls, evalShears]
  | cons s ss ih =>
    simp only [normalizeShears, evalShears]
    have hc2 := consSyll_eval s.sylls.2 (normalizeShears ss).2
    have hc1 := consSyll_eval s.sylls.1 (consSyll s.sylls.2 (normalizeShears ss).2).2
    have hs : s.mat = s.sylls.1.mat * s.sylls.2.mat := s.sylls_eval
    rw [hc1, hc2, ih, hs, Mat2.mul_assoc]
    cases h0 : (normalizeShears ss).1 <;>
    cases h2 : (consSyll s.sylls.2 (normalizeShears ss).2).1 <;>
    cases h1 : (consSyll s.sylls.1 (consSyll s.sylls.2 (normalizeShears ss).2).2).1 <;>
      simp [Mat2.mul_neg, Mat2.neg_neg]

/-! ## 5. Positive Shear Length Lower Bound and Uniqueness -/

def isPositive : List ShearOp → Prop
  | [] => True
  | .U :: ss => isPositive ss
  | .L :: ss => isPositive ss
  | _ => False

def posToSylls : List ShearOp → List Syll
  | [] => []
  | .U :: ss => .B2 :: .A :: posToSylls ss
  | .L :: ss => .B :: .A :: posToSylls ss
  | .Uinv :: ss => .A :: .B :: posToSylls ss
  | .Linv :: ss => .A :: .B2 :: posToSylls ss

theorem posToSylls_length (ps : List ShearOp) : (posToSylls ps).length = 2 * ps.length := by
  induction ps with
  | nil => simp [posToSylls]
  | cons p ps ih => cases p <;> simp [posToSylls, ih] <;> omega

theorem posToSylls_inj : ∀ {xs ys : List ShearOp}, posToSylls xs = posToSylls ys → xs = ys
  | [], [], _ => rfl
  | [], y :: _, h => by cases y <;> simp [posToSylls] at h
  | x :: _, [], h => by cases x <;> simp [posToSylls] at h
  | x :: xs, y :: ys, h => by
    cases x <;> cases y <;> simp [posToSylls] at h
    all_goals exact congrArg (_ :: ·) (posToSylls_inj h)

private theorem isAlt_cons2 {a b : Syll} {rest : List Syll}
    (h1 : a.isB ≠ b.isB) (h2 : isAlt (b :: rest)) : isAlt (a :: b :: rest) :=
  ⟨h1, h2⟩

theorem posToSylls_isAlt_and_head {ps : List ShearOp} (hp : isPositive ps) :
    isAlt (posToSylls ps) ∧ (ps ≠ [] → (headSyll (posToSylls ps)).isB = true) := by
  induction ps with
  | nil => exact ⟨trivial, fun h => False.elim (h rfl)⟩
  | cons p ps ih =>
    cases p with
    | Uinv => exact False.elim hp
    | Linv => exact False.elim hp
    | U =>
      have ih1 := ih hp
      constructor
      · cases hps : ps with
        | nil => simp [posToSylls]; exact isAlt_cons2 (by decide) trivial
        | cons q qs =>
          have hq : (headSyll (posToSylls (q :: qs))).isB = true := by
            rw [← hps]; exact ih1.2 (by rw [hps]; simp)
          have halt_tail := ih1.1
          rw [hps] at halt_tail
          cases hps_s : posToSylls (q :: qs) with
          | nil =>
            have hlen := posToSylls_length (q :: qs)
            rw [hps_s] at hlen; simp at hlen
          | cons t ts =>
            rw [hps_s] at hq halt_tail
            have ht : (Syll.A).isB ≠ t.isB := by
              change t.isB = true at hq; rw [hq]; decide
            simp only [posToSylls]; rw [hps_s]
            exact isAlt_cons2 (a := .B2) (b := .A) (by decide) (isAlt_cons2 ht halt_tail)
      · intro _; rfl
    | L =>
      have ih1 := ih hp
      constructor
      · cases hps : ps with
        | nil => simp [posToSylls]; exact isAlt_cons2 (by decide) trivial
        | cons q qs =>
          have hq : (headSyll (posToSylls (q :: qs))).isB = true := by
            rw [← hps]; exact ih1.2 (by rw [hps]; simp)
          have halt_tail := ih1.1
          rw [hps] at halt_tail
          cases hps_s : posToSylls (q :: qs) with
          | nil =>
            have hlen := posToSylls_length (q :: qs)
            rw [hps_s] at hlen; simp at hlen
          | cons t ts =>
            rw [hps_s] at hq halt_tail
            have ht : (Syll.A).isB ≠ t.isB := by
              change t.isB = true at hq; rw [hq]; decide
            simp only [posToSylls]; rw [hps_s]
            exact isAlt_cons2 (a := .B) (b := .A) (by decide) (isAlt_cons2 ht halt_tail)
      · intro _; rfl

theorem posToSylls_eval {ps : List ShearOp} (hp : isPositive ps) :
    evalSylls (posToSylls ps) = evalShears ps := by
  induction ps with
  | nil => simp [posToSylls, evalSylls, evalShears]
  | cons p ps ih =>
    cases p with
    | Uinv => exact False.elim hp
    | Linv => exact False.elim hp
    | U =>
      simp only [posToSylls, evalSylls, evalShears, ← Mat2.mul_assoc]
      rw [ih hp]; simp [ShearOp.mat, Syll.mat, ← Mat2.U_eq]
    | L =>
      simp only [posToSylls, evalSylls, evalShears, ← Mat2.mul_assoc]
      rw [ih hp]; simp [ShearOp.mat, Syll.mat, ← Mat2.L_eq]

private theorem consSyll_max_len {s : Syll} {w : List Syll}
    (hlen : (consSyll s w).2.length = w.length + 1) :
    (consSyll s w).1 = false ∧ (consSyll s w).2 = s :: w := by
  cases w with
  | nil => simp [consSyll]
  | cons t rest =>
    cases s <;> cases t <;> simp [consSyll] at hlen ⊢ <;> omega

private theorem normalizeShears_max_len (ops : List ShearOp)
    (hlen : (normalizeShears ops).2.length = 2 * ops.length) :
    (normalizeShears ops).1 = false ∧ (normalizeShears ops).2 = posToSylls ops := by
  induction ops with
  | nil => simp [normalizeShears, posToSylls]
  | cons s ss ih =>
    simp only [normalizeShears, List.length_cons] at hlen ⊢
    have h0 := normalizeShears_length ss
    have h2 := consSyll_length (s := s.sylls.2) (w := (normalizeShears ss).2)
    have h1 := consSyll_length (s := s.sylls.1) (w := (consSyll s.sylls.2 (normalizeShears ss).2).2)
    have hss : (normalizeShears ss).2.length = 2 * ss.length := by omega
    have hc2_len : (consSyll s.sylls.2 (normalizeShears ss).2).2.length =
        (normalizeShears ss).2.length + 1 := by omega
    have hc1_len : (consSyll s.sylls.1 (consSyll s.sylls.2 (normalizeShears ss).2).2).2.length =
        (consSyll s.sylls.2 (normalizeShears ss).2).2.length + 1 := by omega
    rcases ih hss with ⟨hflg0, hw0⟩
    rcases consSyll_max_len hc2_len with ⟨hflg2, hw2⟩
    rcases consSyll_max_len hc1_len with ⟨hflg1, hw1⟩
    constructor
    · simp [hflg0, hflg1, hflg2]
    · rw [hw1, hw2, hw0]
      cases s <;> simp [ShearOp.sylls, posToSylls]

theorem pos_shear_lower_bound {ops ps : List ShearOp} (hp : isPositive ps)
    (heq : evalShears ops = evalShears ps ∨ evalShears ops = Mat2.neg (evalShears ps)) :
    ps.length ≤ ops.length := by
  have hnf_alt := normalizeShears_isAlt ops
  have hps_alt := (posToSylls_isAlt_and_head hp).1
  have hnf_ev := normalizeShears_eval ops
  have hps_ev := posToSylls_eval hp
  have hmatch : evalSylls (normalizeShears ops).2 = evalSylls (posToSylls ps) ∨
      evalSylls (normalizeShears ops).2 = Mat2.neg (evalSylls (posToSylls ps)) := by
    rw [hnf_ev, hps_ev]
    cases hflg : (normalizeShears ops).1 <;> simp
    · exact heq
    · rcases heq with h | h
      · right; rw [h]
      · left; rw [h, Mat2.neg_neg]
  have hword : (normalizeShears ops).2 = posToSylls ps :=
    evalSylls_unique _ _ hnf_alt hps_alt hmatch
  have hlen1 := normalizeShears_length ops
  rw [hword, posToSylls_length] at hlen1
  omega

theorem pos_shear_unique_at_min {ops ps : List ShearOp} (hp : isPositive ps)
    (heq : evalShears ops = evalShears ps ∨ evalShears ops = Mat2.neg (evalShears ps))
    (hlen : ops.length = ps.length) :
    ops = ps ∧ evalShears ops = evalShears ps := by
  have hnf_alt := normalizeShears_isAlt ops
  have hps_alt := (posToSylls_isAlt_and_head hp).1
  have hnf_ev := normalizeShears_eval ops
  have hps_ev := posToSylls_eval hp
  have hmatch : evalSylls (normalizeShears ops).2 = evalSylls (posToSylls ps) ∨
      evalSylls (normalizeShears ops).2 = Mat2.neg (evalSylls (posToSylls ps)) := by
    rw [hnf_ev, hps_ev]
    cases hflg : (normalizeShears ops).1 <;> simp
    · exact heq
    · rcases heq with h | h
      · right; rw [h]
      · left; rw [h, Mat2.neg_neg]
  have hword : (normalizeShears ops).2 = posToSylls ps :=
    evalSylls_unique _ _ hnf_alt hps_alt hmatch
  have hmax : (normalizeShears ops).2.length = 2 * ops.length := by
    rw [hword, posToSylls_length, hlen]
  rcases normalizeShears_max_len ops hmax with ⟨_, hraw⟩
  have hops_eq : ops = ps := posToSylls_inj (hraw.symm.trans hword)
  exact ⟨hops_eq, congrArg evalShears hops_eq⟩

/-! ## 6. MS-45 Theorem 1: Literal 101 Checkpoint (`3N + 1`) -/

def M101 (N : Nat) : Mat2 := ⟨-1, 1, (N : Int) - 1, -(N : Int)⟩

theorem det_M101 (N : Nat) : Mat2.det (M101 N) = 1 := by
  simp [M101, Mat2.det]; omega

def pos101 (N : Nat) : List ShearOp :=
  ShearOp.U :: List.replicate (N - 1) ShearOp.L

theorem pos101_isPositive (N : Nat) : isPositive (pos101 N) := by
  simp [pos101, isPositive]
  induction (N - 1) with
  | zero => trivial
  | succ k ih => simpa [List.replicate_succ, isPositive] using ih

theorem pos101_length {N : Nat} (hN : 1 ≤ N) : (pos101 N).length = N := by
  simp [pos101]; omega

private theorem evalShears_replicate_L (k : Nat) :
    evalShears (List.replicate k ShearOp.L) = ⟨1, 0, k, 1⟩ := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ, evalShears, ih]
    simp only [ShearOp.mat, Mat2.L, Mat2.mul_def, Mat2.mul, Mat2.mk.injEq]
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem eval_pos101_mul_M101 {N : Nat} (hN : 1 ≤ N) :
    evalShears (pos101 N) * M101 N = Mat2.negId := by
  have hLN : evalShears (List.replicate (N - 1) ShearOp.L) = ⟨1, 0, (N : Int) - 1, 1⟩ := by
    rw [evalShears_replicate_L]; congr 1; omega
  rw [pos101, evalShears, hLN]
  simp only [ShearOp.mat, Mat2.U, M101, Mat2.mul_def, Mat2.mul, Mat2.negId, Mat2.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem M101_mul_eval_pos101 {N : Nat} (hN : 1 ≤ N) :
    M101 N * evalShears (pos101 N) = Mat2.negId := by
  have hLN : evalShears (List.replicate (N - 1) ShearOp.L) = ⟨1, 0, (N : Int) - 1, 1⟩ := by
    rw [evalShears_replicate_L]; congr 1; omega
  rw [pos101, evalShears, hLN]
  simp only [ShearOp.mat, Mat2.U, M101, Mat2.mul_def, Mat2.mul, Mat2.negId, Mat2.mk.injEq,
    Int.one_mul, Int.zero_mul, Int.mul_one, Int.zero_add, Int.neg_mul]
  have h1p : (1 : Int) + ((N : Int) - 1) = (N : Int) := by omega
  have hc : ((N : Int) - 1) * (N : Int) = (N : Int) * ((N : Int) - 1) := Int.mul_comm _ _
  refine ⟨by omega, by omega, ?_, by omega⟩
  rw [h1p, hc]; omega

def diagSign (inv0 inv1 : Bool) : Mat2 :=
  ⟨if inv0 then -1 else 1, 0, 0, if inv1 then -1 else 1⟩

theorem diagSign_det (i0 i1 : Bool) :
    Mat2.det (diagSign i0 i1) = if i0 = i1 then 1 else -1 := by
  cases i0 <;> cases i1 <;> decide

theorem ms45_checkpoint101_finish_shears_invs {N : Nat} (hN : 1 ≤ N)
    (ops : List ShearOp) (i0 i1 : Bool) (invCount : Nat)
    (hinv : invCount ≥ (if i0 then 1 else 0) + (if i1 then 1 else 0))
    (hred : diagSign i0 i1 * (evalShears ops * M101 N) = Mat2.id) :
    N + 2 ≤ ops.length + invCount := by
  have hdet_prod : Mat2.det (diagSign i0 i1 * (evalShears ops * M101 N)) = 1 := by
    rw [hred]; exact Mat2.det_id
  rw [Mat2.det_mul, Mat2.det_mul, det_evalShears, det_M101, diagSign_det] at hdet_prod
  have hi_eq : i0 = i1 := by
    cases i0 <;> cases i1 <;> simp at hdet_prod ⊢
  have hM_pos := M101_mul_eval_pos101 hN
  cases i0 with
  | false =>
    have hhi1 : i1 = false := hi_eq.symm
    subst hhi1
    have hid : diagSign false false = Mat2.id := rfl
    rw [hid, Mat2.id_mul] at hred
    have hops_neg : evalShears ops = Mat2.neg (evalShears (pos101 N)) := by
      have h1 : evalShears ops * (M101 N * evalShears (pos101 N)) =
          (evalShears ops * M101 N) * evalShears (pos101 N) := (Mat2.mul_assoc _ _ _).symm
      rw [hM_pos, Mat2.mul_negId, hred, Mat2.id_mul] at h1
      have h2 := congrArg Mat2.neg h1
      rw [Mat2.neg_neg] at h2
      exact h2
    have hlb := pos_shear_lower_bound (pos101_isPositive N) (Or.inr hops_neg)
    rw [pos101_length hN] at hlb
    have hne : ops.length ≠ N := by
      intro hlen_eq
      have hlen' : ops.length = (pos101 N).length := by rw [hlen_eq, pos101_length hN]
      have huniq := (pos_shear_unique_at_min (pos101_isPositive N) (Or.inr hops_neg) hlen').2
      rw [hops_neg] at huniq
      exact Mat2.neg_ne_self_of_det_one (det_evalShears (pos101 N)) huniq
    have hpar := shear_length_parity_eq (Or.inr hops_neg)
    rw [pos101_length hN] at hpar
    omega
  | true =>
    have hhi1 : i1 = true := hi_eq.symm
    subst hhi1
    have hdiag : diagSign true true = Mat2.negId := rfl
    rw [hdiag, Mat2.negId_mul] at hred
    have hops_pos : evalShears ops = evalShears (pos101 N) := by
      have h1 : evalShears ops * (M101 N * evalShears (pos101 N)) =
          (evalShears ops * M101 N) * evalShears (pos101 N) := (Mat2.mul_assoc _ _ _).symm
      have hred' : evalShears ops * M101 N = Mat2.negId := by
        have h2 := congrArg Mat2.neg hred; rw [Mat2.neg_neg] at h2; exact h2.trans (by decide)
      rw [hM_pos, Mat2.mul_negId, hred', Mat2.negId_mul] at h1
      exact (Mat2.neg_eq_neg_iff _ _).mp h1
    have hlb := pos_shear_lower_bound (pos101_isPositive N) (Or.inl hops_pos)
    rw [pos101_length hN] at hlb
    simp at hinv
    omega

theorem ms45_checkpoint101_total {N buildMult buildConj finishConj opsLen invCount : Nat}
    (hbuildM : N - 1 ≤ buildMult) (hbuildC : N - 1 ≤ buildConj)
    (hfinC : 1 ≤ finishConj) (hfinMI : N + 2 ≤ opsLen + invCount) (hN : 1 ≤ N) :
    3 * N + 1 ≤ buildMult + buildConj + opsLen + invCount + finishConj := by
  omega

/-! ## 7. MS-45 Theorem 2: Three-Phase Tower (`3N + 1`) -/

def MTower (deltaPos : Bool) (N : Nat) : Mat2 :=
  ⟨if deltaPos then -1 else 1, 0, 1 - (N : Int), 1⟩

theorem det_MTower (deltaPos : Bool) (N : Nat) :
    Mat2.det (MTower deltaPos N) = if deltaPos then -1 else 1 := by
  cases deltaPos <;> simp [MTower, Mat2.det]

def posTower (N : Nat) : List ShearOp :=
  List.replicate (N - 1) ShearOp.L

theorem posTower_isPositive (N : Nat) : isPositive (posTower N) := by
  simp [posTower]
  induction (N - 1) with
  | zero => trivial
  | succ k ih => simpa [List.replicate_succ, isPositive] using ih

theorem posTower_length (N : Nat) : (posTower N).length = N - 1 := by
  simp [posTower]

theorem ms45_tower_finish_bound {N : Nat} (hN : 1 ≤ N) (deltaPos : Bool)
    (ops : List ShearOp) (i0 i1 : Bool) (invFin : Nat)
    (hinv : invFin ≥ (if i0 then 1 else 0) + (if i1 then 1 else 0))
    (hred : diagSign i0 i1 * (evalShears ops * MTower deltaPos N) = Mat2.id) :
    N - 1 ≤ ops.length ∧ (deltaPos = true → 1 ≤ invFin) := by
  have hdet_prod : Mat2.det (diagSign i0 i1 * (evalShears ops * MTower deltaPos N)) = 1 := by
    rw [hred]; exact Mat2.det_id
  rw [Mat2.det_mul, Mat2.det_mul, det_evalShears, det_MTower, diagSign_det] at hdet_prod
  have hLN : evalShears (posTower N) = ⟨1, 0, (N : Int) - 1, 1⟩ := by
    rw [posTower, evalShears_replicate_L]; congr 1; omega
  have hMt_pos : MTower false N * evalShears (posTower N) = Mat2.id := by
    rw [hLN]
    change (⟨1, 0, 1 - (N : Int), 1⟩ : Mat2) * ⟨1, 0, (N : Int) - 1, 1⟩ = ⟨1, 0, 0, 1⟩
    simp only [Mat2.mul_def, Mat2.mul, Mat2.mk.injEq]
    refine ⟨?_, by decide, ?_, ?_⟩
    · rw [Int.zero_mul]; omega
    · rw [Int.mul_one, Int.one_mul]; omega
    · rw [Int.mul_zero]; omega
  constructor
  · cases deltaPos with
    | false =>
      have hi_eq : i0 = i1 := by cases i0 <;> cases i1 <;> simp at hdet_prod ⊢
      have hops : evalShears ops = evalShears (posTower N) ∨
          evalShears ops = Mat2.neg (evalShears (posTower N)) := by
        cases hi0 : i0 with
        | false =>
          have hi1 : i1 = false := by rw [← hi_eq, hi0]
          rw [hi0, hi1] at hred; change Mat2.id * _ = _ at hred; rw [Mat2.id_mul] at hred
          left
          have h1 := congrArg (· * evalShears (posTower N)) hred
          dsimp only at h1
          rw [Mat2.mul_assoc, hMt_pos, Mat2.mul_id, Mat2.id_mul] at h1
          exact h1
        | true =>
          have hi1 : i1 = true := by rw [← hi_eq, hi0]
          rw [hi0, hi1] at hred; change Mat2.negId * _ = _ at hred; rw [Mat2.negId_mul] at hred
          have hred' : evalShears ops * MTower false N = Mat2.negId := by
            have h2 := congrArg Mat2.neg hred; rw [Mat2.neg_neg] at h2; exact h2.trans (by decide)
          right
          have h1 := congrArg (· * evalShears (posTower N)) hred'
          dsimp only at h1
          rw [Mat2.mul_assoc, hMt_pos, Mat2.mul_id, Mat2.negId_mul] at h1
          exact h1
      have hlb := pos_shear_lower_bound (posTower_isPositive N) hops
      rwa [posTower_length N] at hlb
    | true =>
      have hi_ne : i0 ≠ i1 := by cases i0 <;> cases i1 <;> simp at hdet_prod ⊢
      let flipOp : ShearOp → ShearOp
        | .U => .Uinv | .Uinv => .U | .L => .Linv | .Linv => .L
      have hflip_mat : ∀ s : ShearOp, Mat2.inv0 * s.mat * Mat2.inv0 = (flipOp s).mat := by
        intro s; cases s <;> decide
      have hflip_eval : ∀ xs : List ShearOp,
          Mat2.inv0 * evalShears xs * Mat2.inv0 = evalShears (xs.map flipOp) := by
        intro xs
        induction xs with
        | nil => decide
        | cons x xs ih =>
          simp only [List.map_cons, evalShears]
          have hinv0_sq : Mat2.inv0 * Mat2.inv0 = Mat2.id := by decide
          calc Mat2.inv0 * (x.mat * evalShears xs) * Mat2.inv0
            _ = (Mat2.inv0 * x.mat * Mat2.inv0) * (Mat2.inv0 * evalShears xs * Mat2.inv0) := by
              simp only [Mat2.mul_assoc]; rw [← Mat2.mul_assoc Mat2.inv0 Mat2.inv0, hinv0_sq, Mat2.id_mul]
            _ = (flipOp x).mat * evalShears (xs.map flipOp) := by rw [hflip_mat, ih]
      have hMt_sq : MTower true N * MTower true N = Mat2.id := by
        change (⟨-1, 0, 1 - (N : Int), 1⟩ : Mat2) * ⟨-1, 0, 1 - (N : Int), 1⟩ = ⟨1, 0, 0, 1⟩
        simp only [Mat2.mul_def, Mat2.mul, Mat2.mk.injEq]
        refine ⟨?_, by decide, ?_, ?_⟩
        · rw [Int.zero_mul]; omega
        · rw [Int.mul_neg, Int.mul_one, Int.one_mul]; omega
        · rw [Int.mul_zero]; omega
      have hMt_eq : MTower true N = evalShears (posTower N) * Mat2.inv0 := by
        rw [hLN]
        change (⟨-1, 0, 1 - (N : Int), 1⟩ : Mat2) = ⟨1, 0, (N : Int) - 1, 1⟩ * ⟨-1, 0, 0, 1⟩
        simp only [Mat2.mul_def, Mat2.mul, Mat2.mk.injEq]
        refine ⟨by decide, by decide, ?_, ?_⟩
        · rw [Int.mul_neg, Int.mul_one, Int.mul_zero, Int.add_zero]; omega
        · rw [Int.mul_zero]; omega
      have hops_flip : evalShears (ops.map flipOp) = evalShears (posTower N) ∨
          evalShears (ops.map flipOp) = Mat2.neg (evalShears (posTower N)) := by
        have h1 : evalShears ops = (diagSign i0 i1) * MTower true N := by
          have hd_sq : diagSign i0 i1 * diagSign i0 i1 = Mat2.id := by
            cases i0 <;> cases i1 <;> first | exact absurd rfl hi_ne | decide
          have step1 := congrArg (diagSign i0 i1 * ·) hred
          dsimp only at step1
          rw [← Mat2.mul_assoc, ← Mat2.mul_assoc, hd_sq, Mat2.id_mul, Mat2.mul_id] at step1
          have step2 := congrArg (· * MTower true N) step1
          dsimp only at step2
          rw [Mat2.mul_assoc, hMt_sq, Mat2.mul_id] at step2
          exact step2
        have hdiag_form : diagSign i0 i1 = Mat2.inv0 ∨ diagSign i0 i1 = Mat2.neg Mat2.inv0 := by
          cases i0 <;> cases i1 <;> first | exact absurd rfl hi_ne | (left; decide) | (right; decide)
        have hinv0_sq : Mat2.inv0 * Mat2.inv0 = Mat2.id := by decide
        rcases hdiag_form with hd | hd
        · left
          rw [← hflip_eval ops, h1, hd, hMt_eq]
          calc Mat2.inv0 * (Mat2.inv0 * (evalShears (posTower N) * Mat2.inv0)) * Mat2.inv0
            _ = (Mat2.inv0 * Mat2.inv0) * evalShears (posTower N) * (Mat2.inv0 * Mat2.inv0) := by
              simp [Mat2.mul_assoc]
            _ = evalShears (posTower N) := by rw [hinv0_sq, Mat2.id_mul, Mat2.mul_id]
        · right
          rw [← hflip_eval ops, h1, hd, hMt_eq, Mat2.neg_mul, Mat2.mul_neg, Mat2.neg_mul]
          congr 1
          calc Mat2.inv0 * (Mat2.inv0 * (evalShears (posTower N) * Mat2.inv0)) * Mat2.inv0
            _ = (Mat2.inv0 * Mat2.inv0) * evalShears (posTower N) * (Mat2.inv0 * Mat2.inv0) := by
              simp [Mat2.mul_assoc]
            _ = evalShears (posTower N) := by rw [hinv0_sq, Mat2.id_mul, Mat2.mul_id]
      have hlb := pos_shear_lower_bound (posTower_isPositive N) hops_flip
      rw [posTower_length N, List.length_map] at hlb
      exact hlb
  · intro hdt; subst hdt
    cases i0 <;> cases i1 <;> simp at hdet_prod hinv <;> omega

theorem ms45_tower_total {N openMult buildMult buildConj invRow1OB invRow0OB finShears finConj invFin : Nat}
    (hN : 1 ≤ N) (deltaPos : Bool)
    (hopen : 1 ≤ openMult)
    (hbm : N - 1 ≤ buildMult) (hbc : N - 1 ≤ buildConj)
    (hr1 : 1 ≤ invRow1OB)
    (hfs : N - 1 ≤ finShears) (hfc : 1 ≤ finConj)
    (hdelta : (deltaPos = true → 1 ≤ invFin) ∧ (deltaPos = false → 1 ≤ invRow0OB)) :
    3 * N + 1 ≤ openMult + buildMult + buildConj + invRow1OB + invRow0OB + finShears + finConj + invFin := by
  cases deltaPos
  · have := hdelta.2 rfl; omega
  · have := hdelta.1 rfl; omega

end MS45
