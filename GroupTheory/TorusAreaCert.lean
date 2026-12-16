import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace TorusAreaCert

open scoped BigOperators

section Definitions

def conjProd {G : Type*} [Group G] (r : G) : List (G × Bool) → G
  | [] => 1
  | (g, pos) :: rest => (g * (if pos then r else r⁻¹) * g⁻¹) * conjProd r rest

def xWord : FreeGroup (Fin 2) := FreeGroup.of 0
def yWord : FreeGroup (Fin 2) := FreeGroup.of 1
def RWord : FreeGroup (Fin 2) := yWord⁻¹ * xWord * yWord * xWord⁻¹ * yWord⁻¹ * xWord⁻¹
def TWord (n : ℕ) : FreeGroup (Fin 2) := xWord ^ n * yWord ^ (n + 1)

def mixedProd {G : Type*} [Group G] (r t : G) : List (G × Bool × Bool) → G
  | [] => 1
  | (g, pos, isR) :: rest =>
      (g * (let w := if isR then r else t; if pos then w else w⁻¹) * g⁻¹) * mixedProd r t rest

def countR {α : Type*} : List (α × Bool × Bool) → ℕ
  | [] => 0
  | (_, _, isR) :: rest => (if isR then 1 else 0) + countR rest

def countT {α : Type*} : List (α × Bool × Bool) → ℕ
  | [] => 0
  | (_, _, isR) :: rest => (if isR then 0 else 1) + countT rest

end Definitions

section UpperBound

private lemma conjProd_append {G : Type*} [Group G] (r : G) (cs₁ cs₂ : List (G × Bool)) :
    conjProd r (cs₁ ++ cs₂) = conjProd r cs₁ * conjProd r cs₂ := by
  induction cs₁ with
  | nil => simp [conjProd]
  | cons c cs₁ ih => simp [conjProd, ih, mul_assoc]

private lemma conjProd_map_conj {G : Type*} [Group G] (r h : G) (cs : List (G × Bool)) :
    h * conjProd r cs * h⁻¹ = conjProd r (cs.map (fun (g, pos) => (h * g, pos))) := by
  induction cs with
  | nil => simp [conjProd]
  | cons c cs ih =>
      rcases c with ⟨g, pos⟩
      simp only [List.map_cons, conjProd]
      rw [← ih]
      group

private lemma conjProd_inv {G : Type*} [Group G] (r : G) (cs : List (G × Bool)) :
    (conjProd r cs)⁻¹ = conjProd r (cs.reverse.map (fun (g, pos) => (g, !pos))) := by
  induction cs with
  | nil => simp [conjProd]
  | cons c cs ih =>
      rcases c with ⟨g, pos⟩
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        conjProd_append, conjProd]
      rw [mul_inv_rev, ih]
      congr 1
      cases pos <;> simp [mul_assoc]

private lemma pow_left_conjProd {G : Type*} [Group G] (r z : G) (k : ℕ) :
    ∃ cs : List (G × Bool), cs.length = k ∧ (r * z) ^ k = conjProd r cs * z ^ k := by
  induction k with
  | zero => exact ⟨[], rfl, by simp [conjProd]⟩
  | succ k ih =>
      rcases ih with ⟨cs, hlen, hEq⟩
      refine ⟨(1, true) :: cs.map (fun (g, pos) => (z * g, pos)), ?_, ?_⟩
      · simp [hlen]
      · rw [pow_succ', hEq, pow_succ']
        have hc := conjProd_map_conj r z cs
        simp only [conjProd, ↓reduceIte, one_mul, inv_one, mul_one]
        calc
          r * z * (conjProd r cs * z ^ k)
              = r * (z * conjProd r cs * z⁻¹) * (z * z ^ k) := by group
          _ = r * conjProd r (cs.map (fun (g, pos) => (z * g, pos))) * (z * z ^ k) := by rw [hc]

private lemma step_y_u_y {G : Type*} [Group G] (x y : G) :
    let r := y⁻¹ * x * y * x⁻¹ * y⁻¹ * x⁻¹
    let u := x * y
    y⁻¹ * u * y = r * u ^ 2 := by
  intro r u
  dsimp only [r, u]
  rw [sq]
  group

private lemma conj_pow_eq {G : Type*} [Group G] (a b : G) (k : ℕ) :
    (a * b * a⁻¹) ^ k = a * b ^ k * a⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih]; group

private lemma pow_conj_u {G : Type*} [Group G] (x y : G) (i : ℕ) :
    let r := y⁻¹ * x * y * x⁻¹ * y⁻¹ * x⁻¹
    let u := x * y
    ∃ cs : List (G × Bool), cs.length = 2 ^ i - 1 ∧
      y⁻¹ ^ i * u * y ^ i = conjProd r cs * u ^ (2 ^ i) := by
  intro r u
  induction i with
  | zero => exact ⟨[], rfl, by simp [conjProd]⟩
  | succ i ih =>
      rcases ih with ⟨cs₁, hlen₁, hEq₁⟩
      have hmid : y⁻¹ ^ (i + 1) * u * y ^ (i + 1) = y⁻¹ * (y⁻¹ ^ i * u * y ^ i) * y := by
        rw [pow_succ', pow_succ]
        group
      have hyuy : (y⁻¹ * u * y) ^ (2 ^ i) = (r * u ^ 2) ^ (2 ^ i) := by
        rw [step_y_u_y x y]
      rcases pow_left_conjProd r (u ^ 2) (2 ^ i) with ⟨cs₂, hlen₂, hEq₂⟩
      refine ⟨cs₁.map (fun (g, pos) => (y⁻¹ * g, pos)) ++ cs₂, ?_, ?_⟩
      · simp only [List.length_append, List.length_map, hlen₁, hlen₂]
        have hp : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
        omega
      · rw [hmid, hEq₁, conjProd_append, ← conjProd_map_conj r y⁻¹ cs₁]
        have hdist : y⁻¹ * (conjProd r cs₁ * u ^ (2 ^ i)) * y =
            (y⁻¹ * conjProd r cs₁ * y⁻¹⁻¹) * (y⁻¹ * u * y) ^ (2 ^ i) := by
          rw [inv_inv, show (y⁻¹ * u * y) ^ (2 ^ i) = y⁻¹ * u ^ (2 ^ i) * y from by
            simpa only [inv_inv] using conj_pow_eq y⁻¹ u (2 ^ i)]
          group
        rw [hdist, hyuy, hEq₂, ← pow_mul, show 2 * 2 ^ i = 2 ^ (i + 1) by ring]
        simp only [mul_assoc]

private lemma one_le_pow_two_sub (n : ℕ) : n ≤ 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega

private lemma expand_xy_pow {G : Type*} [Group G] (x y : G) (n : ℕ) :
    let r := y⁻¹ * x * y * x⁻¹ * y⁻¹ * x⁻¹
    let u := x * y
    ∃ cs : List (G × Bool), cs.length = 2 ^ n - 1 - n ∧
      x ^ n * y ^ n = conjProd r cs * u ^ (2 ^ n - 1) := by
  intro r u
  induction n with
  | zero => exact ⟨[], rfl, by simp [conjProd]⟩
  | succ n ih =>
      rcases ih with ⟨cs₁, hlen₁, hEq₁⟩
      rcases pow_conj_u x y n with ⟨cs₂, hlen₂, hEq₂⟩
      have hsplit : x ^ (n + 1) * y ^ (n + 1) = (x ^ n * y ^ n) * (y⁻¹ ^ n * u * y ^ n) := by
        rw [pow_succ, pow_succ']
        dsimp only [u]
        have : y ^ n * y⁻¹ ^ n = 1 := by
          rw [← (Commute.inv_right (Commute.refl y)).mul_pow, mul_inv_cancel, one_pow]
        calc
          x ^ n * x * (y * y ^ n)
              = x ^ n * (y ^ n * y⁻¹ ^ n) * (x * y) * y ^ n := by rw [this, mul_one]; group
          _ = (x ^ n * y ^ n) * (y⁻¹ ^ n * (x * y) * y ^ n) := by group
      refine ⟨cs₁ ++ cs₂.map (fun (g, pos) => (u ^ (2 ^ n - 1) * g, pos)), ?_, ?_⟩
      · simp only [List.length_append, List.length_map, hlen₁, hlen₂]
        have h1 : n ≤ 2 ^ n - 1 := one_le_pow_two_sub n
        have h2 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        omega
      · rw [hsplit, hEq₁, hEq₂, conjProd_append, ← conjProd_map_conj r (u ^ (2 ^ n - 1)) cs₂]
        have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
        have hexp : u ^ (2 ^ n - 1) * u ^ (2 ^ n) = u ^ (2 ^ (n + 1) - 1) := by
          rw [← pow_add]
          congr 1
          omega
        calc
          conjProd r cs₁ * u ^ (2 ^ n - 1) * (conjProd r cs₂ * u ^ (2 ^ n))
              = conjProd r cs₁ * (u ^ (2 ^ n - 1) * conjProd r cs₂ * (u ^ (2 ^ n - 1))⁻¹) *
                  (u ^ (2 ^ n - 1) * u ^ (2 ^ n)) := by group
          _ = conjProd r cs₁ * (u ^ (2 ^ n - 1) * conjProd r cs₂ * (u ^ (2 ^ n - 1))⁻¹) *
                  u ^ (2 ^ (n + 1) - 1) := by rw [hexp]

private lemma single_descent_u_y {G : Type*} [Group G] (x y : G) (a : ℕ) :
    let r := y⁻¹ * x * y * x⁻¹ * y⁻¹ * x⁻¹
    let u := x * y
    u⁻¹ ^ 2 * (u ^ (a + 1) * y) * u ^ 2 =
      conjProd r [(u ^ a * u⁻¹ * y, false)] * (u ^ a * y) := by
  intro r u
  have hcomm : u⁻¹ ^ 2 * u ^ (a + 1) = u ^ a * u⁻¹ := by
    calc
      u⁻¹ ^ 2 * u ^ (a + 1)
          = u⁻¹ * (u⁻¹ * u) * u ^ a := by rw [sq, pow_succ']; simp only [mul_assoc]
      _ = u⁻¹ * u ^ a := by simp only [inv_mul_cancel, mul_one]
      _ = u ^ a * u⁻¹ := (Commute.pow_right (Commute.inv_left (Commute.refl u)) a).eq
  have h1 : u⁻¹ ^ 2 * (u ^ (a + 1) * y) * u ^ 2 = (u ^ a * u⁻¹) * y * u ^ 2 := by
    calc
      u⁻¹ ^ 2 * (u ^ (a + 1) * y) * u ^ 2
          = (u⁻¹ ^ 2 * u ^ (a + 1)) * y * u ^ 2 := by simp only [mul_assoc]
      _ = (u ^ a * u⁻¹) * y * u ^ 2 := by rw [hcomm]
  rw [h1]
  dsimp only [conjProd, r, u]
  rw [if_neg Bool.false_ne_true, mul_one, sq]
  group

private lemma multi_descent_u_y {G : Type*} [Group G] (x y : G) (a k : ℕ) :
    let r := y⁻¹ * x * y * x⁻¹ * y⁻¹ * x⁻¹
    let u := x * y
    ∃ cs : List (G × Bool), cs.length = k ∧
      u⁻¹ ^ (2 * k) * (u ^ (a + k) * y) * u ^ (2 * k) = conjProd r cs * (u ^ a * y) := by
  intro r u
  induction k with
  | zero => exact ⟨[], rfl, by simp [conjProd]⟩
  | succ k ih =>
      rcases ih with ⟨cs, hlen, hEq⟩
      have h1 := single_descent_u_y x y (a + k)
      have hshift : u⁻¹ ^ (2 * (k + 1)) * (u ^ (a + (k + 1)) * y) * u ^ (2 * (k + 1)) =
          u⁻¹ ^ (2 * k) * (u⁻¹ ^ 2 * (u ^ ((a + k) + 1) * y) * u ^ 2) * u ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_add, add_assoc a k 1]
        group
      refine ⟨[(u⁻¹ ^ (2 * k) * (u ^ (a + k) * u⁻¹ * y), false)] ++ cs, ?_, ?_⟩
      · simp [hlen]
      · rw [hshift, h1, conjProd_append]
        have hstep : u⁻¹ ^ (2 * k) * (conjProd r [(u ^ (a + k) * u⁻¹ * y, false)] * (u ^ (a + k) * y)) * u ^ (2 * k) =
            (u⁻¹ ^ (2 * k) * conjProd r [(u ^ (a + k) * u⁻¹ * y, false)] * (u⁻¹ ^ (2 * k))⁻¹) *
              (u⁻¹ ^ (2 * k) * (u ^ (a + k) * y) * u ^ (2 * k)) := by
          group
        rw [hstep, conjProd_map_conj, hEq]
        simp only [List.map_cons, List.map_nil, conjProd, mul_one, mul_assoc]

theorem annular_upper_bound {G : Type*} [Group G] (x y : G) (n m : ℕ) (hmn : m ≤ n) :
    let r := y⁻¹ * x * y * x⁻¹ * y⁻¹ * x⁻¹
    let Tn := x ^ n * y ^ (n + 1)
    let Tm := x ^ m * y ^ (m + 1)
    ∃ (h : G) (cs : List (G × Bool)),
      cs.length = 2 ^ (n + 1) - 2 - n - m ∧
      (h * Tn * h⁻¹) * Tm⁻¹ = conjProd r cs := by
  intro r Tn Tm
  let u := x * y
  rcases expand_xy_pow x y n with ⟨csN, hlenN, hEqN⟩
  rcases expand_xy_pow x y m with ⟨csM, hlenM, hEqM⟩
  have hpow : 2 ^ m - 1 ≤ 2 ^ n - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hmn) 1
  let k := (2 ^ n - 1) - (2 ^ m - 1)
  have hk_add : (2 ^ m - 1) + k = 2 ^ n - 1 := Nat.add_sub_cancel' hpow
  rcases multi_descent_u_y x y (2 ^ m - 1) k with ⟨csK, hlenK, hEqK⟩
  rw [hk_add] at hEqK
  let h := u⁻¹ ^ (2 * k)
  refine ⟨h, csN.map (fun (g, pos) => (h * g, pos)) ++ csK ++
    csM.reverse.map (fun (g, pos) => (g, !pos)), ?_, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_reverse, hlenN, hlenK, hlenM, k]
    have h1 : n ≤ 2 ^ n - 1 := one_le_pow_two_sub n
    have h2 : m ≤ 2 ^ m - 1 := one_le_pow_two_sub m
    have hp_n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hp_m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  · have hTn : Tn = conjProd r csN * (u ^ (2 ^ n - 1) * y) := by
      dsimp only [Tn]
      rw [pow_succ, ← mul_assoc, hEqN, mul_assoc]
    have hTm : Tm = conjProd r csM * (u ^ (2 ^ m - 1) * y) := by
      dsimp only [Tm]
      rw [pow_succ, ← mul_assoc, hEqM, mul_assoc]
    have hhinv : h⁻¹ = u ^ (2 * k) := by
      dsimp only [h]
      rw [inv_pow, inv_inv]
    rw [conjProd_append, conjProd_append, ← conjProd_map_conj r h csN, ← conjProd_inv r csM]
    have hcalc : h * (conjProd r csN * (u ^ (2 ^ n - 1) * y)) * u ^ (2 * k) =
        (h * conjProd r csN * h⁻¹) * (u⁻¹ ^ (2 * k) * (u ^ (2 ^ n - 1) * y) * u ^ (2 * k)) := by
      dsimp only [h]
      group
    calc
      h * Tn * h⁻¹ * Tm⁻¹
          = (h * (conjProd r csN * (u ^ (2 ^ n - 1) * y)) * u ^ (2 * k)) *
              ((u ^ (2 ^ m - 1) * y)⁻¹ * (conjProd r csM)⁻¹) := by
            rw [hTn, hTm, hhinv, mul_inv_rev]
      _ = (h * conjProd r csN * h⁻¹) *
              ((u⁻¹ ^ (2 * k) * (u ^ (2 ^ n - 1) * y) * u ^ (2 * k)) * (u ^ (2 ^ m - 1) * y)⁻¹) *
              (conjProd r csM)⁻¹ := by
            rw [hcalc]
            simp only [mul_assoc]
      _ = (h * conjProd r csN * h⁻¹) * conjProd r csK * (conjProd r csM)⁻¹ := by
            rw [hEqK]
            dsimp only [u, r]
            group

theorem annular_upper_bound_free (n m : ℕ) (hmn : m ≤ n) :
    ∃ (h : FreeGroup (Fin 2)) (cs : List (FreeGroup (Fin 2) × Bool)),
      cs.length = 2 ^ (n + 1) - 2 - n - m ∧
      (h * TWord n * h⁻¹) * (TWord m)⁻¹ = conjProd RWord cs :=
  annular_upper_bound xWord yWord n m hmn

end UpperBound

section LowerBound

noncomputable section

structure AffChain where
  perm : ℚ ≃ ℚ
  chain : ℚ → (ℚ →₀ ℤ)

@[ext]
private lemma AffChain.ext {a b : AffChain} (hp : a.perm = b.perm)
    (hc : ∀ q, a.chain q = b.chain q) : a = b := by
  cases a; cases b; congr; exact funext hc

instance : Group AffChain where
  mul a b := ⟨a.perm.trans b.perm, fun q => a.chain q + b.chain (a.perm q)⟩
  one := ⟨Equiv.refl ℚ, fun _ => 0⟩
  inv a := ⟨a.perm.symm, fun q => -a.chain (a.perm.symm q)⟩
  mul_assoc a b c := by
    apply AffChain.ext
    · ext q; rfl
    · intro q
      change a.chain q + b.chain (a.perm q) + c.chain (b.perm (a.perm q)) =
        a.chain q + (b.chain (a.perm q) + c.chain (b.perm (a.perm q)))
      rw [add_assoc]
  one_mul a := by
    apply AffChain.ext
    · ext q; rfl
    · intro q
      change (0 : ℚ →₀ ℤ) + a.chain q = a.chain q
      rw [zero_add]
  mul_one a := by
    apply AffChain.ext
    · ext q; rfl
    · intro q
      change a.chain q + (0 : ℚ →₀ ℤ) = a.chain q
      rw [add_zero]
  inv_mul_cancel a := by
    apply AffChain.ext
    · ext q; exact a.perm.apply_symm_apply q
    · intro q
      change -a.chain (a.perm.symm q) + a.chain (a.perm.symm q) = 0
      rw [neg_add_cancel]

private def permX : ℚ ≃ ℚ where
  toFun q := (q + 1) / 2
  invFun q := 2 * q - 1
  left_inv q := by ring
  right_inv q := by ring

private def permY : ℚ ≃ ℚ where
  toFun q := 2 * q
  invFun q := q / 2
  left_inv q := by ring
  right_inv q := by ring

private def genX : AffChain := ⟨permX, fun q => -Finsupp.single ((q + 1) / 2) 1⟩
private def genY : AffChain := ⟨permY, fun q => Finsupp.single q 1⟩

private def affHom : FreeGroup (Fin 2) →* AffChain :=
  FreeGroup.lift fun i => if i = 0 then genX else genY

private lemma affHom_xWord : affHom xWord = genX := by
  simp [affHom, xWord]

private lemma affHom_yWord : affHom yWord = genY := by
  simp [affHom, yWord]

@[simp]
private lemma permX_apply (q : ℚ) : permX q = (q + 1) / 2 := rfl

@[simp]
private lemma permX_symm_apply (q : ℚ) : permX.symm q = 2 * q - 1 := rfl

@[simp]
private lemma permY_apply (q : ℚ) : permY q = 2 * q := rfl

@[simp]
private lemma permY_symm_apply (q : ℚ) : permY.symm q = q / 2 := rfl

private lemma affHom_one_perm (q : ℚ) : (affHom 1).perm q = q := by
  rw [map_one]; rfl

private lemma affHom_one_chain (q : ℚ) : (affHom 1).chain q = 0 := by
  rw [map_one]; rfl

private lemma affHom_inv_perm (a : FreeGroup (Fin 2)) : (affHom a⁻¹).perm = (affHom a).perm.symm := by
  rw [map_inv]; rfl

private lemma affHom_inv_chain (a : FreeGroup (Fin 2)) (q : ℚ) :
    (affHom a⁻¹).chain q = -(affHom a).chain ((affHom a).perm.symm q) := by
  rw [map_inv]; rfl

private lemma affHom_mul_perm (a b : FreeGroup (Fin 2)) (q : ℚ) :
    (affHom (a * b)).perm q = (affHom b).perm ((affHom a).perm q) := by
  rw [map_mul]; rfl

private lemma affHom_mul_chain (a b : FreeGroup (Fin 2)) (q : ℚ) :
    (affHom (a * b)).chain q = (affHom a).chain q + (affHom b).chain ((affHom a).perm q) := by
  rw [map_mul]; rfl

private lemma affHom_conj_fixed_perm (h w : FreeGroup (Fin 2)) (p₀ q : ℚ)
    (hfix : (affHom w).perm p₀ = p₀) (hq : (affHom h).perm q = p₀) :
    (affHom (h * w * h⁻¹)).perm q = q := by
  rw [affHom_mul_perm, affHom_mul_perm, hq, hfix, affHom_inv_perm]
  exact (affHom h).perm.symm_apply_eq.mpr hq.symm

private lemma affHom_conj_fixed_chain (h w : FreeGroup (Fin 2)) (p₀ q : ℚ)
    (hfix : (affHom w).perm p₀ = p₀) (hq : (affHom h).perm q = p₀) :
    (affHom (h * w * h⁻¹)).chain q = (affHom w).chain p₀ := by
  rw [affHom_mul_chain, affHom_mul_chain, affHom_mul_perm, hq, hfix, affHom_inv_chain]
  have hsymm : (affHom h).perm.symm p₀ = q := (affHom h).perm.symm_apply_eq.mpr hq.symm
  rw [hsymm]
  abel

private lemma affHom_RWord :
    affHom RWord = ⟨Equiv.refl ℚ, fun q => Finsupp.single (q / 2 + 1) 1 - Finsupp.single (q / 2) 1⟩ := by
  apply AffChain.ext
  · ext q
    simp only [RWord, map_mul, map_inv, affHom_xWord, affHom_yWord]
    change permX.symm (permY.symm (permX.symm (permY (permX (permY.symm q))))) = q
    simp only [permX_apply, permX_symm_apply, permY_apply, permY_symm_apply]
    ring
  · intro q
    simp only [RWord, map_mul, map_inv, affHom_xWord, affHom_yWord]
    change (genY⁻¹ * genX * genY * genX⁻¹ * genY⁻¹ * genX⁻¹).chain q = _
    have hmul : ∀ (a b : AffChain) (r : ℚ), (a * b).chain r = a.chain r + b.chain (a.perm r) :=
      fun _ _ _ => rfl
    have hinv : ∀ (a : AffChain) (r : ℚ), a⁻¹.chain r = -a.chain (a.perm.symm r) :=
      fun _ _ => rfl
    have hp : ∀ (a b : AffChain) (r : ℚ), (a * b).perm r = b.perm (a.perm r) :=
      fun _ _ _ => rfl
    have hinvp : ∀ (a : AffChain) (r : ℚ), a⁻¹.perm r = a.perm.symm r :=
      fun _ _ => rfl
    simp only [hmul, hinv, hp, hinvp, genX, genY, permX_apply, permX_symm_apply, permY_apply, permY_symm_apply]
    have e₁ : (2 * (2 * ((q / 2 + 1) / 2)) - 1 + 1) / 2 = q / 2 + 1 := by ring
    have e₂ : (2 * (2 * ((q / 2 + 1) / 2)) - 1) / 2 = q / 2 + 1 / 2 := by ring
    have e₃ : (2 * (q / 2 + 1 / 2) - 1 + 1) / 2 = q / 2 + 1 / 2 := by ring
    rw [e₁, e₂, e₃]
    abel

private lemma affHom_conj_RWord (g : FreeGroup (Fin 2)) (pos : Bool) :
    affHom (g * (if pos then RWord else RWord⁻¹) * g⁻¹) =
      ⟨Equiv.refl ℚ, fun q => if pos then
        Finsupp.single ((affHom g).perm q / 2 + 1) 1 - Finsupp.single ((affHom g).perm q / 2) 1
      else
        -(Finsupp.single ((affHom g).perm q / 2 + 1) 1 - Finsupp.single ((affHom g).perm q / 2) 1)⟩ := by
  have hRinv : affHom RWord⁻¹ =
      ⟨Equiv.refl ℚ, fun q => -(Finsupp.single (q / 2 + 1) 1 - Finsupp.single (q / 2) 1)⟩ := by
    rw [map_inv, affHom_RWord]
    apply AffChain.ext
    · ext q; rfl
    · intro q; rfl
  apply AffChain.ext
  · ext q
    rw [affHom_mul_perm, affHom_mul_perm, affHom_inv_perm]
    cases pos
    · rw [if_neg Bool.false_ne_true, hRinv]; simp
    · rw [if_pos rfl, affHom_RWord]; simp
  · intro q
    rw [affHom_mul_chain, affHom_mul_chain, affHom_mul_perm, affHom_inv_chain]
    cases pos
    · rw [if_neg Bool.false_ne_true, hRinv]
      change (affHom g).chain q + _ + (-(affHom g).chain ((affHom g).perm.symm ((affHom g).perm q))) = _
      simp [(affHom g).perm.symm_apply_apply]
    · rw [if_pos rfl, affHom_RWord]
      change (affHom g).chain q + _ + (-(affHom g).chain ((affHom g).perm.symm ((affHom g).perm q))) = _
      simp [(affHom g).perm.symm_apply_apply]

private lemma affHom_conjProd_perm (cs : List (FreeGroup (Fin 2) × Bool)) :
    (affHom (conjProd RWord cs)).perm = Equiv.refl ℚ := by
  induction cs with
  | nil =>
      ext q
      exact affHom_one_perm q
  | cons c cs ih =>
      rcases c with ⟨g, pos⟩
      ext q
      simp only [conjProd]
      rw [affHom_mul_perm, affHom_conj_RWord, ih]
      rfl

section TailSum
open Classical

private def tailSum (c : ℚ →₀ ℤ) (p : ℚ) : ℤ :=
  c.sum (fun q v => if ∃ k : ℕ, 1 ≤ k ∧ q = p + (k : ℚ) then -v else 0)

private lemma tailSum_zero (p : ℚ) : tailSum 0 p = 0 := by
  simp [tailSum]

private lemma tailSum_add (c₁ c₂ : ℚ →₀ ℤ) (p : ℚ) :
    tailSum (c₁ + c₂) p = tailSum c₁ p + tailSum c₂ p := by
  unfold tailSum
  apply Finsupp.sum_add_index'
  · intro q; simp
  · intro q v₁ v₂; split_ifs <;> ring

private lemma tailSum_neg (c : ℚ →₀ ℤ) (p : ℚ) :
    tailSum (-c) p = -tailSum c p := by
  have h := tailSum_add c (-c) p
  rw [add_neg_cancel, tailSum_zero] at h
  linarith

private lemma tailSum_sub (c₁ c₂ : ℚ →₀ ℤ) (p : ℚ) :
    tailSum (c₁ - c₂) p = tailSum c₁ p - tailSum c₂ p := by
  rw [sub_eq_add_neg, tailSum_add, tailSum_neg, sub_eq_add_neg]

private lemma tailSum_single (q p : ℚ) :
    tailSum (Finsupp.single q 1) p =
      if ∃ k : ℕ, 1 ≤ k ∧ q = p + (k : ℚ) then -1 else 0 := by
  unfold tailSum
  rw [Finsupp.sum_single_index (by simp)]

end TailSum

private lemma tailSum_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ →₀ ℤ) (p : ℚ) :
    tailSum (∑ i ∈ s, f i) p = ∑ i ∈ s, tailSum (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tailSum_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, tailSum_add, ih]

private lemma tailSum_interval (a : ℚ) (d : ℕ) (p : ℚ) :
    tailSum (Finsupp.single (a + (d : ℚ)) 1 - Finsupp.single a 1) p =
      if ∃ t : ℕ, t < d ∧ p = a + (t : ℚ) then -1 else 0 := by
  classical
  rw [tailSum_sub, tailSum_single, tailSum_single]
  by_cases h : ∃ t : ℕ, t < d ∧ p = a + (t : ℚ)
  · rcases h with ⟨t, ht, rfl⟩
    conv_rhs => rw [if_pos ⟨t, ht, rfl⟩]
    have h1 : ∃ k : ℕ, 1 ≤ k ∧ a + (d : ℚ) = (a + (t : ℚ)) + (k : ℚ) := by
      refine ⟨d - t, by omega, ?_⟩
      have hsub : ((d - t : ℕ) : ℚ) = (d : ℚ) - (t : ℚ) := Nat.cast_sub (by omega)
      linarith
    have h2 : ¬∃ k : ℕ, 1 ≤ k ∧ a = (a + (t : ℚ)) + (k : ℚ) := by
      rintro ⟨k, hk, heq⟩
      have hkpos : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have ht0 : (0 : ℚ) ≤ (t : ℚ) := by positivity
      linarith
    rw [if_pos h1, if_neg h2]
    ring
  · rw [if_neg h]
    have heqv : (∃ k : ℕ, 1 ≤ k ∧ a + (d : ℚ) = p + (k : ℚ)) ↔
        (∃ k : ℕ, 1 ≤ k ∧ a = p + (k : ℚ)) := by
      constructor
      · rintro ⟨k, hk, heq⟩
        by_cases hkd : k ≤ d
        · exfalso
          apply h
          refine ⟨d - k, by omega, ?_⟩
          have hsub : ((d - k : ℕ) : ℚ) = (d : ℚ) - (k : ℚ) := Nat.cast_sub hkd
          linarith
        · refine ⟨k - d, by omega, ?_⟩
          have hsub : ((k - d : ℕ) : ℚ) = (k : ℚ) - (d : ℚ) := Nat.cast_sub (by omega)
          linarith
      · rintro ⟨k, hk, heq⟩
        refine ⟨k + d, by omega, ?_⟩
        push_cast
        linarith
    by_cases h1 : ∃ k : ℕ, 1 ≤ k ∧ a + (d : ℚ) = p + (k : ℚ)
    · rw [if_pos h1, if_pos (heqv.mp h1)]; ring
    · rw [if_neg h1, if_neg (mt heqv.mpr h1)]; ring

private lemma tailSum_unit (a p : ℚ) :
    tailSum (Finsupp.single (a + 1) 1 - Finsupp.single a 1) p =
      if p = a then -1 else 0 := by
  have h := tailSum_interval a 1 p
  norm_num at h
  exact h

private lemma finset_sum_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℕ)
    (h : ∀ i ∈ s, f i ≤ g i) : ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.add_le_add (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma tailSum_conjProd_bound (cs : List (FreeGroup (Fin 2) × Bool))
    (q : ℚ) (S : Finset ℚ) :
    (∑ p ∈ S, (tailSum ((affHom (conjProd RWord cs)).chain q) p).natAbs) ≤ cs.length := by
  induction cs with
  | nil =>
      rw [conjProd, affHom_one_chain]
      simp [tailSum_zero]
  | cons c cs ih =>
      rcases c with ⟨g, pos⟩
      simp only [conjProd]
      rw [affHom_mul_chain]
      have hperm : (affHom (g * (if pos then RWord else RWord⁻¹) * g⁻¹)).perm q = q := by
        rw [affHom_conj_RWord]; rfl
      rw [hperm, affHom_conj_RWord]
      have hcell : ∀ p ∈ S,
          (tailSum ((if pos then
            Finsupp.single ((affHom g).perm q / 2 + 1) 1 - Finsupp.single ((affHom g).perm q / 2) 1
          else
            -(Finsupp.single ((affHom g).perm q / 2 + 1) 1 - Finsupp.single ((affHom g).perm q / 2) 1)) +
            (affHom (conjProd RWord cs)).chain q) p).natAbs ≤
          (if p = (affHom g).perm q / 2 then 1 else 0) +
            (tailSum ((affHom (conjProd RWord cs)).chain q) p).natAbs := by
        intro p _
        rw [tailSum_add]
        have htri := Int.natAbs_add_le
          (tailSum (if pos then
            Finsupp.single ((affHom g).perm q / 2 + 1) 1 - Finsupp.single ((affHom g).perm q / 2) 1
          else
            -(Finsupp.single ((affHom g).perm q / 2 + 1) 1 - Finsupp.single ((affHom g).perm q / 2) 1)) p)
          (tailSum ((affHom (conjProd RWord cs)).chain q) p)
        refine le_trans htri (Nat.add_le_add_right ?_ _)
        cases pos
        · rw [if_neg Bool.false_ne_true, tailSum_neg, tailSum_unit, Int.natAbs_neg]
          split_ifs <;> decide
        · rw [if_pos rfl, tailSum_unit]
          split_ifs <;> decide
      calc
        ∑ p ∈ S, (tailSum _ p).natAbs
            ≤ ∑ p ∈ S, ((if p = (affHom g).perm q / 2 then 1 else 0) +
                (tailSum ((affHom (conjProd RWord cs)).chain q) p).natAbs) :=
              finset_sum_le_sum S _ _ hcell
        _ = (∑ p ∈ S, if p = (affHom g).perm q / 2 then 1 else 0) +
              (∑ p ∈ S, (tailSum ((affHom (conjProd RWord cs)).chain q) p).natAbs) :=
              Finset.sum_add_distrib
        _ ≤ 1 + cs.length := by
              refine Nat.add_le_add ?_ ih
              by_cases hmem : (affHom g).perm q / 2 ∈ S
              · simp [Finset.sum_ite_eq', hmem]
              · simp [Finset.sum_ite_eq', hmem]
        _ = ((g, pos) :: cs).length := by simp [Nat.add_comm]

private lemma affHom_xPow_perm (n : ℕ) (q : ℚ) :
    (affHom (xWord ^ n)).perm q = (q + ((2 ^ n : ℚ) - 1)) / (2 ^ n : ℚ) := by
  induction n generalizing q with
  | zero =>
      rw [pow_zero, affHom_one_perm]
      norm_num
  | succ n ih =>
      rw [pow_succ, affHom_mul_perm, ih, affHom_xWord]
      change permX ((q + ((2 ^ n : ℚ) - 1)) / (2 ^ n : ℚ)) = _
      rw [permX_apply]
      have hp : (2 ^ n : ℚ) ≠ 0 := by positivity
      field_simp
      ring

private lemma affHom_yPow_perm (n : ℕ) (q : ℚ) :
    (affHom (yWord ^ n)).perm q = (2 ^ n : ℚ) * q := by
  induction n generalizing q with
  | zero =>
      rw [pow_zero, affHom_one_perm]
      norm_num
  | succ n ih =>
      rw [pow_succ, affHom_mul_perm, ih, affHom_yWord]
      change permY ((2 ^ n : ℚ) * q) = _
      rw [permY_apply]
      ring

private lemma affHom_TWord_perm (n : ℕ) (q : ℚ) :
    (affHom (TWord n)).perm q = 2 * q + 2 * ((2 ^ n : ℚ) - 1) := by
  dsimp only [TWord]
  rw [affHom_mul_perm, affHom_xPow_perm, affHom_yPow_perm]
  have hp : (2 ^ n : ℚ) ≠ 0 := by positivity
  field_simp
  ring

private def qAnchor (n : ℕ) : ℚ := -2 * ((2 ^ n : ℚ) - 1)

private lemma affHom_TWord_anchor (n : ℕ) :
    (affHom (TWord n)).perm (qAnchor n) = qAnchor n := by
  rw [affHom_TWord_perm]
  dsimp only [qAnchor]
  ring

private lemma affHom_TWord_unique_fixed (n : ℕ) (q : ℚ)
    (hq : (affHom (TWord n)).perm q = q) : q = qAnchor n := by
  rw [affHom_TWord_perm] at hq
  dsimp only [qAnchor]
  linarith

private lemma affHom_xPow_chain (n : ℕ) (q : ℚ) :
    (affHom (xWord ^ n)).chain q =
      -∑ j ∈ Finset.range n,
        Finsupp.single ((q + ((2 ^ (j + 1) : ℚ) - 1)) / (2 ^ (j + 1) : ℚ)) 1 := by
  induction n with
  | zero =>
      rw [pow_zero, affHom_one_chain]
      simp
  | succ n ih =>
      rw [pow_succ, affHom_mul_chain, ih, affHom_xPow_perm, affHom_xWord, Finset.sum_range_succ]
      change -∑ j ∈ Finset.range n, _ + (-Finsupp.single (((q + ((2 ^ n : ℚ) - 1)) / (2 ^ n : ℚ) + 1) / 2) 1) = _
      have heq : ((q + ((2 ^ n : ℚ) - 1)) / (2 ^ n : ℚ) + 1) / 2 =
          (q + ((2 ^ (n + 1) : ℚ) - 1)) / (2 ^ (n + 1) : ℚ) := by
        have hp : (2 ^ n : ℚ) ≠ 0 := by positivity
        have hpow : (2 ^ (n + 1) : ℚ) = 2 * (2 ^ n : ℚ) := by rw [pow_succ']
        rw [hpow]
        field_simp
        ring
      rw [heq]
      abel

private lemma affHom_yPow_chain (n : ℕ) (q : ℚ) :
    (affHom (yWord ^ n)).chain q =
      ∑ k ∈ Finset.range n, Finsupp.single ((2 ^ k : ℚ) * q) 1 := by
  induction n with
  | zero =>
      rw [pow_zero, affHom_one_chain]
      simp
  | succ n ih =>
      rw [pow_succ, affHom_mul_chain, ih, affHom_yPow_perm, affHom_yWord, Finset.sum_range_succ]
      rfl

private def fracTerm (n j : ℕ) : ℚ →₀ ℤ :=
  Finsupp.single (-(2 ^ (n - 1 - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) 1 -
    Finsupp.single (1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) 1

private lemma sum_range_rev {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ k ∈ Finset.range n, f (n - 1 - k)) = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      have hshift : (∑ k ∈ Finset.range n, f (n + 1 - 1 - (k + 1))) =
          ∑ k ∈ Finset.range n, f (n - 1 - k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1; omega
      rw [hshift, ih, show n + 1 - 1 - 0 = n by omega, add_comm]

private lemma affHom_TWord_chain (n : ℕ) :
    (affHom (TWord n)).chain (qAnchor n) =
      Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 + ∑ j ∈ Finset.range n, fracTerm n j := by
  dsimp only [TWord]
  rw [affHom_mul_chain, affHom_xPow_chain, affHom_xPow_perm, affHom_yPow_chain, Finset.sum_range_succ]
  have hr₀ : (qAnchor n + ((2 ^ n : ℚ) - 1)) / (2 ^ n : ℚ) = -((2 ^ n : ℚ) - 1) / (2 ^ n : ℚ) := by
    dsimp only [qAnchor]
    ring
  rw [hr₀]
  have hlast : (2 ^ n : ℚ) * (-((2 ^ n : ℚ) - 1) / (2 ^ n : ℚ)) = -((2 ^ n : ℚ) - 1) := by
    have hp : (2 ^ n : ℚ) ≠ 0 := by positivity
    field_simp
  rw [hlast]
  have hreflect :
      (∑ k ∈ Finset.range n, Finsupp.single ((2 ^ k : ℚ) * (-((2 ^ n : ℚ) - 1) / (2 ^ n : ℚ))) (1 : ℤ)) =
        ∑ j ∈ Finset.range n,
          Finsupp.single (-(2 ^ (n - 1 - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) (1 : ℤ) := by
    rw [← sum_range_rev (fun j =>
      Finsupp.single (-(2 ^ (n - 1 - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) (1 : ℤ)) n]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hidx : n - 1 - (n - 1 - k) = k := by omega
    have hidx2 : (n - 1 - k) + 1 = n - k := by omega
    rw [hidx, hidx2]
    congr 1
    have hsplit : (2 ^ n : ℚ) = (2 ^ k : ℚ) * (2 ^ (n - k) : ℚ) := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega)]
    have hhalf : (2 : ℚ)⁻¹ ^ (n - k) = (2 ^ (n - k) : ℚ)⁻¹ := inv_pow 2 (n - k)
    have hp1 : (2 ^ k : ℚ) ≠ 0 := by positivity
    have hp2 : (2 ^ (n - k) : ℚ) ≠ 0 := by positivity
    rw [hsplit, hhalf]
    field_simp
    ring
  have hx :
      (∑ j ∈ Finset.range n,
        Finsupp.single ((qAnchor n + ((2 ^ (j + 1) : ℚ) - 1)) / (2 ^ (j + 1) : ℚ)) (1 : ℤ)) =
      ∑ j ∈ Finset.range n,
        Finsupp.single (1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) (1 : ℤ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    congr 1
    dsimp only [qAnchor]
    have hsplit : (2 ^ (n + 1) : ℚ) = (2 ^ (j + 1) : ℚ) * (2 ^ (n - j) : ℚ) := by
      rw [← pow_add, show (j + 1) + (n - j) = n + 1 by omega]
    have hp1 : (2 ^ (j + 1) : ℚ) ≠ 0 := by positivity
    have hpow2 : 2 * (2 ^ n : ℚ) = (2 ^ (n + 1) : ℚ) := by rw [pow_succ']
    have hhalf : (2 : ℚ)⁻¹ ^ (j + 1) = (2 ^ (j + 1) : ℚ)⁻¹ := inv_pow 2 (j + 1)
    calc
      (-2 * ((2 ^ n : ℚ) - 1) + ((2 ^ (j + 1) : ℚ) - 1)) / (2 ^ (j + 1) : ℚ)
          = (-2 ^ (n + 1) + (2 ^ (j + 1) : ℚ) + 1) / (2 ^ (j + 1) : ℚ) := by
            rw [← hpow2]; ring
      _ = (-(2 ^ (j + 1) : ℚ) * (2 ^ (n - j) : ℚ) + (2 ^ (j + 1) : ℚ) + 1) / (2 ^ (j + 1) : ℚ) := by
            rw [hsplit]; ring
      _ = 1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1) := by
            rw [hhalf]; field_simp; ring
  calc
    _ = -(∑ j ∈ Finset.range n, Finsupp.single (1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) 1) +
          ((∑ j ∈ Finset.range n, Finsupp.single (-(2 ^ (n - 1 - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) 1) +
            Finsupp.single (-((2 ^ n : ℚ) - 1)) 1) := by
          congr 1
          · exact congrArg Neg.neg hx
          · exact congrArg (· + Finsupp.single (-((2 ^ n : ℚ) - 1)) (1 : ℤ)) hreflect
    _ = Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 + ∑ j ∈ Finset.range n, fracTerm n j := by
          simp only [fracTerm, Finset.sum_sub_distrib]; abel

private lemma dyadic_half_pow_lt_one (j : ℕ) : (0 : ℚ) < (2 : ℚ)⁻¹ ^ (j + 1) ∧
    (2 : ℚ)⁻¹ ^ (j + 1) ≤ (2 : ℚ)⁻¹ := by
  constructor
  · positivity
  · induction j with
    | zero => simp
    | succ j ih =>
        rw [pow_succ]
        nlinarith

private lemma dyadic_ne_int (z w : ℤ) (j : ℕ) :
    (z : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1) ≠ (w : ℚ) := by
  intro heq
  rcases dyadic_half_pow_lt_one j with ⟨hpos, hle⟩
  have h1 : (0 : ℚ) < ((w - z : ℤ) : ℚ) := by push_cast; linarith
  have h2 : ((w - z : ℤ) : ℚ) < 1 := by push_cast; linarith
  have hi1 : (0 : ℤ) < w - z := by exact_mod_cast h1
  have hi2 : w - z < (1 : ℤ) := by exact_mod_cast h2
  omega

private lemma dyadic_half_pow_strictAnti {j₁ j₂ : ℕ} (hlt : j₁ < j₂) :
    (2 : ℚ)⁻¹ ^ (j₂ + 1) < (2 : ℚ)⁻¹ ^ (j₁ + 1) := by
  have h1 : (2 : ℚ) ^ (j₁ + 1) < (2 : ℚ) ^ (j₂ + 1) := by
    gcongr; norm_num
  have hp1 : (0 : ℚ) < (2 : ℚ) ^ (j₁ + 1) := by positivity
  have hp2 : (0 : ℚ) < (2 : ℚ) ^ (j₂ + 1) := by positivity
  rw [inv_pow, inv_pow]
  exact inv_strictAnti₀ hp1 h1

private lemma dyadic_coset_inj {z₁ z₂ : ℤ} {j₁ j₂ : ℕ}
    (heq : (z₁ : ℚ) + (2 : ℚ)⁻¹ ^ (j₁ + 1) = (z₂ : ℚ) + (2 : ℚ)⁻¹ ^ (j₂ + 1)) :
    j₁ = j₂ ∧ z₁ = z₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have ha := dyadic_half_pow_strictAnti hlt
      rcases dyadic_half_pow_lt_one j₁ with ⟨hpos1, hle1⟩
      rcases dyadic_half_pow_lt_one j₂ with ⟨hpos2, _⟩
      have hi1 : (-1 : ℚ) < ((z₁ - z₂ : ℤ) : ℚ) := by push_cast; linarith
      have hi2 : ((z₁ - z₂ : ℤ) : ℚ) < 0 := by push_cast; linarith
      have hz1 : (-1 : ℤ) < z₁ - z₂ := by exact_mod_cast hi1
      have hz2 : z₁ - z₂ < 0 := by exact_mod_cast hi2
      omega
    · have ha := dyadic_half_pow_strictAnti hlt
      rcases dyadic_half_pow_lt_one j₂ with ⟨hpos2, hle2⟩
      rcases dyadic_half_pow_lt_one j₁ with ⟨hpos1, _⟩
      have hi1 : (-1 : ℚ) < ((z₂ - z₁ : ℤ) : ℚ) := by push_cast; linarith
      have hi2 : ((z₂ - z₁ : ℤ) : ℚ) < 0 := by push_cast; linarith
      have hz1 : (-1 : ℤ) < z₂ - z₁ := by exact_mod_cast hi1
      have hz2 : z₂ - z₁ < 0 := by exact_mod_cast hi2
      omega
  subst hj
  refine ⟨rfl, ?_⟩
  have : (z₁ : ℚ) = (z₂ : ℚ) := by linarith
  exact_mod_cast this

private lemma tailSum_fracTerm (n j : ℕ) (hj : j < n) (p : ℚ) :
    tailSum (fracTerm n j) p =
      if ∃ t : ℕ, t < 2 ^ (n - 1 - j) - 1 ∧
        p = (1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) + (t : ℚ) then -1 else 0 := by
  have hrewrite : -(2 ^ (n - 1 - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1) =
      (1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) + ((2 ^ (n - 1 - j) - 1 : ℕ) : ℚ) := by
    have hp : 1 ≤ 2 ^ (n - 1 - j) := Nat.one_le_pow _ 2 (by decide)
    have hsub : ((2 ^ (n - 1 - j) - 1 : ℕ) : ℚ) = (2 ^ (n - 1 - j) : ℚ) - 1 := by
      push_cast [Nat.cast_sub hp]; rfl
    have hpow : (2 ^ (n - j) : ℚ) = 2 * (2 ^ (n - 1 - j) : ℚ) := by
      rw [← pow_succ', show n - 1 - j + 1 = n - j by omega]
    rw [hsub, hpow]
    ring
  dsimp only [fracTerm]
  rw [hrewrite, tailSum_interval]

private noncomputable def sInt (n m : ℕ) : Finset ℚ :=
  (Finset.range (2 ^ n - 2 ^ m)).image (fun t : ℕ => -((2 ^ n : ℚ) - 1) + (t : ℚ))

private noncomputable def fracBranch (n j : ℕ) : Finset ℚ :=
  (Finset.range (2 ^ (n - 1 - j) - 1)).image
    (fun t : ℕ => (1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) + (t : ℚ))

private noncomputable def fracSet (n : ℕ) : Finset ℚ :=
  (Finset.range n).biUnion (fracBranch n)

private lemma mem_sInt {n m : ℕ} {p : ℚ} :
    p ∈ sInt n m ↔ ∃ t : ℕ, t < 2 ^ n - 2 ^ m ∧ p = -((2 ^ n : ℚ) - 1) + (t : ℚ) := by
  simp [sInt, eq_comm]

private lemma mem_fracBranch {n j : ℕ} {p : ℚ} :
    p ∈ fracBranch n j ↔ ∃ t : ℕ, t < 2 ^ (n - 1 - j) - 1 ∧
      p = (1 - (2 ^ (n - j) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) + (t : ℚ) := by
  simp [fracBranch, eq_comm]

private lemma mem_fracSet {n : ℕ} {p : ℚ} :
    p ∈ fracSet n ↔ ∃ j : ℕ, j < n ∧ p ∈ fracBranch n j := by
  simp [fracSet]

private lemma mem_fracBranch_form {n j : ℕ} {p : ℚ} (hp : p ∈ fracBranch n j) :
    ∃ z : ℤ, p = (z : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1) := by
  rw [mem_fracBranch] at hp
  rcases hp with ⟨t, _, rfl⟩
  refine ⟨1 - (2 : ℤ) ^ (n - j) + (t : ℤ), ?_⟩
  push_cast
  ring

private lemma mem_sInt_form {n m : ℕ} {p : ℚ} (hp : p ∈ sInt n m) :
    ∃ z : ℤ, p = (z : ℚ) := by
  rw [mem_sInt] at hp
  rcases hp with ⟨t, _, rfl⟩
  refine ⟨-((2 : ℤ) ^ n - 1) + (t : ℤ), ?_⟩
  push_cast
  ring

private lemma sInt_card (n m : ℕ) : (sInt n m).card = 2 ^ n - 2 ^ m := by
  dsimp only [sInt]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have : (a : ℚ) = (b : ℚ) := by linarith
    exact_mod_cast this

private lemma fracBranch_card (n j : ℕ) :
    (fracBranch n j).card = 2 ^ (n - 1 - j) - 1 := by
  dsimp only [fracBranch]
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have : (a : ℚ) = (b : ℚ) := by linarith
    exact_mod_cast this

private lemma sum_pow_two_sub_one (n : ℕ) :
    (∑ j ∈ Finset.range n, (2 ^ (n - 1 - j) - 1)) = 2 ^ n - 1 - n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ']
      have hshift : (∑ k ∈ Finset.range n, (2 ^ (n + 1 - 1 - (k + 1)) - 1)) =
          ∑ k ∈ Finset.range n, (2 ^ (n - 1 - k) - 1) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 2; omega
      rw [hshift, ih]
      have h0 : n + 1 - 1 - 0 = n := by omega
      rw [h0]
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hsub : n ≤ 2 ^ n - 1 := one_le_pow_two_sub n
      omega

private lemma fracSet_card (n : ℕ) : (fracSet n).card = 2 ^ n - 1 - n := by
  dsimp only [fracSet]
  rw [Finset.card_biUnion]
  · simp_rw [fracBranch_card]
    exact sum_pow_two_sub_one n
  · intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases mem_fracBranch_form hp₁ with ⟨z₁, rfl⟩
    rcases mem_fracBranch_form hp₂ with ⟨z₂, heq⟩
    exact hne (dyadic_coset_inj heq).1

private lemma disjoint_sInt_fracSet (n m k : ℕ) : Disjoint (sInt n m) (fracSet k) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases mem_sInt_form hp₁ with ⟨w, rfl⟩
  rw [mem_fracSet] at hp₂
  rcases hp₂ with ⟨j, _, hbr⟩
  rcases mem_fracBranch_form hbr with ⟨z, heq⟩
  exact dyadic_ne_int z w j heq.symm

private lemma disjoint_fracSet_lt {n m : ℕ} (hmn : m < n) : Disjoint (fracSet n) (fracSet m) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [mem_fracSet] at hp₁ hp₂
  rcases hp₁ with ⟨j₁, hj₁, hbr₁⟩
  rcases hp₂ with ⟨j₂, hj₂, hbr₂⟩
  rcases mem_fracBranch_form hbr₁ with ⟨z₁, hz₁⟩
  rcases mem_fracBranch_form hbr₂ with ⟨z₂, hz₂⟩
  have hj : j₁ = j₂ := (dyadic_coset_inj (hz₁.symm.trans hz₂)).1
  subst hj
  rw [mem_fracBranch] at hbr₁ hbr₂
  rcases hbr₁ with ⟨t₁, ht₁, hp₁⟩
  rcases hbr₂ with ⟨t₂, ht₂, hp₂⟩
  have h1 : (1 - (2 ^ (n - j₁) : ℚ) + (t₁ : ℚ)) = (1 - (2 ^ (m - j₁) : ℚ) + (t₂ : ℚ)) := by
    linarith
  have hlt1 : t₁ + 1 ≤ 2 ^ (n - 1 - j₁) := by omega
  have hle2 : 2 ^ (m - j₁) ≤ 2 ^ (n - 1 - j₁) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : (2 ^ (n - j₁) : ℚ) = 2 * (2 ^ (n - 1 - j₁) : ℚ) := by
    rw [← pow_succ', show n - 1 - j₁ + 1 = n - j₁ by omega]
  have hq1 : (t₁ : ℚ) + 1 ≤ (2 ^ (n - 1 - j₁) : ℚ) := by exact_mod_cast hlt1
  have hq2 : (2 ^ (m - j₁) : ℚ) ≤ (2 ^ (n - 1 - j₁) : ℚ) := by exact_mod_cast hle2
  have hq3 : (0 : ℚ) ≤ (t₂ : ℚ) := by positivity
  linarith

private lemma tailSum_fracSum_mem {k : ℕ} {p : ℚ} (hp : p ∈ fracSet k) :
    tailSum (∑ j ∈ Finset.range k, fracTerm k j) p = -1 := by
  rw [tailSum_finset_sum]
  rw [mem_fracSet] at hp
  rcases hp with ⟨j₀, hj₀, hbr₀⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [tailSum_fracTerm k j₀ hj₀ p, ← mem_fracBranch]
    rw [if_pos hbr₀]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    simp only [tailSum_fracTerm k j hj p, ← mem_fracBranch]
    rw [if_neg]
    intro hbr
    rcases mem_fracBranch_form hbr₀ with ⟨z₁, hz₁⟩
    rcases mem_fracBranch_form hbr with ⟨z₂, hz₂⟩
    exact hne (dyadic_coset_inj (hz₂.symm.trans hz₁)).1
  · intro hmem
    exfalso
    exact hmem (Finset.mem_range.mpr hj₀)

private lemma tailSum_fracSum_not_mem {k : ℕ} {p : ℚ} (hp : p ∉ fracSet k) :
    tailSum (∑ j ∈ Finset.range k, fracTerm k j) p = 0 := by
  rw [tailSum_finset_sum]
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  simp only [tailSum_fracTerm k j hj p, ← mem_fracBranch]
  rw [if_neg]
  intro hbr
  exact hp (mem_fracSet.mpr ⟨j, hj, hbr⟩)

private lemma tailSum_intDiff_sInt {n m : ℕ} (hmn : m ≤ n) {p : ℚ} (hp : p ∈ sInt n m) :
    tailSum (Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 - Finsupp.single (-((2 ^ m : ℚ) - 1)) 1) p = 1 := by
  have hle : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hmn
  have hrew : -((2 ^ m : ℚ) - 1) = -((2 ^ n : ℚ) - 1) + ((2 ^ n - 2 ^ m : ℕ) : ℚ) := by
    have hsub : ((2 ^ n - 2 ^ m : ℕ) : ℚ) = (2 ^ n : ℚ) - (2 ^ m : ℚ) := by
      push_cast [Nat.cast_sub hle]; rfl
    linarith
  have hneg : Finsupp.single (-((2 ^ n : ℚ) - 1)) (1 : ℤ) - Finsupp.single (-((2 ^ m : ℚ) - 1)) 1 =
      -(Finsupp.single (-((2 ^ n : ℚ) - 1) + ((2 ^ n - 2 ^ m : ℕ) : ℚ)) 1 -
        Finsupp.single (-((2 ^ n : ℚ) - 1)) 1) := by
    rw [hrew]; abel
  rw [hneg, tailSum_neg, tailSum_interval]
  rw [mem_sInt] at hp
  rw [if_pos hp]
  ring

private lemma tailSum_intDiff_nonInt (a b : ℚ) (z_a z_b : ℤ) (ha : a = (z_a : ℚ)) (hb : b = (z_b : ℚ))
    {p : ℚ} (z_p : ℤ) (j : ℕ) (hp : p = (z_p : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1)) :
    tailSum (Finsupp.single a 1 - Finsupp.single b 1) p = 0 := by
  rw [tailSum_sub, tailSum_single, tailSum_single]
  have h1 : ¬∃ k : ℕ, 1 ≤ k ∧ a = p + (k : ℚ) := by
    rintro ⟨k, _, heq⟩
    have heq' : ((z_p + (k : ℤ) : ℤ) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1) = (z_a : ℚ) := by
      push_cast; linarith
    exact dyadic_ne_int (z_p + k) z_a j heq'
  have h2 : ¬∃ k : ℕ, 1 ≤ k ∧ b = p + (k : ℚ) := by
    rintro ⟨k, _, heq⟩
    have heq' : ((z_p + (k : ℤ) : ℤ) : ℚ) + (2 : ℚ)⁻¹ ^ (j + 1) = (z_b : ℚ) := by
      push_cast; linarith
    exact dyadic_ne_int (z_p + k) z_b j heq'
  rw [if_neg h1, if_neg h2]
  ring

theorem annular_lower_bound_free (n m : ℕ) (hmn : m < n)
    (h : FreeGroup (Fin 2)) (cs : List (FreeGroup (Fin 2) × Bool))
    (heq : (h * TWord n * h⁻¹) * (TWord m)⁻¹ = conjProd RWord cs) :
    2 ^ (n + 1) - 2 - n - m ≤ cs.length := by
  have hrel : (h * TWord n * h⁻¹) = conjProd RWord cs * TWord m :=
    eq_mul_of_mul_inv_eq heq
  have hperm_eq : (affHom (h * TWord n * h⁻¹)).perm = (affHom (TWord m)).perm := by
    rw [hrel]
    ext q
    rw [affHom_mul_perm, affHom_conjProd_perm]
    rfl
  let q₀ := (affHom h).perm.symm (qAnchor n)
  have hq₀ : (affHom h).perm q₀ = qAnchor n := by simp [q₀]
  have hfixL : (affHom (h * TWord n * h⁻¹)).perm q₀ = q₀ :=
    affHom_conj_fixed_perm h (TWord n) (qAnchor n) q₀ (affHom_TWord_anchor n) hq₀
  have hfixR : (affHom (TWord m)).perm q₀ = q₀ := by
    rw [← hperm_eq]; exact hfixL
  have hq₀_eq : q₀ = qAnchor m := affHom_TWord_unique_fixed m q₀ hfixR
  have hchainL : (affHom (h * TWord n * h⁻¹)).chain q₀ = (affHom (TWord n)).chain (qAnchor n) :=
    affHom_conj_fixed_chain h (TWord n) (qAnchor n) q₀ (affHom_TWord_anchor n) hq₀
  have hchainR : (affHom (conjProd RWord cs * TWord m)).chain q₀ =
      (affHom (conjProd RWord cs)).chain q₀ + (affHom (TWord m)).chain (qAnchor m) := by
    rw [affHom_mul_chain, affHom_conjProd_perm]
    simp [hq₀_eq]
  have hchain_diff : (affHom (conjProd RWord cs)).chain q₀ =
      (affHom (TWord n)).chain (qAnchor n) - (affHom (TWord m)).chain (qAnchor m) := by
    have h1 : (affHom (h * TWord n * h⁻¹)).chain q₀ = (affHom (conjProd RWord cs * TWord m)).chain q₀ := by
      rw [hrel]
    rw [hchainL, hchainR] at h1
    exact eq_sub_of_add_eq h1.symm
  let S : Finset ℚ := sInt n m ∪ fracSet n ∪ fracSet m
  have hd1 : Disjoint (sInt n m) (fracSet n) := disjoint_sInt_fracSet n m n
  have hd2 : Disjoint (sInt n m ∪ fracSet n) (fracSet m) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_sInt_fracSet n m m, disjoint_fracSet_lt hmn⟩
  have hcard : S.card = 2 ^ (n + 1) - 2 - n - m := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      sInt_card, fracSet_card, fracSet_card]
    have hp_m : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (le_of_lt hmn)
    have hsub_n : n ≤ 2 ^ n - 1 := one_le_pow_two_sub n
    have hsub_m : m ≤ 2 ^ m - 1 := one_le_pow_two_sub m
    have hpow_n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have hpow_m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    omega
  have hval : ∀ p ∈ S,
      (tailSum ((affHom (TWord n)).chain (qAnchor n) - (affHom (TWord m)).chain (qAnchor m)) p).natAbs = 1 := by
    intro p hp
    rw [affHom_TWord_chain n, affHom_TWord_chain m]
    have hsplit : (Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 + ∑ j ∈ Finset.range n, fracTerm n j) -
        (Finsupp.single (-((2 ^ m : ℚ) - 1)) 1 + ∑ j ∈ Finset.range m, fracTerm m j) =
        (Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 - Finsupp.single (-((2 ^ m : ℚ) - 1)) 1) +
        (∑ j ∈ Finset.range n, fracTerm n j - ∑ j ∈ Finset.range m, fracTerm m j) := by abel
    rw [hsplit, tailSum_add, tailSum_sub (∑ j ∈ Finset.range n, fracTerm n j)]
    dsimp only [S] at hp
    rcases Finset.mem_union.mp hp with hp1 | hpm
    · rcases Finset.mem_union.mp hp1 with hpi | hpn
      · have hti := tailSum_intDiff_sInt (le_of_lt hmn) hpi
        have htn := tailSum_fracSum_not_mem (Finset.disjoint_left.mp (disjoint_sInt_fracSet n m n) hpi)
        have htm := tailSum_fracSum_not_mem (Finset.disjoint_left.mp (disjoint_sInt_fracSet n m m) hpi)
        rw [hti, htn, htm]
        decide
      · rw [mem_fracSet] at hpn
        rcases hpn with ⟨j, hj, hbr⟩
        rcases mem_fracBranch_form hbr with ⟨zp, hzp⟩
        have hti := tailSum_intDiff_nonInt (-((2 ^ n : ℚ) - 1)) (-((2 ^ m : ℚ) - 1))
          (-((2 : ℤ) ^ n - 1)) (-((2 : ℤ) ^ m - 1)) (by push_cast; ring) (by push_cast; ring) zp j hzp
        have hpn' : p ∈ fracSet n := mem_fracSet.mpr ⟨j, hj, hbr⟩
        have htn := tailSum_fracSum_mem hpn'
        have htm := tailSum_fracSum_not_mem (Finset.disjoint_left.mp (disjoint_fracSet_lt hmn) hpn')
        rw [hti, htn, htm]
        decide
    · rw [mem_fracSet] at hpm
      rcases hpm with ⟨j, hj, hbr⟩
      rcases mem_fracBranch_form hbr with ⟨zp, hzp⟩
      have hti := tailSum_intDiff_nonInt (-((2 ^ n : ℚ) - 1)) (-((2 ^ m : ℚ) - 1))
        (-((2 : ℤ) ^ n - 1)) (-((2 : ℤ) ^ m - 1)) (by push_cast; ring) (by push_cast; ring) zp j hzp
      have hpm' : p ∈ fracSet m := mem_fracSet.mpr ⟨j, hj, hbr⟩
      have htn := tailSum_fracSum_not_mem (Finset.disjoint_right.mp (disjoint_fracSet_lt hmn) hpm')
      have htm := tailSum_fracSum_mem hpm'
      rw [hti, htn, htm]
      decide
  have hsum : (∑ p ∈ S,
      (tailSum ((affHom (conjProd RWord cs)).chain q₀) p).natAbs) = S.card := by
    rw [hchain_diff]
    calc
      ∑ p ∈ S, (tailSum ((affHom (TWord n)).chain (qAnchor n) - (affHom (TWord m)).chain (qAnchor m)) p).natAbs
          = ∑ _p ∈ S, 1 := Finset.sum_congr rfl hval
      _ = S.card := by simp
  calc
    2 ^ (n + 1) - 2 - n - m = S.card := hcard.symm
    _ = ∑ p ∈ S, (tailSum ((affHom (conjProd RWord cs)).chain q₀) p).natAbs := hsum.symm
    _ ≤ cs.length := tailSum_conjProd_bound cs q₀ S

theorem annular_lower_bound_xinv_free (n : ℕ)
    (h : FreeGroup (Fin 2)) (cs : List (FreeGroup (Fin 2) × Bool))
    (heq : (h * TWord n * h⁻¹) * (xWord⁻¹)⁻¹ = conjProd RWord cs) :
    2 ^ (n + 1) - 1 - n ≤ cs.length := by
  have hrel : (h * TWord n * h⁻¹) = conjProd RWord cs * xWord⁻¹ :=
    eq_mul_of_mul_inv_eq heq
  have hxinv_perm : ∀ q : ℚ, (affHom xWord⁻¹).perm q = 2 * q - 1 := by
    intro q
    rw [affHom_inv_perm, affHom_xWord]
    exact permX_symm_apply q
  have hxinv_chain : (affHom xWord⁻¹).chain 1 = Finsupp.single 1 1 := by
    rw [affHom_inv_chain, affHom_xWord]
    change -genX.chain (permX.symm 1) = Finsupp.single 1 1
    dsimp only [genX]
    rw [permX_symm_apply]
    norm_num
  have hperm_eq : (affHom (h * TWord n * h⁻¹)).perm = (affHom xWord⁻¹).perm := by
    rw [hrel]
    ext q
    rw [affHom_mul_perm, affHom_conjProd_perm]
    rfl
  let q₀ := (affHom h).perm.symm (qAnchor n)
  have hq₀ : (affHom h).perm q₀ = qAnchor n := by simp [q₀]
  have hfixL : (affHom (h * TWord n * h⁻¹)).perm q₀ = q₀ :=
    affHom_conj_fixed_perm h (TWord n) (qAnchor n) q₀ (affHom_TWord_anchor n) hq₀
  have hfixR : (affHom xWord⁻¹).perm q₀ = q₀ := by
    rw [← hperm_eq]; exact hfixL
  have hq₀_eq : q₀ = 1 := by
    rw [hxinv_perm] at hfixR
    linarith
  have hchainL : (affHom (h * TWord n * h⁻¹)).chain q₀ = (affHom (TWord n)).chain (qAnchor n) :=
    affHom_conj_fixed_chain h (TWord n) (qAnchor n) q₀ (affHom_TWord_anchor n) hq₀
  have hchainR : (affHom (conjProd RWord cs * xWord⁻¹)).chain q₀ =
      (affHom (conjProd RWord cs)).chain q₀ + (affHom xWord⁻¹).chain 1 := by
    rw [affHom_mul_chain, affHom_conjProd_perm]
    simp [hq₀_eq]
  have hchain_diff : (affHom (conjProd RWord cs)).chain q₀ =
      (affHom (TWord n)).chain (qAnchor n) - Finsupp.single 1 1 := by
    have h1 : (affHom (h * TWord n * h⁻¹)).chain q₀ = (affHom (conjProd RWord cs * xWord⁻¹)).chain q₀ := by
      rw [hrel]
    rw [hchainL, hchainR, hxinv_chain] at h1
    exact eq_sub_of_add_eq h1.symm
  let sIntX : Finset ℚ := (Finset.range (2 ^ n)).image (fun t : ℕ => -((2 ^ n : ℚ) - 1) + (t : ℚ))
  have hsIntX_mem : ∀ {p : ℚ}, p ∈ sIntX ↔ ∃ t : ℕ, t < 2 ^ n ∧ p = -((2 ^ n : ℚ) - 1) + (t : ℚ) := by
    intro p; simp [sIntX, eq_comm]
  have hsIntX_card : sIntX.card = 2 ^ n := by
    dsimp only [sIntX]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have hq : (a : ℚ) = (b : ℚ) := by linarith
      exact Nat.cast_injective hq
  have hdisj : Disjoint sIntX (fracSet n) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [hsIntX_mem] at hp₁
    rcases hp₁ with ⟨t, _, rfl⟩
    rw [mem_fracSet] at hp₂
    rcases hp₂ with ⟨j, _, hbr⟩
    rcases mem_fracBranch_form hbr with ⟨z, hz⟩
    exact dyadic_ne_int z (-((2 : ℤ) ^ n - 1) + t) j (by push_cast at hz ⊢; linarith)
  let S : Finset ℚ := sIntX ∪ fracSet n
  have hcard : S.card = 2 ^ (n + 1) - 1 - n := by
    dsimp only [S]
    rw [Finset.card_union_of_disjoint hdisj, hsIntX_card, fracSet_card]
    have hsub_n : n ≤ 2 ^ n - 1 := one_le_pow_two_sub n
    have hpow_n : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega
  have hval : ∀ p ∈ S,
      (tailSum ((affHom (TWord n)).chain (qAnchor n) - Finsupp.single 1 1) p).natAbs = 1 := by
    intro p hp
    rw [affHom_TWord_chain n]
    have hsplit : (Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 + ∑ j ∈ Finset.range n, fracTerm n j) -
        Finsupp.single 1 1 =
        (Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 - Finsupp.single 1 1) +
        ∑ j ∈ Finset.range n, fracTerm n j := by abel
    rw [hsplit, tailSum_add]
    dsimp only [S] at hp
    rcases Finset.mem_union.mp hp with hpi | hpn
    · have hrew : (1 : ℚ) = -((2 ^ n : ℚ) - 1) + ((2 ^ n : ℕ) : ℚ) := by push_cast; ring
      have hneg : Finsupp.single (-((2 ^ n : ℚ) - 1)) (1 : ℤ) - Finsupp.single 1 1 =
          -(Finsupp.single (-((2 ^ n : ℚ) - 1) + ((2 ^ n : ℕ) : ℚ)) 1 -
            Finsupp.single (-((2 ^ n : ℚ) - 1)) 1) := by
        rw [← hrew]; abel
      have hti : tailSum (Finsupp.single (-((2 ^ n : ℚ) - 1)) 1 - Finsupp.single 1 1) p = 1 := by
        rw [hneg, tailSum_neg, tailSum_interval]
        rw [hsIntX_mem] at hpi
        rw [if_pos hpi]; ring
      have htn := tailSum_fracSum_not_mem (Finset.disjoint_left.mp hdisj hpi)
      rw [hti, htn]; decide
    · rw [mem_fracSet] at hpn
      rcases hpn with ⟨j, hj, hbr⟩
      rcases mem_fracBranch_form hbr with ⟨zp, hzp⟩
      have hti := tailSum_intDiff_nonInt (-((2 ^ n : ℚ) - 1)) 1 (-((2 : ℤ) ^ n - 1)) 1
        (by push_cast; ring) (by norm_num) zp j hzp
      have htn := tailSum_fracSum_mem (mem_fracSet.mpr ⟨j, hj, hbr⟩)
      rw [hti, htn]; decide
  have hsum : (∑ p ∈ S,
      (tailSum ((affHom (conjProd RWord cs)).chain q₀) p).natAbs) = S.card := by
    rw [hchain_diff]
    calc
      ∑ p ∈ S, (tailSum ((affHom (TWord n)).chain (qAnchor n) - Finsupp.single 1 1) p).natAbs
          = ∑ _p ∈ S, 1 := Finset.sum_congr rfl hval
      _ = S.card := by simp
  calc
    2 ^ (n + 1) - 1 - n = S.card := hcard.symm
    _ = ∑ p ∈ S, (tailSum ((affHom (conjProd RWord cs)).chain q₀) p).natAbs := hsum.symm
    _ ≤ cs.length := tailSum_conjProd_bound cs q₀ S

theorem annular_exact_area (n m : ℕ) (hmn : m < n) :
    (∃ (h : FreeGroup (Fin 2)) (cs : List (FreeGroup (Fin 2) × Bool)),
      cs.length = 2 ^ (n + 1) - 2 - n - m ∧
      (h * TWord n * h⁻¹) * (TWord m)⁻¹ = conjProd RWord cs) ∧
    (∀ (h : FreeGroup (Fin 2)) (cs : List (FreeGroup (Fin 2) × Bool)),
      (h * TWord n * h⁻¹) * (TWord m)⁻¹ = conjProd RWord cs →
      2 ^ (n + 1) - 2 - n - m ≤ cs.length) :=
  ⟨annular_upper_bound_free n m (le_of_lt hmn), annular_lower_bound_free n m hmn⟩

end -- end noncomputable section

end LowerBound

section DiskBounds

private def xExp : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else 1

private def yExp : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = 1 then Multiplicative.ofAdd 1 else 1

private def ex (w : FreeGroup (Fin 2)) : ℤ := (xExp w).toAdd
private def ey (w : FreeGroup (Fin 2)) : ℤ := (yExp w).toAdd

private lemma ex_mul (a b : FreeGroup (Fin 2)) : ex (a * b) = ex a + ex b := by
  dsimp only [ex]; rw [map_mul, toAdd_mul]

private lemma ex_inv (a : FreeGroup (Fin 2)) : ex a⁻¹ = -ex a := by
  dsimp only [ex]; rw [map_inv, toAdd_inv]

private lemma ex_conj (g a : FreeGroup (Fin 2)) : ex (g * a * g⁻¹) = ex a := by
  rw [ex_mul, ex_mul, ex_inv]; ring

private lemma ey_mul (a b : FreeGroup (Fin 2)) : ey (a * b) = ey a + ey b := by
  dsimp only [ey]; rw [map_mul, toAdd_mul]

private lemma ey_inv (a : FreeGroup (Fin 2)) : ey a⁻¹ = -ey a := by
  dsimp only [ey]; rw [map_inv, toAdd_inv]

private lemma ey_conj (g a : FreeGroup (Fin 2)) : ey (g * a * g⁻¹) = ey a := by
  rw [ey_mul, ey_mul, ey_inv]; ring

private lemma ex_xWord : ex xWord = 1 := by simp [ex, xExp, xWord]
private lemma ex_yWord : ex yWord = 0 := by simp [ex, xExp, yWord]
private lemma ey_xWord : ey xWord = 0 := by simp [ey, yExp, xWord]
private lemma ey_yWord : ey yWord = 1 := by simp [ey, yExp, yWord]

private lemma ex_RWord : ex RWord = -1 := by
  simp only [RWord, ex_mul, ex_inv, ex_xWord, ex_yWord]; ring

private lemma ey_RWord : ey RWord = -1 := by
  simp only [RWord, ey_mul, ey_inv, ey_xWord, ey_yWord]; ring

private lemma ex_TWord (n : ℕ) : ex (TWord n) = n := by
  dsimp only [TWord, ex]
  rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
  have hx : (xExp xWord).toAdd = 1 := ex_xWord
  have hy : (xExp yWord).toAdd = 0 := ex_yWord
  rw [hx, hy]; ring

private lemma ey_TWord (n : ℕ) : ey (TWord n) = n + 1 := by
  dsimp only [TWord, ey]
  rw [map_mul, map_pow, map_pow, toAdd_mul, toAdd_pow, toAdd_pow]
  have hx : (yExp xWord).toAdd = 0 := ey_xWord
  have hy : (yExp yWord).toAdd = 1 := ey_yWord
  rw [hx, hy]; ring

private def netR {α : Type*} : List (α × Bool × Bool) → ℤ
  | [] => 0
  | (_, pos, isR) :: rest => (if isR then (if pos then 1 else -1) else 0) + netR rest

private def netT {α : Type*} : List (α × Bool × Bool) → ℤ
  | [] => 0
  | (_, pos, isR) :: rest => (if isR then 0 else (if pos then 1 else -1)) + netT rest

private lemma mixedProd_len_split {α : Type*} (cs : List (α × Bool × Bool)) :
    cs.length = countR cs + countT cs := by
  induction cs with
  | nil => simp [countR, countT]
  | cons c cs ih =>
      rcases c with ⟨g, pos, isR⟩
      cases isR <;> simp [countR, countT, ih] <;> omega

private lemma netR_le_countR {α : Type*} (cs : List (α × Bool × Bool)) :
    Int.natAbs (netR cs) ≤ countR cs := by
  induction cs with
  | nil => simp [netR, countR]
  | cons c cs ih =>
      rcases c with ⟨g, pos, isR⟩
      cases isR <;> cases pos <;> simp [netR, countR]
      · exact ih
      · exact ih
      · exact le_trans (Int.natAbs_add_le _ _) (by omega)
      · exact le_trans (Int.natAbs_add_le _ _) (by omega)

private lemma netT_le_countT {α : Type*} (cs : List (α × Bool × Bool)) :
    Int.natAbs (netT cs) ≤ countT cs := by
  induction cs with
  | nil => simp [netT, countT]
  | cons c cs ih =>
      rcases c with ⟨g, pos, isR⟩
      cases isR <;> cases pos <;> simp [netT, countT]
      · exact le_trans (Int.natAbs_add_le _ _) (by omega)
      · exact le_trans (Int.natAbs_add_le _ _) (by omega)
      · exact ih
      · exact ih

private lemma netT_parity {α : Type*} (cs : List (α × Bool × Bool)) :
    ((countT cs : ℤ) - netT cs) % 2 = 0 := by
  induction cs with
  | nil => simp [netT, countT]
  | cons c cs ih =>
      rcases c with ⟨g, pos, isR⟩
      cases isR <;> cases pos <;> simp [netT, countT] <;> omega

private lemma ex_mixedProd (n : ℕ) (cs : List (FreeGroup (Fin 2) × Bool × Bool)) :
    ex (mixedProd RWord (TWord n) cs) = -netR cs + (n : ℤ) * netT cs := by
  induction cs with
  | nil => simp [mixedProd, netR, netT, ex]
  | cons c cs ih =>
      rcases c with ⟨g, pos, isR⟩
      simp only [mixedProd, ex_mul, ex_inv, ih]
      cases isR <;> cases pos
      · simp [netR, netT, ex_inv, ex_TWord]; ring
      · simp [netR, netT, ex_TWord]; ring
      · simp [netR, netT, ex_inv, ex_RWord]; ring
      · simp [netR, netT, ex_RWord]; ring

private lemma ey_mixedProd (n : ℕ) (cs : List (FreeGroup (Fin 2) × Bool × Bool)) :
    ey (mixedProd RWord (TWord n) cs) = -netR cs + ((n : ℤ) + 1) * netT cs := by
  induction cs with
  | nil => simp [mixedProd, netR, netT, ey]
  | cons c cs ih =>
      rcases c with ⟨g, pos, isR⟩
      simp only [mixedProd, ey_mul, ey_inv, ih]
      cases isR <;> cases pos
      · simp [netR, netT, ey_inv, ey_TWord]; ring
      · simp [netR, netT, ey_TWord]; ring
      · simp [netR, netT, ey_inv, ey_RWord]; ring
      · simp [netR, netT, ey_RWord]; ring

private lemma mixedProd_all_R {G : Type*} [Group G] (r t : G)
    (ds : List (G × Bool × Bool)) (hT : countT ds = 0) :
    ∃ cs₂ : List (G × Bool), cs₂.length = countR ds ∧
      mixedProd r t ds = conjProd r cs₂ ∧ netT ds = 0 := by
  induction ds with
  | nil => exact ⟨[], rfl, by simp [mixedProd, conjProd, netT]⟩
  | cons d ds ih =>
      rcases d with ⟨gd, pd, rd⟩
      cases rd
      · simp [countT] at hT
      · simp only [countT, ↓reduceIte, zero_add] at hT
        rcases ih hT with ⟨cs₂, hl, hm, hn⟩
        refine ⟨(gd, pd) :: cs₂, ?_, ?_, ?_⟩
        · simp [countR, hl]; omega
        · simp [mixedProd, conjProd, hm]
        · simp [netT, hn]

private lemma extract_single_T {G : Type*} [Group G] (r t : G)
    (cs : List (G × Bool × Bool)) (hT : countT cs = 1) :
    ∃ (g : G) (pos : Bool) (cs₁ cs₂ : List (G × Bool)),
      cs₁.length + cs₂.length = countR cs ∧
      mixedProd r t cs = conjProd r cs₁ * (g * (if pos then t else t⁻¹) * g⁻¹) * conjProd r cs₂ ∧
      netT cs = (if pos then 1 else -1) := by
  induction cs with
  | nil => simp [countT] at hT
  | cons c cs ih =>
      rcases c with ⟨g, pos, isR⟩
      cases isR
      · simp only [countT, Bool.false_eq_true, ↓reduceIte] at hT
        have hcs0 : countT cs = 0 := by omega
        rcases mixedProd_all_R r t cs hcs0 with ⟨cs₂, hl₂, hm₂, hn₂⟩
        refine ⟨g, pos, [], cs₂, ?_, ?_, ?_⟩
        · simp only [List.length_nil, zero_add, hl₂, countR, Bool.false_eq_true, ↓reduceIte]
        · simp [mixedProd, conjProd, hm₂, mul_assoc]
        · simp [netT, hn₂]
      · simp only [countT, ↓reduceIte, zero_add] at hT
        rcases ih hT with ⟨g', pos', cs₁, cs₂, hl, hm, hn⟩
        refine ⟨g', pos', (g, pos) :: cs₁, cs₂, ?_, ?_, ?_⟩
        · rw [List.length_cons, countR]; simp only [↓reduceIte]; omega
        · simp [mixedProd, conjProd, hm, mul_assoc]
        · simp [netT, hn]

private lemma exp_bound_for_disk (n : ℕ) (hn : 2 ≤ n) :
    n + 2 ≤ 2 ^ (n + 1) - 2 - n := by
  induction n with
  | zero => omega
  | succ n ih =>
      rcases eq_or_lt_of_le hn with h2 | hgt
      · rw [← h2]; decide
      · have ih' := ih (by omega)
        have hrew : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ']
        omega

theorem disk_lower_bound_y (n : ℕ) (hn : 2 ≤ n)
    (h : FreeGroup (Fin 2)) (cs : List (FreeGroup (Fin 2) × Bool × Bool))
    (heq : h * yWord * h⁻¹ = mixedProd RWord (TWord n) cs) :
    n + 3 ≤ cs.length := by
  have hex : ex (mixedProd RWord (TWord n) cs) = 0 := by
    rw [← heq, ex_conj, ex_yWord]
  have hey : ey (mixedProd RWord (TWord n) cs) = 1 := by
    rw [← heq, ey_conj, ey_yWord]
  rw [ex_mixedProd] at hex
  rw [ey_mixedProd] at hey
  have hnetT : netT cs = 1 := by linarith
  have hnetR : netR cs = (n : ℤ) := by
    rw [hnetT] at hex; linarith
  have hcR : n ≤ countR cs := by
    have := netR_le_countR cs
    rw [hnetR] at this
    omega
  have hcT_pos : 1 ≤ countT cs := by
    have := netT_le_countT cs
    rw [hnetT] at this
    omega
  have hcT_odd : countT cs % 2 = 1 := by
    have := netT_parity cs
    rw [hnetT] at this
    omega
  rw [mixedProd_len_split]
  by_cases h1 : countT cs = 1
  · rcases extract_single_T RWord (TWord n) cs h1 with ⟨g, pos, cs₁, cs₂, hlen, hm, hnT⟩
    have hpos : pos = true := by
      rw [hnetT] at hnT
      cases pos <;> simp at hnT ⊢
    subst hpos
    simp only [↓reduceIte] at hm
    have hW : h * yWord * h⁻¹ = conjProd RWord cs₁ * (g * TWord n * g⁻¹) * conjProd RWord cs₂ :=
      heq.trans hm
    let A := conjProd RWord cs₁
    let B := conjProd RWord cs₂
    have hT_eq : TWord n =
        (g⁻¹ * A⁻¹ * g) * (g⁻¹ * h * yWord * h⁻¹ * g) * (g⁻¹ * B⁻¹ * g) := by
      calc
        TWord n = g⁻¹ * (A⁻¹ * (h * yWord * h⁻¹) * B⁻¹) * g := by
            rw [hW]; dsimp only [A, B]; group
        _ = (g⁻¹ * A⁻¹ * g) * (g⁻¹ * h * yWord * h⁻¹ * g) * (g⁻¹ * B⁻¹ * g) := by group
    let W := g⁻¹ * h * yWord * h⁻¹ * g
    have hslide : TWord n * W⁻¹ = (g⁻¹ * A⁻¹ * g) * (W * (g⁻¹ * B⁻¹ * g) * W⁻¹) := by
      calc
        TWord n * W⁻¹
            = ((g⁻¹ * A⁻¹ * g) * W * (g⁻¹ * B⁻¹ * g)) * W⁻¹ := by rw [← hT_eq]
        _ = (g⁻¹ * A⁻¹ * g) * (W * (g⁻¹ * B⁻¹ * g) * W⁻¹) := by group
    let csA := cs₁.reverse.map (fun (u, p) => (g⁻¹ * u, !p))
    let csB := cs₂.reverse.map (fun (u, p) => (W * g⁻¹ * u, !p))
    have hA : g⁻¹ * A⁻¹ * g = conjProd RWord csA := by
      dsimp only [A, csA]
      rw [conjProd_inv]
      simpa only [inv_inv, List.map_map, Function.comp_def] using
        conjProd_map_conj RWord g⁻¹ (cs₁.reverse.map (fun (g, pos) => (g, !pos)))
    have hB : W * (g⁻¹ * B⁻¹ * g) * W⁻¹ = conjProd RWord csB := by
      dsimp only [B, csB]
      rw [conjProd_inv]
      have hB1 : g⁻¹ * conjProd RWord (cs₂.reverse.map (fun (g, pos) => (g, !pos))) * g =
          conjProd RWord ((cs₂.reverse.map (fun (g, pos) => (g, !pos))).map (fun (u, p) => (g⁻¹ * u, p))) := by
        simpa only [inv_inv] using conjProd_map_conj RWord g⁻¹ (cs₂.reverse.map (fun (g, pos) => (g, !pos)))
      rw [hB1, conjProd_map_conj]
      simp [List.map_map, Function.comp_def, mul_assoc]
    have hW_T0 : W = (g⁻¹ * h) * TWord 0 * (g⁻¹ * h)⁻¹ := by
      dsimp only [W, TWord]
      simp only [pow_zero, one_mul, zero_add, pow_one, mul_inv_rev, inv_inv, mul_assoc]
    let h' := (g⁻¹ * h)⁻¹
    let csFinal := (csA ++ csB).map (fun (u, p) => (h' * u, p))
    have hfinal : (h' * TWord n * h'⁻¹) * (TWord 0)⁻¹ = conjProd RWord csFinal := by
      calc
        (h' * TWord n * h'⁻¹) * (TWord 0)⁻¹
            = h' * (TWord n * W⁻¹) * h'⁻¹ := by
              rw [hW_T0]
              dsimp only [h']
              group
        _ = h' * conjProd RWord (csA ++ csB) * h'⁻¹ := by
              rw [hslide, conjProd_append, hA, hB]
        _ = conjProd RWord csFinal := conjProd_map_conj RWord h' (csA ++ csB)
    have hlow := annular_lower_bound_free n 0 (by omega) h' csFinal hfinal
    have hlenFinal : csFinal.length = countR cs := by
      simp only [csFinal, csA, csB, List.length_map, List.length_append, List.length_reverse]
      exact hlen
    have hexp_b := exp_bound_for_disk n hn
    rw [h1]
    omega
  · have hcT3 : 3 ≤ countT cs := by omega
    omega

theorem disk_lower_bound_x (n : ℕ) (hn : 2 ≤ n)
    (h : FreeGroup (Fin 2)) (cs : List (FreeGroup (Fin 2) × Bool × Bool))
    (heq : h * xWord * h⁻¹ = mixedProd RWord (TWord n) cs) :
    n + 4 ≤ cs.length := by
  have hex : ex (mixedProd RWord (TWord n) cs) = 1 := by
    rw [← heq, ex_conj, ex_xWord]
  have hey : ey (mixedProd RWord (TWord n) cs) = 0 := by
    rw [← heq, ey_conj, ey_xWord]
  rw [ex_mixedProd] at hex
  rw [ey_mixedProd] at hey
  have hnetT : netT cs = -1 := by linarith
  have hnetR : netR cs = -((n : ℤ) + 1) := by
    rw [hnetT] at hex; linarith
  have hcR : n + 1 ≤ countR cs := by
    have := netR_le_countR cs
    rw [hnetR] at this
    omega
  have hcT_pos : 1 ≤ countT cs := by
    have := netT_le_countT cs
    rw [hnetT] at this
    omega
  have hcT_odd : countT cs % 2 = 1 := by
    have := netT_parity cs
    rw [hnetT] at this
    omega
  rw [mixedProd_len_split]
  by_cases h1 : countT cs = 1
  · rcases extract_single_T RWord (TWord n) cs h1 with ⟨g, pos, cs₁, cs₂, hlen, hm, hnT⟩
    have hpos : pos = false := by
      rw [hnetT] at hnT
      cases pos <;> simp at hnT ⊢
    subst hpos
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have hW : h * xWord⁻¹ * h⁻¹ = (conjProd RWord cs₂)⁻¹ * (g * TWord n * g⁻¹) * (conjProd RWord cs₁)⁻¹ := by
      calc
        h * xWord⁻¹ * h⁻¹ = (h * xWord * h⁻¹)⁻¹ := by group
        _ = (conjProd RWord cs₁ * (g * (TWord n)⁻¹ * g⁻¹) * conjProd RWord cs₂)⁻¹ := by
              rw [heq, hm]
        _ = (conjProd RWord cs₂)⁻¹ * (g * TWord n * g⁻¹) * (conjProd RWord cs₁)⁻¹ := by group
    let A := (conjProd RWord cs₂)⁻¹
    let B := (conjProd RWord cs₁)⁻¹
    have hT_eq : TWord n =
        (g⁻¹ * A⁻¹ * g) * (g⁻¹ * h * xWord⁻¹ * h⁻¹ * g) * (g⁻¹ * B⁻¹ * g) := by
      calc
        TWord n = g⁻¹ * (A⁻¹ * (h * xWord⁻¹ * h⁻¹) * B⁻¹) * g := by
            rw [hW]; dsimp only [A, B]; group
        _ = (g⁻¹ * A⁻¹ * g) * (g⁻¹ * h * xWord⁻¹ * h⁻¹ * g) * (g⁻¹ * B⁻¹ * g) := by group
    let W := g⁻¹ * h * xWord⁻¹ * h⁻¹ * g
    have hslide : TWord n * W⁻¹ = (g⁻¹ * A⁻¹ * g) * (W * (g⁻¹ * B⁻¹ * g) * W⁻¹) := by
      calc
        TWord n * W⁻¹
            = ((g⁻¹ * A⁻¹ * g) * W * (g⁻¹ * B⁻¹ * g)) * W⁻¹ := by rw [← hT_eq]
        _ = (g⁻¹ * A⁻¹ * g) * (W * (g⁻¹ * B⁻¹ * g) * W⁻¹) := by group
    let csA := cs₂.map (fun (u, p) => (g⁻¹ * u, p))
    let csB := cs₁.map (fun (u, p) => (W * g⁻¹ * u, p))
    have hA : g⁻¹ * A⁻¹ * g = conjProd RWord csA := by
      dsimp only [A, csA]
      rw [inv_inv]
      simpa only [inv_inv] using conjProd_map_conj RWord g⁻¹ cs₂
    have hB : W * (g⁻¹ * B⁻¹ * g) * W⁻¹ = conjProd RWord csB := by
      dsimp only [B, csB]
      rw [inv_inv]
      have hB1 : g⁻¹ * conjProd RWord cs₁ * g = conjProd RWord (cs₁.map (fun (u, p) => (g⁻¹ * u, p))) := by
        simpa only [inv_inv] using conjProd_map_conj RWord g⁻¹ cs₁
      rw [hB1, conjProd_map_conj]
      simp [List.map_map, Function.comp_def, mul_assoc]
    have hW_X : W = (g⁻¹ * h) * xWord⁻¹ * (g⁻¹ * h)⁻¹ := by
      dsimp only [W]
      group
    let h' := (g⁻¹ * h)⁻¹
    let csFinal := (csA ++ csB).map (fun (u, p) => (h' * u, p))
    have hfinal : (h' * TWord n * h'⁻¹) * (xWord⁻¹)⁻¹ = conjProd RWord csFinal := by
      calc
        (h' * TWord n * h'⁻¹) * (xWord⁻¹)⁻¹
            = h' * (TWord n * W⁻¹) * h'⁻¹ := by
              rw [hW_X]
              dsimp only [h']
              group
        _ = h' * conjProd RWord (csA ++ csB) * h'⁻¹ := by
              rw [hslide, conjProd_append, hA, hB]
        _ = conjProd RWord csFinal := conjProd_map_conj RWord h' (csA ++ csB)
    have hlow := annular_lower_bound_xinv_free n h' csFinal hfinal
    have hlenFinal : csFinal.length = countR cs := by
      simp only [csFinal, csA, csB, List.length_map, List.length_append]
      omega
    have hexp_b := exp_bound_for_disk n hn
    rw [h1]
    omega
  · have hcT3 : 3 ≤ countT cs := by omega
    omega

end DiskBounds

end TorusAreaCert
