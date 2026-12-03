import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

/-! Truncated noncommutative algebra over the field of five elements and its conjugacy witnesses. -/
namespace TruncatedAlgebra

structure Alg5 where
  c00 : ZMod 5
  c01 : ZMod 5
  c02 : ZMod 5
  c03 : ZMod 5
  c04 : ZMod 5
  c05 : ZMod 5
  c06 : ZMod 5
  c07 : ZMod 5
  c08 : ZMod 5
  c09 : ZMod 5
  c10 : ZMod 5
  c11 : ZMod 5
  c12 : ZMod 5
  c13 : ZMod 5
  c14 : ZMod 5
  c15 : ZMod 5
  c16 : ZMod 5
  c17 : ZMod 5
  c18 : ZMod 5
  c19 : ZMod 5
  c20 : ZMod 5
  c21 : ZMod 5
  c22 : ZMod 5
  c23 : ZMod 5
  c24 : ZMod 5
  c25 : ZMod 5
  c26 : ZMod 5
  c27 : ZMod 5
  c28 : ZMod 5
  c29 : ZMod 5
  c30 : ZMod 5
deriving DecidableEq

def algZero : Alg5 :=
  ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def algOne : Alg5 :=
  ⟨1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def algOnePlusU : Alg5 :=
  ⟨1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def algOnePlusV : Alg5 :=
  ⟨1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩

def addAlg (a b : Alg5) : Alg5 where
  c00 := a.c00 + b.c00
  c01 := a.c01 + b.c01
  c02 := a.c02 + b.c02
  c03 := a.c03 + b.c03
  c04 := a.c04 + b.c04
  c05 := a.c05 + b.c05
  c06 := a.c06 + b.c06
  c07 := a.c07 + b.c07
  c08 := a.c08 + b.c08
  c09 := a.c09 + b.c09
  c10 := a.c10 + b.c10
  c11 := a.c11 + b.c11
  c12 := a.c12 + b.c12
  c13 := a.c13 + b.c13
  c14 := a.c14 + b.c14
  c15 := a.c15 + b.c15
  c16 := a.c16 + b.c16
  c17 := a.c17 + b.c17
  c18 := a.c18 + b.c18
  c19 := a.c19 + b.c19
  c20 := a.c20 + b.c20
  c21 := a.c21 + b.c21
  c22 := a.c22 + b.c22
  c23 := a.c23 + b.c23
  c24 := a.c24 + b.c24
  c25 := a.c25 + b.c25
  c26 := a.c26 + b.c26
  c27 := a.c27 + b.c27
  c28 := a.c28 + b.c28
  c29 := a.c29 + b.c29
  c30 := a.c30 + b.c30

def subAlg (a b : Alg5) : Alg5 where
  c00 := a.c00 - b.c00
  c01 := a.c01 - b.c01
  c02 := a.c02 - b.c02
  c03 := a.c03 - b.c03
  c04 := a.c04 - b.c04
  c05 := a.c05 - b.c05
  c06 := a.c06 - b.c06
  c07 := a.c07 - b.c07
  c08 := a.c08 - b.c08
  c09 := a.c09 - b.c09
  c10 := a.c10 - b.c10
  c11 := a.c11 - b.c11
  c12 := a.c12 - b.c12
  c13 := a.c13 - b.c13
  c14 := a.c14 - b.c14
  c15 := a.c15 - b.c15
  c16 := a.c16 - b.c16
  c17 := a.c17 - b.c17
  c18 := a.c18 - b.c18
  c19 := a.c19 - b.c19
  c20 := a.c20 - b.c20
  c21 := a.c21 - b.c21
  c22 := a.c22 - b.c22
  c23 := a.c23 - b.c23
  c24 := a.c24 - b.c24
  c25 := a.c25 - b.c25
  c26 := a.c26 - b.c26
  c27 := a.c27 - b.c27
  c28 := a.c28 - b.c28
  c29 := a.c29 - b.c29
  c30 := a.c30 - b.c30

def mulAlg (a b : Alg5) : Alg5 where
  c00 := a.c00 * b.c00
  c01 := a.c00 * b.c01 + a.c01 * b.c00
  c02 := a.c00 * b.c02 + a.c02 * b.c00
  c03 := a.c00 * b.c03 + a.c01 * b.c01 + a.c03 * b.c00
  c04 := a.c00 * b.c04 + a.c01 * b.c02 + a.c04 * b.c00
  c05 := a.c00 * b.c05 + a.c02 * b.c01 + a.c05 * b.c00
  c06 := a.c00 * b.c06 + a.c02 * b.c02 + a.c06 * b.c00
  c07 := a.c00 * b.c07 + a.c01 * b.c03 + a.c03 * b.c01 + a.c07 * b.c00
  c08 := a.c00 * b.c08 + a.c01 * b.c04 + a.c03 * b.c02 + a.c08 * b.c00
  c09 := a.c00 * b.c09 + a.c01 * b.c05 + a.c04 * b.c01 + a.c09 * b.c00
  c10 := a.c00 * b.c10 + a.c01 * b.c06 + a.c04 * b.c02 + a.c10 * b.c00
  c11 := a.c00 * b.c11 + a.c02 * b.c03 + a.c05 * b.c01 + a.c11 * b.c00
  c12 := a.c00 * b.c12 + a.c02 * b.c04 + a.c05 * b.c02 + a.c12 * b.c00
  c13 := a.c00 * b.c13 + a.c02 * b.c05 + a.c06 * b.c01 + a.c13 * b.c00
  c14 := a.c00 * b.c14 + a.c02 * b.c06 + a.c06 * b.c02 + a.c14 * b.c00
  c15 := a.c00 * b.c15 + a.c01 * b.c07 + a.c03 * b.c03 + a.c07 * b.c01 + a.c15 * b.c00
  c16 := a.c00 * b.c16 + a.c01 * b.c08 + a.c03 * b.c04 + a.c07 * b.c02 + a.c16 * b.c00
  c17 := a.c00 * b.c17 + a.c01 * b.c09 + a.c03 * b.c05 + a.c08 * b.c01 + a.c17 * b.c00
  c18 := a.c00 * b.c18 + a.c01 * b.c10 + a.c03 * b.c06 + a.c08 * b.c02 + a.c18 * b.c00
  c19 := a.c00 * b.c19 + a.c01 * b.c11 + a.c04 * b.c03 + a.c09 * b.c01 + a.c19 * b.c00
  c20 := a.c00 * b.c20 + a.c01 * b.c12 + a.c04 * b.c04 + a.c09 * b.c02 + a.c20 * b.c00
  c21 := a.c00 * b.c21 + a.c01 * b.c13 + a.c04 * b.c05 + a.c10 * b.c01 + a.c21 * b.c00
  c22 := a.c00 * b.c22 + a.c01 * b.c14 + a.c04 * b.c06 + a.c10 * b.c02 + a.c22 * b.c00
  c23 := a.c00 * b.c23 + a.c02 * b.c07 + a.c05 * b.c03 + a.c11 * b.c01 + a.c23 * b.c00
  c24 := a.c00 * b.c24 + a.c02 * b.c08 + a.c05 * b.c04 + a.c11 * b.c02 + a.c24 * b.c00
  c25 := a.c00 * b.c25 + a.c02 * b.c09 + a.c05 * b.c05 + a.c12 * b.c01 + a.c25 * b.c00
  c26 := a.c00 * b.c26 + a.c02 * b.c10 + a.c05 * b.c06 + a.c12 * b.c02 + a.c26 * b.c00
  c27 := a.c00 * b.c27 + a.c02 * b.c11 + a.c06 * b.c03 + a.c13 * b.c01 + a.c27 * b.c00
  c28 := a.c00 * b.c28 + a.c02 * b.c12 + a.c06 * b.c04 + a.c13 * b.c02 + a.c28 * b.c00
  c29 := a.c00 * b.c29 + a.c02 * b.c13 + a.c06 * b.c05 + a.c14 * b.c01 + a.c29 * b.c00
  c30 := a.c00 * b.c30 + a.c02 * b.c14 + a.c06 * b.c06 + a.c14 * b.c02 + a.c30 * b.c00

def phiAlg (x : Alg5) : Alg5 where
  c00 := x.c00
  c01 := x.c02
  c02 := x.c01 - x.c02
  c03 := x.c06
  c04 := -x.c02 + x.c05 - x.c06
  c05 := x.c04 - x.c06
  c06 := x.c02 + x.c03 - x.c04 - x.c05 + x.c06
  c07 := x.c14
  c08 := -x.c06 + x.c13 - x.c14
  c09 := -x.c06 + x.c12 - x.c14
  c10 := x.c02 - x.c05 + (2 : ZMod 5) * x.c06 + x.c11 - x.c12 - x.c13 + x.c14
  c11 := x.c10 - x.c14
  c12 := -x.c04 + x.c06 + x.c09 - x.c10 - x.c13 + x.c14
  c13 := x.c06 + x.c08 - x.c10 - x.c12 + x.c14
  c14 := -x.c02 + x.c04 + x.c05 - (2 : ZMod 5) * x.c06 + x.c07 - x.c08 - x.c09 + x.c10 - x.c11 + x.c12 + x.c13 - x.c14
  c15 := x.c30
  c16 := -x.c14 + x.c29 - x.c30
  c17 := -x.c14 + x.c28 - x.c30
  c18 := x.c06 - x.c13 + (2 : ZMod 5) * x.c14 + x.c27 - x.c28 - x.c29 + x.c30
  c19 := -x.c14 + x.c26 - x.c30
  c20 := x.c06 - x.c12 - x.c13 + (2 : ZMod 5) * x.c14 + x.c25 - x.c26 - x.c29 + x.c30
  c21 := x.c06 - x.c12 + (2 : ZMod 5) * x.c14 + x.c24 - x.c26 - x.c28 + x.c30
  c22 := -x.c02 + x.c05 - (3 : ZMod 5) * x.c06 - x.c11 + (2 : ZMod 5) * x.c12 + (2 : ZMod 5) * x.c13 - (3 : ZMod 5) * x.c14 + x.c23 - x.c24 - x.c25 + x.c26 - x.c27 + x.c28 + x.c29 - x.c30
  c23 := x.c22 - x.c30
  c24 := -x.c10 + x.c14 + x.c21 - x.c22 - x.c29 + x.c30
  c25 := -x.c10 + x.c14 + x.c20 - x.c22 - x.c28 + x.c30
  c26 := x.c04 - x.c06 - x.c09 + (2 : ZMod 5) * x.c10 + x.c13 - (2 : ZMod 5) * x.c14 + x.c19 - x.c20 - x.c21 + x.c22 - x.c27 + x.c28 + x.c29 - x.c30
  c27 := x.c14 + x.c18 - x.c22 - x.c26 + x.c30
  c28 := -x.c06 - x.c08 + x.c10 + x.c12 + x.c13 - (2 : ZMod 5) * x.c14 + x.c17 - x.c18 - x.c21 + x.c22 - x.c25 + x.c26 + x.c29 - x.c30
  c29 := -x.c06 + x.c10 + x.c12 - (2 : ZMod 5) * x.c14 + x.c16 - x.c18 - x.c20 + x.c22 - x.c24 + x.c26 + x.c28 - x.c30
  c30 := x.c02 - x.c04 - x.c05 + (3 : ZMod 5) * x.c06 + x.c08 + x.c09 - (2 : ZMod 5) * x.c10 + x.c11 - (2 : ZMod 5) * x.c12 - (2 : ZMod 5) * x.c13 + (3 : ZMod 5) * x.c14 + x.c15 - x.c16 - x.c17 + x.c18 - x.c19 + x.c20 + x.c21 - x.c22 - x.c23 + x.c24 + x.c25 - x.c26 + x.c27 - x.c28 - x.c29 + x.c30

def psiAlg (x : Alg5) : Alg5 where
  c00 := x.c00
  c01 := x.c01 + x.c02
  c02 := x.c01
  c03 := x.c03 + x.c04 + x.c05 + x.c06
  c04 := x.c03 + x.c05
  c05 := x.c01 + x.c03 + x.c04
  c06 := x.c03
  c07 := x.c07 + x.c08 + x.c09 + x.c10 + x.c11 + x.c12 + x.c13 + x.c14
  c08 := x.c07 + x.c09 + x.c11 + x.c13
  c09 := x.c03 + x.c05 + x.c07 + x.c08 + x.c11 + x.c12
  c10 := x.c07 + x.c11
  c11 := x.c03 + x.c04 + x.c07 + x.c08 + x.c09 + x.c10
  c12 := x.c03 + x.c07 + x.c09
  c13 := x.c03 + x.c07 + x.c08
  c14 := x.c07
  c15 := x.c15 + x.c16 + x.c17 + x.c18 + x.c19 + x.c20 + x.c21 + x.c22 + x.c23 + x.c24 + x.c25 + x.c26 + x.c27 + x.c28 + x.c29 + x.c30
  c16 := x.c15 + x.c17 + x.c19 + x.c21 + x.c23 + x.c25 + x.c27 + x.c29
  c17 := x.c07 + x.c09 + x.c11 + x.c13 + x.c15 + x.c16 + x.c19 + x.c20 + x.c23 + x.c24 + x.c27 + x.c28
  c18 := x.c15 + x.c19 + x.c23 + x.c27
  c19 := x.c07 + x.c08 + x.c11 + x.c12 + x.c15 + x.c16 + x.c17 + x.c18 + x.c23 + x.c24 + x.c25 + x.c26
  c20 := x.c07 + x.c11 + x.c15 + x.c17 + x.c23 + x.c25
  c21 := x.c07 + x.c11 + x.c15 + x.c16 + x.c23 + x.c24
  c22 := x.c15 + x.c23
  c23 := x.c07 + x.c08 + x.c09 + x.c10 + x.c15 + x.c16 + x.c17 + x.c18 + x.c19 + x.c20 + x.c21 + x.c22
  c24 := x.c07 + x.c09 + x.c15 + x.c17 + x.c19 + x.c21
  c25 := x.c03 + (2 : ZMod 5) * x.c07 + x.c08 + x.c09 + x.c15 + x.c16 + x.c19 + x.c20
  c26 := x.c07 + x.c15 + x.c19
  c27 := x.c07 + x.c08 + x.c15 + x.c16 + x.c17 + x.c18
  c28 := x.c07 + x.c15 + x.c17
  c29 := x.c07 + x.c15 + x.c16
  c30 := x.c15

/-- Exact geometric-series inverse `1 - z + z² - z³ + z⁴` for augmentation-one units `a = 1 + z`. -/
def invUnitAlg (a : Alg5) : Alg5 :=
  let z : Alg5 := { a with c00 := 0 }
  let z2 := mulAlg z z
  let z3 := mulAlg z2 z
  let z4 := mulAlg z3 z
  addAlg (subAlg (addAlg (subAlg algOne z) z2) z3) z4

private theorem mulAlg_assoc (a b c : Alg5) : mulAlg (mulAlg a b) c = mulAlg a (mulAlg b c) := by
  dsimp [mulAlg]; congr 1 <;> ring

theorem one_mulAlg (a : Alg5) : mulAlg algOne a = a := by
  cases a; dsimp [mulAlg, algOne]; congr 1 <;> simp

theorem mulAlg_one (a : Alg5) : mulAlg a algOne = a := by
  cases a; dsimp [mulAlg, algOne]; congr 1 <;> simp

private theorem mulAlg_add_right (a b c : Alg5) :
    mulAlg (addAlg a b) c = addAlg (mulAlg a c) (mulAlg b c) := by
  dsimp [mulAlg, addAlg]; congr 1 <;> ring

private theorem mulAlg_sub_right (a b c : Alg5) :
    mulAlg (subAlg a b) c = subAlg (mulAlg a c) (mulAlg b c) := by
  dsimp [mulAlg, subAlg]; congr 1 <;> ring

private theorem mulAlg_add_left (a b c : Alg5) :
    mulAlg a (addAlg b c) = addAlg (mulAlg a b) (mulAlg a c) := by
  dsimp [mulAlg, addAlg]; congr 1 <;> ring

private theorem scalar_telescope (a0 a1 a2 a3 a4 a5 : ZMod 5) :
    a0 + a1 - (a1 + a2) + (a2 + a3) - (a3 + a4) + (a4 + a5) = a0 + a5 := by ring

private theorem add_sub_telescope (u0 u1 u2 u3 u4 u5 : Alg5) :
    addAlg (subAlg (addAlg (subAlg (addAlg u0 u1) (addAlg u1 u2)) (addAlg u2 u3))
      (addAlg u3 u4)) (addAlg u4 u5) = addAlg u0 u5 := by
  dsimp [addAlg, subAlg]; congr 1 <;> exact scalar_telescope _ _ _ _ _ _

private theorem deg2_of_deg1 {z : Alg5} (hz : z.c00 = 0) :
    (mulAlg z z).c00 = 0 ∧ (mulAlg z z).c01 = 0 ∧ (mulAlg z z).c02 = 0 := by
  cases z; dsimp at hz; subst hz; dsimp [mulAlg]; exact ⟨by ring, by ring, by ring⟩

private theorem deg4_of_deg2 {w : Alg5} (hw : w.c00 = 0 ∧ w.c01 = 0 ∧ w.c02 = 0) :
    let u := mulAlg w w
    u.c00 = 0 ∧ u.c01 = 0 ∧ u.c02 = 0 ∧ u.c03 = 0 ∧ u.c04 = 0 ∧
    u.c05 = 0 ∧ u.c06 = 0 ∧ u.c07 = 0 ∧ u.c08 = 0 ∧ u.c09 = 0 ∧
    u.c10 = 0 ∧ u.c11 = 0 ∧ u.c12 = 0 ∧ u.c13 = 0 ∧ u.c14 = 0 := by
  rcases w with ⟨c00,c01,c02,c03,c04,c05,c06,c07,c08,c09,c10,c11,c12,c13,c14,
    c15,c16,c17,c18,c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,c29,c30⟩
  rcases hw with ⟨rfl, rfl, rfl⟩
  dsimp [mulAlg]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

private theorem deg5_eq_zero {u z : Alg5}
    (hu : u.c00 = 0 ∧ u.c01 = 0 ∧ u.c02 = 0 ∧ u.c03 = 0 ∧ u.c04 = 0 ∧
          u.c05 = 0 ∧ u.c06 = 0 ∧ u.c07 = 0 ∧ u.c08 = 0 ∧ u.c09 = 0 ∧
          u.c10 = 0 ∧ u.c11 = 0 ∧ u.c12 = 0 ∧ u.c13 = 0 ∧ u.c14 = 0)
    (hz : z.c00 = 0) : mulAlg u z = algZero := by
  rcases u with ⟨u00,u01,u02,u03,u04,u05,u06,u07,u08,u09,u10,u11,u12,u13,u14,
    u15,u16,u17,u18,u19,u20,u21,u22,u23,u24,u25,u26,u27,u28,u29,u30⟩
  rcases z with ⟨z00,z01,z02,z03,z04,z05,z06,z07,z08,z09,z10,z11,z12,z13,z14,
    z15,z16,z17,z18,z19,z20,z21,z22,z23,z24,z25,z26,z27,z28,z29,z30⟩
  rcases hu with ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  dsimp at hz; subst hz
  dsimp [mulAlg, algZero]; congr 1 <;> ring

theorem invUnitAlg_mul_cancel (a : Alg5) (ha : a.c00 = 1) :
    mulAlg (invUnitAlg a) a = algOne := by
  let z : Alg5 := { a with c00 := 0 }
  have ha_eq : a = addAlg algOne z := by
    cases a; dsimp at ha; subst ha; dsimp [z, addAlg, algOne]; congr 1 <;> ring
  let z2 := mulAlg z z
  let z3 := mulAlg z2 z
  let z4 := mulAlg z3 z
  have hz4_eq : z4 = mulAlg z2 z2 := by dsimp [z4, z3, z2]; rw [mulAlg_assoc]
  have hz5 : mulAlg z4 z = algZero := by
    rw [hz4_eq]
    exact deg5_eq_zero (deg4_of_deg2 (deg2_of_deg1 rfl)) rfl
  change mulAlg (addAlg (subAlg (addAlg (subAlg algOne z) z2) z3) z4) a = algOne
  rw [ha_eq, mulAlg_add_right, mulAlg_sub_right, mulAlg_add_right, mulAlg_sub_right,
    mulAlg_add_left, mulAlg_add_left, mulAlg_add_left, mulAlg_add_left, mulAlg_add_left,
    one_mulAlg, one_mulAlg, mulAlg_one, mulAlg_one, mulAlg_one, mulAlg_one]
  change addAlg (subAlg (addAlg (subAlg (addAlg algOne z) (addAlg z z2)) (addAlg z2 z3))
    (addAlg z3 z4)) (addAlg z4 (mulAlg z4 z)) = algOne
  rw [add_sub_telescope, hz5]
  rfl

theorem psiAlg_phiAlg (x : Alg5) : psiAlg (phiAlg x) = x := by
  cases x; dsimp [psiAlg, phiAlg]; congr 1 <;> ring

theorem phiAlg_psiAlg (x : Alg5) : phiAlg (psiAlg x) = x := by
  cases x; dsimp [phiAlg, psiAlg]; congr 1 <;> ring

set_option maxHeartbeats 800000 in
theorem phiAlg_mulAlg (a b : Alg5) : phiAlg (mulAlg a b) = mulAlg (phiAlg a) (phiAlg b) := by
  dsimp [phiAlg, mulAlg]; congr 1 <;> ring

/-- Group `1 + J` of augmentation-one units in `(ZMod 5)⟨U, V⟩/(deg ≥ 5)`. -/
structure Unit5 where
  val : Alg5
  c00_eq : val.c00 = 1
deriving DecidableEq

@[ext] theorem Unit5.ext {a b : Unit5} (h : a.val = b.val) : a = b := by
  cases a; cases b; dsimp at h; subst h; rfl

instance : Group Unit5 where
  mul a b := ⟨mulAlg a.val b.val, by dsimp [mulAlg]; rw [a.c00_eq, b.c00_eq, mul_one]⟩
  one := ⟨algOne, rfl⟩
  inv a := ⟨invUnitAlg a.val, by dsimp [invUnitAlg, addAlg, subAlg, mulAlg, algOne]; ring⟩
  mul_assoc a b c := Unit5.ext (mulAlg_assoc a.val b.val c.val)
  one_mul a := Unit5.ext (one_mulAlg a.val)
  mul_one a := Unit5.ext (mulAlg_one a.val)
  inv_mul_cancel a := Unit5.ext (invUnitAlg_mul_cancel a.val a.c00_eq)

def phiUnit : MulAut Unit5 where
  toFun a := ⟨phiAlg a.val, a.c00_eq⟩
  invFun a := ⟨psiAlg a.val, a.c00_eq⟩
  left_inv a := Unit5.ext (psiAlg_phiAlg a.val)
  right_inv a := Unit5.ext (phiAlg_psiAlg a.val)
  map_mul' a b := Unit5.ext (phiAlg_mulAlg a.val b.val)

def iterPhi : ℕ → Alg5 → Alg5
  | 0, a => a
  | n + 1, a => phiAlg (iterPhi n a)

def iterPsi : ℕ → Alg5 → Alg5
  | 0, a => a
  | n + 1, a => psiAlg (iterPsi n a)

def zpowPhiAlg : ℤ → Alg5 → Alg5
  | Int.ofNat n, a => iterPhi n a
  | Int.negSucc n, a => iterPsi (n + 1) a

private theorem iterPhi_c00 : ∀ (n : ℕ) (a : Alg5), (iterPhi n a).c00 = a.c00
  | 0, _ => rfl
  | n + 1, a => iterPhi_c00 n a

private theorem iterPsi_c00 : ∀ (n : ℕ) (a : Alg5), (iterPsi n a).c00 = a.c00
  | 0, _ => rfl
  | n + 1, a => iterPsi_c00 n a

private theorem zpowPhiAlg_c00 : ∀ (k : ℤ) (a : Alg5), (zpowPhiAlg k a).c00 = a.c00
  | Int.ofNat n, a => iterPhi_c00 n a
  | Int.negSucc n, a => iterPsi_c00 (n + 1) a

def zpowPhiUnit (k : ℤ) (u : Unit5) : Unit5 :=
  ⟨zpowPhiAlg k u.val, (zpowPhiAlg_c00 k u.val).trans u.c00_eq⟩

private theorem zpowPhiUnit_eq (k : ℤ) (u : Unit5) :
    zpowPhiUnit k u = (phiUnit ^ k) u := by
  apply Unit5.ext
  rcases k with n | n
  · induction n with
    | zero => rfl
    | succ n ih =>
      simp only [zpowPhiUnit, zpowPhiAlg, iterPhi, Int.ofNat_eq_natCast, zpow_natCast] at ih ⊢
      rw [pow_succ', MulAut.mul_apply]
      change phiAlg (iterPhi n u.val) = phiAlg (((phiUnit ^ n) u).val)
      rw [ih]
  · induction n with
    | zero =>
      change psiAlg u.val = ((phiUnit ^ (-1 : ℤ)) u).val
      rw [zpow_neg_one]; rfl
    | succ n ih =>
      have hns : Int.negSucc (n + 1) = (-1 : ℤ) + Int.negSucc n := by omega
      simp only [zpowPhiUnit, zpowPhiAlg, iterPsi] at ih ⊢
      rw [hns, zpow_add, MulAut.mul_apply, zpow_neg_one]
      change psiAlg (psiAlg (iterPsi n u.val)) = psiAlg (((phiUnit ^ Int.negSucc n) u).val)
      rw [ih]

/-- Semidirect product `(1 + J) ⋊ ℤ` acting via `zpowPhiUnit` (`= phiUnit ^ k`). -/
structure SD5 where
  u : Unit5
  k : ℤ
deriving DecidableEq

@[ext] theorem SD5.ext {a b : SD5} (hu : a.u = b.u) (hk : a.k = b.k) : a = b := by
  cases a; cases b; dsimp at hu hk; subst hu; subst hk; rfl

instance : Mul SD5 := ⟨fun a b => ⟨a.u * zpowPhiUnit a.k b.u, a.k + b.k⟩⟩
instance : One SD5 := ⟨⟨1, 0⟩⟩
instance : Inv SD5 := ⟨fun a => ⟨zpowPhiUnit (-a.k) a.u⁻¹, -a.k⟩⟩

theorem SD5.mul_u (a b : SD5) : (a * b).u = a.u * zpowPhiUnit a.k b.u := rfl
theorem SD5.mul_k (a b : SD5) : (a * b).k = a.k + b.k := rfl
theorem SD5.one_u : (1 : SD5).u = 1 := rfl
theorem SD5.one_k : (1 : SD5).k = 0 := rfl
theorem SD5.inv_u (a : SD5) : a⁻¹.u = zpowPhiUnit (-a.k) a.u⁻¹ := rfl
theorem SD5.inv_k (a : SD5) : a⁻¹.k = -a.k := rfl

instance : Group SD5 where
  mul_assoc a b c := by
    apply SD5.ext
    · simp only [SD5.mul_u, SD5.mul_k, zpowPhiUnit_eq, map_mul, zpow_add, MulAut.mul_apply, mul_assoc]
    · simp only [SD5.mul_k]; ring
  one_mul a := by
    apply SD5.ext
    · simp only [SD5.mul_u, SD5.one_u, SD5.one_k, zpowPhiUnit_eq, zpow_zero, MulAut.one_apply, one_mul]
    · simp only [SD5.mul_k, SD5.one_k, zero_add]
  mul_one a := by
    apply SD5.ext
    · simp only [SD5.mul_u, SD5.one_u, zpowPhiUnit_eq, map_one, mul_one]
    · simp only [SD5.mul_k, SD5.one_k, add_zero]
  inv_mul_cancel a := by
    apply SD5.ext
    · simp only [SD5.mul_u, SD5.inv_u, SD5.inv_k, SD5.one_u, zpowPhiUnit_eq, ← map_mul,
        inv_mul_cancel, map_one]
    · simp only [SD5.mul_k, SD5.inv_k, SD5.one_k, neg_add_cancel]

def sdX : SD5 := ⟨1, 1⟩
def sdY : SD5 := ⟨⟨algOnePlusU, rfl⟩, -2⟩

def sdWordD : SD5 := sdY⁻¹ * sdX⁻¹ * sdY⁻¹ * (sdX⁻¹) ^ 2 * sdY * sdX
def sdWordC : SD5 := (sdY⁻¹) ^ 3 * sdX⁻¹ * sdY ^ 3 * sdX ^ 2
def sdWordT : SD5 := (sdY⁻¹) ^ 3 * sdX⁻¹ * sdY * (sdX⁻¹) ^ 2
def sdYXX : SD5 := sdY * sdX ^ 2
def sdCommCT : SD5 := sdWordC * sdWordT * sdWordC⁻¹ * sdWordT⁻¹

def unitOnePlusV : Unit5 := ⟨algOnePlusV, rfl⟩

/-- Cyclic-component normalization (`LEAN_HANDOFF` Step 5):
if `(q, 1) = g * (uC, 1) * g⁻¹` in `SD5`, setting `h = (uC, 1)^(g.k) * g⁻¹` yields `h.k = 0` and
`mulAlg uC.val (phiAlg h.u.val) = mulAlg h.u.val q.val` with `h.u.val.c00 = 1`. -/
theorem sd5_cyclic_normalize {uC q : Unit5} {g : SD5}
    (hconj : ⟨q, 1⟩ = g * ⟨uC, 1⟩ * g⁻¹) :
    ∃ H : Unit5, mulAlg uC.val (phiAlg H.val) = mulAlg H.val q.val := by
  have hk_zpow1 : ∀ n : ℤ, ((⟨uC, 1⟩ : SD5) ^ n).k = n := by
    intro n
    rcases n with m | m
    · induction m with
      | zero => rfl
      | succ m ih =>
        simp only [Int.ofNat_eq_natCast, zpow_natCast, pow_succ, SD5.mul_k] at ih ⊢
        omega
    · rw [zpow_negSucc, SD5.inv_k]
      have hpos : ∀ m : ℕ, ((⟨uC, 1⟩ : SD5) ^ m).k = m := by
        intro m; induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ, SD5.mul_k, ih]; rfl
      rw [hpos]
      omega
  let h : SD5 := (⟨uC, 1⟩ : SD5) ^ g.k * g⁻¹
  have h_k0 : h.k = 0 := by
    simp only [h, SD5.mul_k, SD5.inv_k, hk_zpow1]
    omega
  have hh_eq : h = ⟨h.u, 0⟩ := SD5.ext rfl h_k0
  have heq_prod : (⟨uC, 1⟩ : SD5) * h = h * ⟨q, 1⟩ := by
    dsimp [h]
    calc (⟨uC, 1⟩ : SD5) * ((⟨uC, 1⟩ : SD5) ^ g.k * g⁻¹)
        = (⟨uC, 1⟩ : SD5) ^ g.k * ⟨uC, 1⟩ * g⁻¹ := by group
      _ = (⟨uC, 1⟩ : SD5) ^ g.k * g⁻¹ * (g * ⟨uC, 1⟩ * g⁻¹) := by group
      _ = ((⟨uC, 1⟩ : SD5) ^ g.k * g⁻¹) * ⟨q, 1⟩ := by rw [← hconj]
  rw [hh_eq] at heq_prod
  have hu_eq : (⟨uC, 1⟩ * (⟨h.u, 0⟩ : SD5)).u = ((⟨h.u, 0⟩ : SD5) * ⟨q, 1⟩).u :=
    congrArg SD5.u heq_prod
  refine ⟨h.u, ?_⟩
  have hl : (⟨uC, 1⟩ * (⟨h.u, 0⟩ : SD5)).u.val = mulAlg uC.val (phiAlg h.u.val) := rfl
  have hr : ((⟨h.u, 0⟩ : SD5) * ⟨q, 1⟩).u.val = mulAlg h.u.val q.val := rfl
  rw [← hl, ← hr, hu_eq]

def dotB1_0 (a : Alg5) : ZMod 5 :=
  a.c03 + (2 : ZMod 5) * a.c05 + a.c06 + (4 : ZMod 5) * a.c07 + a.c08 + (2 : ZMod 5) * a.c09 + (2 : ZMod 5) * a.c12 + a.c14 + (4 : ZMod 5) * a.c19 + a.c20 + a.c22 + a.c23 + (4 : ZMod 5) * a.c24 + (4 : ZMod 5) * a.c26

def dotB1_1 (a : Alg5) : ZMod 5 :=
  a.c01 + (2 : ZMod 5) * a.c02 + (2 : ZMod 5) * a.c04 + (2 : ZMod 5) * a.c05 + a.c06 + (4 : ZMod 5) * a.c07 + a.c08 + a.c09 + a.c11 + (2 : ZMod 5) * a.c12 + a.c14 + (4 : ZMod 5) * a.c19 + a.c20 + a.c22 + a.c23 + (4 : ZMod 5) * a.c24 + (4 : ZMod 5) * a.c26

def dotB1_2 (a : Alg5) : ZMod 5 :=
  (3 : ZMod 5) * a.c01 + a.c02 + (3 : ZMod 5) * a.c03 + (2 : ZMod 5) * a.c04 + (2 : ZMod 5) * a.c06 + (3 : ZMod 5) * a.c07 + (2 : ZMod 5) * a.c08 + (4 : ZMod 5) * a.c11 + (4 : ZMod 5) * a.c12 + (2 : ZMod 5) * a.c14 + (3 : ZMod 5) * a.c19 + (2 : ZMod 5) * a.c20 + (2 : ZMod 5) * a.c22 + (2 : ZMod 5) * a.c23 + (3 : ZMod 5) * a.c24 + (3 : ZMod 5) * a.c26

def dotB1_3 (a : Alg5) : ZMod 5 :=
  a.c02 + (3 : ZMod 5) * a.c03 + (2 : ZMod 5) * a.c04 + a.c05 + a.c06 + (4 : ZMod 5) * a.c07 + a.c08 + (4 : ZMod 5) * a.c09 + (3 : ZMod 5) * a.c11 + (2 : ZMod 5) * a.c12 + a.c14 + (4 : ZMod 5) * a.c19 + a.c20 + a.c22 + a.c23 + (4 : ZMod 5) * a.c24 + (4 : ZMod 5) * a.c26

def dotB1_4 (a : Alg5) : ZMod 5 :=
  (4 : ZMod 5) * a.c02 + (2 : ZMod 5) * a.c03 + a.c06 + (4 : ZMod 5) * a.c07 + a.c08 + (3 : ZMod 5) * a.c09 + (4 : ZMod 5) * a.c11 + (2 : ZMod 5) * a.c12 + a.c14 + (4 : ZMod 5) * a.c19 + a.c20 + a.c22 + a.c23 + (4 : ZMod 5) * a.c24 + (4 : ZMod 5) * a.c26

def dotP5 (a : Alg5) : ZMod 5 :=
  (3 : ZMod 5) * a.c03 + (4 : ZMod 5) * a.c05 + (3 : ZMod 5) * a.c07 + (2 : ZMod 5) * a.c08 + (3 : ZMod 5) * a.c10 + (4 : ZMod 5) * a.c11 + a.c12 + (2 : ZMod 5) * a.c14 + (3 : ZMod 5) * a.c19 + (2 : ZMod 5) * a.c20 + (2 : ZMod 5) * a.c22 + (2 : ZMod 5) * a.c23 + (3 : ZMod 5) * a.c24 + (3 : ZMod 5) * a.c26

def algUC : Alg5 := ⟨1, 3, 0, 3, 0, 0, 0, 1, 4, 2, 3, 4, 4, 3, 0, 0, 2, 3, 1, 3, 1, 3, 2, 2, 3, 1, 3, 1, 3, 2, 0⟩
def algUT : Alg5 := ⟨1, 4, 2, 1, 4, 4, 1, 4, 4, 4, 4, 4, 1, 4, 0, 1, 3, 4, 1, 0, 1, 4, 4, 1, 1, 0, 3, 4, 2, 1, 0⟩
def algQ0 : Alg5 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def algQ1 : Alg5 := ⟨1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def algQ2 : Alg5 := ⟨1, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def algQ3 : Alg5 := ⟨1, 0, 3, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def algQ4 : Alg5 := ⟨1, 0, 4, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩

theorem sdWordC_u_eq : sdWordC.u.val = algUC := by decide +kernel
theorem sdWordT_u_eq : sdWordT.u.val = algUT := by decide +kernel

def algQ (r : Fin 5) : Alg5 :=
  match r.val with
  | 0 => algQ0 | 1 => algQ1 | 2 => algQ2 | 3 => algQ3 | _ => algQ4

theorem unitOnePlusV_pow_eq (r : Fin 5) : (unitOnePlusV ^ r.val).val = algQ r := by
  revert r; decide +kernel

def dotB1 (r : Fin 5) : Alg5 → ZMod 5 :=
  match r.val with
  | 0 => dotB1_0 | 1 => dotB1_1 | 2 => dotB1_2 | 3 => dotB1_3 | _ => dotB1_4

theorem subAlg_self (x : Alg5) : subAlg x x = algZero := by
  dsimp [subAlg, algZero]; congr 1 <;> exact sub_self _

private theorem witness_B1_0 (H : Alg5) :
    dotB1_0 (subAlg (mulAlg H algQ0) (mulAlg algUC (phiAlg H))) = H.c00 := by
  cases H with
  | mk c00 c01 c02 c03 c04 c05 c06 c07 c08 c09 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 =>
    have hid : dotB1_0 (subAlg (mulAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩ algQ0)
        (mulAlg algUC (phiAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩))) =
        c00 + (5 : ZMod 5) * ((-13 : ZMod 5) * c00 - (8 : ZMod 5) * c01 + (4 : ZMod 5) * c02 - (2 : ZMod 5) * c04 - c05 + (2 : ZMod 5) * c06 + c08 + c09 - (3 : ZMod 5) * c10 + c11 - c12 - c13 + (4 : ZMod 5) * c14 + c20 + c24 + c27 - c28 + c30) := by
      dsimp [dotB1_0, subAlg, mulAlg, phiAlg, algQ0, algUC]
      ring
    change _ = c00
    rw [hid, (by decide : (5 : ZMod 5) = 0), zero_mul, add_zero]

private theorem witness_B1_1 (H : Alg5) :
    dotB1_1 (subAlg (mulAlg H algQ1) (mulAlg algUC (phiAlg H))) = H.c00 := by
  cases H with
  | mk c00 c01 c02 c03 c04 c05 c06 c07 c08 c09 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 =>
    have hid : dotB1_1 (subAlg (mulAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩ algQ1)
        (mulAlg algUC (phiAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩))) =
        c00 + (5 : ZMod 5) * ((-13 : ZMod 5) * c00 - (9 : ZMod 5) * c01 + (7 : ZMod 5) * c02 - c04 - c05 + (2 : ZMod 5) * c06 + c08 + c09 - (3 : ZMod 5) * c10 + (2 : ZMod 5) * c11 - c13 + (4 : ZMod 5) * c14 + c20 + c24 + c27 - c28 + c30) := by
      dsimp [dotB1_1, subAlg, mulAlg, phiAlg, algQ1, algUC]
      ring
    change _ = c00
    rw [hid, (by decide : (5 : ZMod 5) = 0), zero_mul, add_zero]

private theorem witness_B1_2 (H : Alg5) :
    dotB1_2 (subAlg (mulAlg H algQ2) (mulAlg algUC (phiAlg H))) = H.c00 := by
  cases H with
  | mk c00 c01 c02 c03 c04 c05 c06 c07 c08 c09 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 =>
    have hid : dotB1_2 (subAlg (mulAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩ algQ2)
        (mulAlg algUC (phiAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩))) =
        c00 + (5 : ZMod 5) * ((-19 : ZMod 5) * c00 - (8 : ZMod 5) * c01 + (7 : ZMod 5) * c02 + c03 + c04 - c05 + (3 : ZMod 5) * c06 - c07 + (2 : ZMod 5) * c08 + c09 - (2 : ZMod 5) * c10 + (4 : ZMod 5) * c11 - c13 + (4 : ZMod 5) * c14 + c20 + c24 + c27 - c28 + c30) := by
      dsimp [dotB1_2, subAlg, mulAlg, phiAlg, algQ2, algUC]
      ring
    change _ = c00
    rw [hid, (by decide : (5 : ZMod 5) = 0), zero_mul, add_zero]

private theorem witness_B1_3 (H : Alg5) :
    dotB1_3 (subAlg (mulAlg H algQ3) (mulAlg algUC (phiAlg H))) = H.c00 := by
  cases H with
  | mk c00 c01 c02 c03 c04 c05 c06 c07 c08 c09 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 =>
    have hid : dotB1_3 (subAlg (mulAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩ algQ3)
        (mulAlg algUC (phiAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩))) =
        c00 + (5 : ZMod 5) * ((-16 : ZMod 5) * c00 - (8 : ZMod 5) * c01 + (6 : ZMod 5) * c02 + c03 - (2 : ZMod 5) * c04 + (2 : ZMod 5) * c05 + (4 : ZMod 5) * c06 + c08 + (2 : ZMod 5) * c09 - (3 : ZMod 5) * c10 + (4 : ZMod 5) * c11 + c12 - c13 + (5 : ZMod 5) * c14 + c20 + c24 + c27 - c28 + c30) := by
      dsimp [dotB1_3, subAlg, mulAlg, phiAlg, algQ3, algUC]
      ring
    change _ = c00
    rw [hid, (by decide : (5 : ZMod 5) = 0), zero_mul, add_zero]

private theorem witness_B1_4 (H : Alg5) :
    dotB1_4 (subAlg (mulAlg H algQ4) (mulAlg algUC (phiAlg H))) = H.c00 := by
  cases H with
  | mk c00 c01 c02 c03 c04 c05 c06 c07 c08 c09 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 =>
    have hid : dotB1_4 (subAlg (mulAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩ algQ4)
        (mulAlg algUC (phiAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩))) =
        c00 + (5 : ZMod 5) * ((-13 : ZMod 5) * c00 - (8 : ZMod 5) * c01 + (6 : ZMod 5) * c02 + c03 - (2 : ZMod 5) * c04 + c05 + (3 : ZMod 5) * c06 + c08 + (2 : ZMod 5) * c09 - (3 : ZMod 5) * c10 + (5 : ZMod 5) * c11 + (2 : ZMod 5) * c12 - c13 + (5 : ZMod 5) * c14 + c20 + c24 + c27 - c28 + c30) := by
      dsimp [dotB1_4, subAlg, mulAlg, phiAlg, algQ4, algUC]
      ring
    change _ = c00
    rw [hid, (by decide : (5 : ZMod 5) = 0), zero_mul, add_zero]

theorem witness_B1 (r : Fin 5) (H : Alg5) :
    dotB1 r (subAlg (mulAlg H (algQ r)) (mulAlg algUC (phiAlg H))) = H.c00 := by
  fin_cases r
  · exact witness_B1_0 H
  · exact witness_B1_1 H
  · exact witness_B1_2 H
  · exact witness_B1_3 H
  · exact witness_B1_4 H

theorem witness_B2 (H : Alg5) :
    dotP5 (subAlg (mulAlg H algUT) (mulAlg algUC (phiAlg H))) = H.c00 := by
  cases H with
  | mk c00 c01 c02 c03 c04 c05 c06 c07 c08 c09 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 c29 c30 =>
    have hid : dotP5 (subAlg (mulAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩ algUT)
        (mulAlg algUC (phiAlg ⟨c00, c01, c02, c03, c04, c05, c06, c07, c08, c09, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩))) =
        c00 + (5 : ZMod 5) * (c00 + (14 : ZMod 5) * c02 + (2 : ZMod 5) * c03 + (4 : ZMod 5) * c04 + (7 : ZMod 5) * c05 + c06 - c07 + (2 : ZMod 5) * c08 + (4 : ZMod 5) * c09 - (2 : ZMod 5) * c10 + (5 : ZMod 5) * c11 - c13 + (4 : ZMod 5) * c14 + c20 + c24 + c27 - c28 + c30) := by
      dsimp [dotP5, subAlg, mulAlg, phiAlg, algUT, algUC]
      ring
    change _ = c00
    rw [hid, (by decide : (5 : ZMod 5) = 0), zero_mul, add_zero]

theorem dotB1_zero (r : Fin 5) : dotB1 r algZero = 0 := by
  revert r; decide +kernel

end TruncatedAlgebra
