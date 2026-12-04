import Dec01.AK4ZnFiniteChecks
import Dec01.AK4C2C3LeftChecks
import Dec01.AK4C2C3RightChecks

/-!
# Finite Core Tables for `AK(4)` (`n = 4`) Three-`T_4` (`C₂ * C₃`) (`Dec01.AK4FourMulFiniteChecks`)

Combines `Dec01.AK4C2C3LeftChecks` (`1,405` nodes) and `Dec01.AK4C2C3RightChecks` (`1,405` nodes)
at root pivot `1405` (`2,811` nodes total) to establish `c2c3_4_master_spec`, and re-exports
`Dec01.AK4ZnFiniteChecks` (`zn4_master_spec`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

namespace Dec01.AK4FourMulFiniteChecks

open Dec01.AK3FourMulFiniteChecks Dec01.AK4C2C3LeftChecks Dec01.AK4C2C3RightChecks
export Dec01.AK4ZnFiniteChecks (zn4_master_spec)

def c2c3_4_alts : List (List SylC) := [
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
]

private def mc1_c0 : List (List SylC) := [
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
]

private def mc1_c1 : List (List SylC) := [
  [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
]

private def mc1_c2 : List (List SylC) := [
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
]

private def mc1_c3 : List (List SylC) := [
  [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2],
  [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
]

private def mc1_c4 : List (List SylC) := [
  [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
]

def c2c3_4_mc1 : List (List SylC) :=
  mc1_c0 ++ (mc1_c1 ++ (mc1_c2 ++ (mc1_c3 ++ mc1_c4)))

abbrev c2c3_4_mc2 : List (List SylC) := c2c3_4_mc1

private def ms0_c0 : List (List SylC) := [
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
]

private def ms0_c1 : List (List SylC) := [
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
]

private def ms0_c2 : List (List SylC) := [
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
]

private def ms0_c3 : List (List SylC) := [
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
]

private def ms0_c4 : List (List SylC) := [
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
]

private def ms0_c5 : List (List SylC) := [
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
]

private def ms0_c6 : List (List SylC) := [
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
]

private def ms0_c7 : List (List SylC) := [
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
]

private def ms0_c8 : List (List SylC) := [
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
]

private theorem ms0_chunks_eq :
    ms0_c0 ++ (ms0_c1 ++ (ms0_c2 ++ (ms0_c3 ++ (ms0_c4 ++ (ms0_c5 ++ (ms0_c6 ++ (ms0_c7 ++ ms0_c8))))))) =
      c2c3_4_ms0 := rfl

private theorem c2c3_4_alts_cov_hold : HoldTrue (allList (fun V => memList eqWordC V c2c3_4_alts) (allAltWordsCFast 4)) := .mk rfl
private theorem c2c3_4_ms0_props_hold : HoldTrue (allList (fun X => andBool (eqWordC (redCFast X) X) (Nat.ble (lenC X) 22)) c2c3_4_ms0) := .mk rfl
private theorem c2c3_4_mc1_props_hold : HoldTrue (allList (fun X => andBool (eqWordC (redCFast X) X) (Nat.ble (lenC X) 22)) c2c3_4_mc1) := .mk rfl

private theorem c2c3_4_stageM0_hold : HoldTrue (allList (fun U => strictRedConjC [] U (fun M => memList eqWordC M c2c3_4_ms0)) c2c3_4_alts) := .mk rfl
private theorem c2c3_4_stageMc1_hold : HoldTrue (allList (fun U => strictRedConjC [.c1] U (fun M => orBool (memList eqWordC M c2c3_4_ms0) (memList eqWordC M c2c3_4_mc1))) c2c3_4_alts) := .mk rfl
private theorem c2c3_4_stageMc2_hold : HoldTrue (allList (fun U => strictRedConjC [.c2] U (fun M => orBool (memList eqWordC M c2c3_4_ms0) (memList eqWordC M c2c3_4_mc1))) c2c3_4_alts) := .mk rfl

def c2c3_4_tree : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    c2c3_4_left_tree
    c2c3_4_right_tree)

private theorem c2c3_4_piv_ok_1405 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl

theorem c2c3_4_tree_ok : allBTree c2c3_4_checkP c2c3_4_tree = true :=
  holdTrue_elim (allBTree_node_hold c2c3_4_piv_ok_1405 c2c3_4_left_tree_hold c2c3_4_right_tree_hold)

private theorem orBool_elim {a b : Bool} (h : orBool a b = true) : a = true ∨ b = true := by
  rw [orBool_eq_or, Bool.or_eq_true] at h; exact h

private theorem allList_append_true {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), allList p xs = true → allList p ys = true → allList p (xs ++ ys) = true
  | [], _, _, hy => hy
  | x :: xs, ys, hx, hy => by
      change andBool (p x) (allList p xs) = true at hx
      change andBool (p x) (allList p (xs ++ ys)) = true
      rw [andBool_eq_and] at hx ⊢
      exact and2_true (and_left_true hx) (allList_append_true p xs ys (and_right_true hx) hy)

private theorem pairInTree_cat {t : BTree (List SylC)} {xs₁ xs₂ ys : List (List SylC)}
    (h₁ : HoldTrue (c2c3_pairInTree t xs₁ ys)) (h₂ : HoldTrue (c2c3_pairInTree t xs₂ ys)) :
    HoldTrue (c2c3_pairInTree t (xs₁ ++ xs₂) ys) :=
  .mk (allList_append_true _ xs₁ xs₂ (holdTrue_elim h₁) (holdTrue_elim h₂))

-- Chunked `(ms0, ms0)` (`9 × 4 × 36 = 144` lookups per `.mk rfl` chunk)
private theorem p00_0 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c0 c2c3_4_ms0) := .mk rfl
private theorem p00_1 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c1 c2c3_4_ms0) := .mk rfl
private theorem p00_2 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c2 c2c3_4_ms0) := .mk rfl
private theorem p00_3 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c3 c2c3_4_ms0) := .mk rfl
private theorem p00_4 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c4 c2c3_4_ms0) := .mk rfl
private theorem p00_5 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c5 c2c3_4_ms0) := .mk rfl
private theorem p00_6 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c6 c2c3_4_ms0) := .mk rfl
private theorem p00_7 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c7 c2c3_4_ms0) := .mk rfl
private theorem p00_8 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c8 c2c3_4_ms0) := .mk rfl

private theorem c2c3_4_stageP_00_hold : HoldTrue (c2c3_pairInTree c2c3_4_tree c2c3_4_ms0 c2c3_4_ms0) := by
  rw [← ms0_chunks_eq]
  exact pairInTree_cat p00_0 (pairInTree_cat p00_1 (pairInTree_cat p00_2 (pairInTree_cat p00_3
    (pairInTree_cat p00_4 (pairInTree_cat p00_5 (pairInTree_cat p00_6 (pairInTree_cat p00_7 p00_8)))))))

-- Chunked `(mc1, ms0)` (`≤ 4 × 36 = 144` lookups per `.mk rfl` chunk)
private theorem p10_0 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c0 c2c3_4_ms0) := .mk rfl
private theorem p10_1 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c1 c2c3_4_ms0) := .mk rfl
private theorem p10_2 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c2 c2c3_4_ms0) := .mk rfl
private theorem p10_3 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c3 c2c3_4_ms0) := .mk rfl
private theorem p10_4 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c4 c2c3_4_ms0) := .mk rfl

private theorem c2c3_4_stageP_10_hold : HoldTrue (c2c3_pairInTree c2c3_4_tree c2c3_4_mc1 c2c3_4_ms0) :=
  pairInTree_cat p10_0 (pairInTree_cat p10_1 (pairInTree_cat p10_2 (pairInTree_cat p10_3 p10_4)))

-- Chunked `(ms0, mc1)` (`4 × 18 = 72` lookups per `.mk rfl` chunk)
private theorem p01_0 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c0 c2c3_4_mc1) := .mk rfl
private theorem p01_1 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c1 c2c3_4_mc1) := .mk rfl
private theorem p01_2 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c2 c2c3_4_mc1) := .mk rfl
private theorem p01_3 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c3 c2c3_4_mc1) := .mk rfl
private theorem p01_4 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c4 c2c3_4_mc1) := .mk rfl
private theorem p01_5 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c5 c2c3_4_mc1) := .mk rfl
private theorem p01_6 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c6 c2c3_4_mc1) := .mk rfl
private theorem p01_7 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c7 c2c3_4_mc1) := .mk rfl
private theorem p01_8 : HoldTrue (c2c3_pairInTree c2c3_4_tree ms0_c8 c2c3_4_mc1) := .mk rfl

private theorem c2c3_4_stageP_01_hold : HoldTrue (c2c3_pairInTree c2c3_4_tree c2c3_4_ms0 c2c3_4_mc1) := by
  rw [← ms0_chunks_eq]
  exact pairInTree_cat p01_0 (pairInTree_cat p01_1 (pairInTree_cat p01_2 (pairInTree_cat p01_3
    (pairInTree_cat p01_4 (pairInTree_cat p01_5 (pairInTree_cat p01_6 (pairInTree_cat p01_7 p01_8)))))))

-- Chunked `(mc1, mc1)` (`≤ 4 × 18 = 72` lookups per `.mk rfl` chunk)
private theorem p11_0 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c0 c2c3_4_mc1) := .mk rfl
private theorem p11_1 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c1 c2c3_4_mc1) := .mk rfl
private theorem p11_2 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c2 c2c3_4_mc1) := .mk rfl
private theorem p11_3 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c3 c2c3_4_mc1) := .mk rfl
private theorem p11_4 : HoldTrue (c2c3_pairInTree c2c3_4_tree mc1_c4 c2c3_4_mc1) := .mk rfl

private theorem c2c3_4_stageP_11_hold : HoldTrue (c2c3_pairInTree c2c3_4_tree c2c3_4_mc1 c2c3_4_mc1) :=
  pairInTree_cat p11_0 (pairInTree_cat p11_1 (pairInTree_cat p11_2 (pairInTree_cat p11_3 p11_4)))

theorem c2c3_4_master_spec {V W U C₁ C₂ : List SylC}
    (hV : V ∈ allAltWordsCFast 4)
    (hW : W ∈ allAltWordsCFast 4)
    (hU : U ∈ allAltWordsCFast 4)
    (hCoats : (C₁ = [] ∧ C₂ = []) ∨ (C₁ = [.c1] ∧ C₂ = []) ∨ (C₁ = [.c2] ∧ C₂ = []) ∨
              (C₁ = [.c1] ∧ C₂ = [.c2]) ∨ (C₁ = [.c2] ∧ C₂ = [.c1])) :
    let F₁ := redCFast (C₁ ++ V ++ revInvCFast C₁)
    let F₂ := redCFast (C₂ ++ W ++ revInvCFast C₂)
    let F₃ := redCFast ([] ++ U ++ revInvCFast [])
    okFinalC2C3_4 (cycRedSylCFast (redCFast (redCFast (F₁ ++ F₂) ++ F₃))) = true := by
  intro F₁ F₂ F₃
  have hV' : V ∈ c2c3_4_alts := memList_mem eqWordC_sound (allList_mem (fun X => memList eqWordC X c2c3_4_alts) (holdTrue_elim c2c3_4_alts_cov_hold) hV)
  have hW' : W ∈ c2c3_4_alts := memList_mem eqWordC_sound (allList_mem (fun X => memList eqWordC X c2c3_4_alts) (holdTrue_elim c2c3_4_alts_cov_hold) hW)
  have hU' : U ∈ c2c3_4_alts := memList_mem eqWordC_sound (allList_mem (fun X => memList eqWordC X c2c3_4_alts) (holdTrue_elim c2c3_4_alts_cov_hold) hU)
  have hF₃b := allList_mem _ (holdTrue_elim c2c3_4_stageM0_hold) hU'; rw [strictRedConjC_eq] at hF₃b
  have hF₃m : F₃ ∈ c2c3_4_ms0 := memList_mem eqWordC_sound hF₃b
  rcases hCoats with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hF₁b := allList_mem _ (holdTrue_elim c2c3_4_stageM0_hold) hV'; rw [strictRedConjC_eq] at hF₁b
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_4_stageM0_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_00_hold)
      (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
      (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁o := allList_mem _ (holdTrue_elim c2c3_4_stageMc1_hold) hV'; rw [strictRedConjC_eq] at hF₁o
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_4_stageM0_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    rcases orBool_elim hF₁o with hF₁b | hF₁b
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_00_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_10_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁o := allList_mem _ (holdTrue_elim c2c3_4_stageMc2_hold) hV'; rw [strictRedConjC_eq] at hF₁o
    have hF₂b := allList_mem _ (holdTrue_elim c2c3_4_stageM0_hold) hW'; rw [strictRedConjC_eq] at hF₂b
    rcases orBool_elim hF₁o with hF₁b | hF₁b
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_00_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_10_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁o := allList_mem _ (holdTrue_elim c2c3_4_stageMc1_hold) hV'; rw [strictRedConjC_eq] at hF₁o
    have hF₂o := allList_mem _ (holdTrue_elim c2c3_4_stageMc2_hold) hW'; rw [strictRedConjC_eq] at hF₂o
    rcases orBool_elim hF₁o with hF₁b | hF₁b <;> rcases orBool_elim hF₂o with hF₂b | hF₂b
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_00_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_01_hold)
        (holdTrue_elim c2c3_4_mc1_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_10_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_11_hold)
        (holdTrue_elim c2c3_4_mc1_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
  · have hF₁o := allList_mem _ (holdTrue_elim c2c3_4_stageMc2_hold) hV'; rw [strictRedConjC_eq] at hF₁o
    have hF₂o := allList_mem _ (holdTrue_elim c2c3_4_stageMc1_hold) hW'; rw [strictRedConjC_eq] at hF₂o
    rcases orBool_elim hF₁o with hF₁b | hF₁b <;> rcases orBool_elim hF₂o with hF₂b | hF₂b
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_00_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_01_hold)
        (holdTrue_elim c2c3_4_mc1_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_10_hold)
        (holdTrue_elim c2c3_4_ms0_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m
    · exact c2c3_pair_sound okFinalC2C3_4Fast_eq c2c3_4_ms0 c2c3_4_tree_ok (holdTrue_elim c2c3_4_stageP_11_hold)
        (holdTrue_elim c2c3_4_mc1_props_hold) (holdTrue_elim c2c3_4_ms0_props_hold)
        (memList_mem eqWordC_sound hF₁b) (memList_mem eqWordC_sound hF₂b) hF₃m

end Dec01.AK4FourMulFiniteChecks
