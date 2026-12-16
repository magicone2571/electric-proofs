import HNCert.Ring
import HNCert.Coloring
import HNCert.Fractional

namespace HNCert.Certs.Chif22R2

open HNCert

set_option maxRecDepth 400000
set_option maxHeartbeats 4000000

def d1Val : Int := 3
def d2Val : Int := 11
def denomSqVal : Int := 144

def vertsList : List (List (List Int)) := [
  [[0, 1, -1, 0], [-1, 0, 0, -1]],
  [[0, -5, -1, 0], [5, 0, 0, -1]],
  [[0, 6, -4, 0], [2, 0, 0, 0]],
  [[0, 6, -2, 0], [-8, 0, 0, 0]],
  [[0, 0, -2, 0], [-2, 0, 0, 0]],
  [[0, 7, -1, 0], [5, 0, 0, -1]],
  [[0, 1, -1, 0], [11, 0, 0, -1]],
  [[0, 6, 0, 0], [-18, 0, 0, 0]],
  [[0, 7, -1, 0], [-7, 0, 0, -1]],
  [[0, 0, 0, 0], [-12, 0, 0, 0]],
  [[0, 5, -1, 0], [5, 0, 0, 1]],
  [[0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, 0, -2, 0], [10, 0, 0, 0]],
  [[0, 5, -1, 0], [-7, 0, 0, 1]],
  [[0, 1, -3, 0], [-3, 0, 0, -1]],
  [[0, 1, -1, 0], [-13, 0, 0, -1]],
  [[0, -5, -1, 0], [-7, 0, 0, -1]],
  [[0, 6, 0, 0], [-6, 0, 0, 0]],
  [[0, 11, -1, 0], [-1, 0, 0, 1]],
  [[0, 2, 0, 0], [0, 0, 0, -2]],
  [[0, 6, -2, 0], [4, 0, 0, 0]],
  [[0, -1, -1, 0], [-1, 0, 0, 1]]
]
def vertsArr : Array (List (List Int)) := vertsList.toArray
def permArr : Array Nat := #[16, 1, 21, 4, 12, 9, 11, 14, 15, 0, 6, 19, 13, 10, 2, 3, 20, 7, 17, 8, 5, 18]
def invArr : Array Nat := #[9, 1, 14, 15, 3, 20, 10, 17, 19, 5, 13, 6, 4, 12, 7, 8, 0, 18, 21, 11, 16, 2]
def edgesList : List (Nat × Nat) := [(0, 1), (0, 5), (0, 6), (0, 8), (0, 15), (0, 16), (0, 17), (0, 20), (0, 21), (1, 6), (1, 11), (1, 12), (1, 16), (2, 3), (2, 5), (2, 10), (2, 14), (3, 4), (3, 7), (3, 14), (3, 15), (3, 20), (4, 9), (4, 12), (4, 13), (4, 16), (4, 20), (5, 6), (5, 8), (5, 10), (5, 19), (7, 9), (7, 15), (7, 17), (8, 13), (8, 15), (9, 11), (9, 13), (9, 16), (9, 17), (10, 11), (10, 12), (10, 13), (10, 18), (10, 21), (11, 12), (11, 14), (11, 17), (11, 19), (12, 20), (13, 18), (13, 21), (14, 15), (14, 19), (15, 16), (17, 18), (17, 20), (18, 20)]
def colors4Arr : Array Nat := #[0, 1, 0, 1, 0, 1, 2, 0, 2, 1, 2, 0, 3, 3, 2, 3, 2, 3, 0, 3, 2, 1]
def lratSteps : List LratStep := [
  .add 197 [-65, -66] [178, 157, 156, 177, 11, 14, 149],
  .add 198 [-62, 54, 3] [45, 192, 1, 18, 41],
  .add 199 [-57, 3] [190, 196, 198, 21, 44, 191, 1, 18, 42],
  .add 200 [-55, -66] [178, 157, 152, 173, 11, 14, 150],
  .add 201 [-66] [49, 157, 178, 199, 200, 19, 153, 174, 11, 14, 149],
  .add 202 [-52, 2, 62] [41, 191, 1, 21, 46],
  .add 203 [2, -56] [195, 189, 202, 18, 43, 193, 1, 21, 44],
  .add 204 [-56] [201, 153, 174, 203, 48, 22, 155, 176, 11, 14, 151],
  .add 205 [-65, -55] [173, 152, 156, 177, 11, 14, 151],
  .add 206 [-63, -55] [201, 205, 22, 47, 188, 46, 193, 1, 18, 42],
  .add 207 [-55] [201, 188, 194, 205, 22, 47, 206, 21, 45, 192, 1, 18, 43],
  .add 208 [57] [207, 204, 19],
  .add 209 [-33] [208, 154],
  .add 210 [-42] [208, 175],
  .add 211 [-54] [208, 190],
  .add 212 [-63] [208, 196],
  .add 213 [3] [208, 199],
  .add 214 [-6] [213, 25],
  .add 215 [-18] [213, 28],
  .add 216 [-21] [213, 31],
  .add 217 [-27] [213, 34],
  .add 218 [-48] [213, 37],
  .add 219 [-51] [213, 40],
  .add 220 [-64] [209, 210, 155, 176, 11, 14, 150],
  .add 221 [65] [220, 201, 22],
  .add 222 [-32] [221, 156],
  .add 223 [-41] [221, 177],
  .add 224 [31] [222, 209, 11],
  .add 225 [40] [223, 210, 14],
  .add 226 [-7] [224, 68],
  .add 227 [-16] [224, 110],
  .add 228 [-37] [224, 146],
  .add 229 [] [224, 225, 149]
]
def primalClasses : List (List Nat × Nat) := [
  ([0, 3, 11, 13], 1),
  ([0, 3, 9, 10, 19], 10),
  ([0, 3, 9, 12, 18, 19], 3),
  ([0, 2, 4, 7, 11, 18], 15),
  ([0, 7, 12, 13, 14], 4),
  ([1, 4, 5, 7, 14, 18, 21], 3),
  ([1, 4, 5, 15, 17, 21], 7),
  ([1, 5, 9, 15, 18, 21], 4),
  ([1, 5, 9, 15, 20, 21], 1),
  ([1, 8, 9, 10, 14, 20], 15),
  ([1, 2, 13, 15, 19, 20], 3),
  ([3, 6, 8, 12, 16, 17, 19, 21], 10),
  ([3, 5, 12, 13, 16, 17], 6),
  ([5, 11, 13, 15, 20], 3),
  ([2, 4, 6, 11, 15, 18, 21], 8),
  ([5, 7, 11, 13, 16, 20], 3),
  ([6, 7, 8, 10, 14, 16, 20], 8),
  ([3, 5, 11, 13, 16], 3),
  ([2, 6, 12, 13, 15, 17, 19], 7),
  ([5, 12, 13, 14, 16, 17], 3)
]
def dualWeights : Array Nat := #[4, 2, 1, 2, 2, 2, 1, 1, 2, 2, 2, 2, 1, 3, 2, 3, 2, 1, 1, 1, 1, 1]

theorem vertices_distinct :
    ∀ i j, i < vertsArr.size → j < vertsArr.size → i ≠ j → vertsArr[i]! ≠ vertsArr[j]! :=
  checkDistinctWitness_sound (verts := vertsArr) (perm := permArr) (inv := invArr) (by decide)

theorem edges_and_non_edges_exact :
    (∀ p ∈ edgesList, p.1 < p.2 ∧ p.2 < vertsList.length ∧ mqNormSq2Eq d1Val d2Val denomSqVal vertsList[p.1]! vertsList[p.2]! = true) ∧
    (∀ i j, i < j → j < vertsList.length → (i, j) ∉ edgesList → mqNormSq2Eq d1Val d2Val denomSqVal vertsList[i]! vertsList[j]! = false) :=
  checkMQPairwise2_sound (d1 := d1Val) (d2 := d2Val) (denomSq := denomSqVal) (verts := vertsList) (edges := edgesList) (by decide)

theorem not_3_colorable : ¬ Colorable 22 3 edgesList :=
  not_colorable_of_lrat (n := 22) (k := 3) (edges := edgesList) (steps := lratSteps) (by decide)

theorem upper_4_colorable : Colorable 22 4 edgesList :=
  checkColoring_sound (n := 22) (k := 4) (edges := edgesList) (colors := colors4Arr) (by decide)

theorem primal_frac_39_11 :
    ValidFracColoring 22 33 edgesList primalClasses ∧ fracTotalWeight primalClasses = 117 :=
  checkFracColoring_sound (n := 22) (D := 33) (targetNum := 117) (edges := edgesList) (classes := primalClasses) (by decide)

theorem dual_wmis_le_11 :
    ∀ S : List Nat, ValidIndepSet 22 edgesList S → S.Nodup → listWeight dualWeights S ≤ 11 :=
  checkDualWmis_sound (n := 22) (edges := edgesList) (weights := dualWeights) (limit := 11) (by decide)

theorem chi_f_lower_bound_39_11 :
    ∀ (D' : Nat) (classes' : List (List Nat × Nat)),
      ValidFracColoring 22 D' edgesList classes' → 39 * D' ≤ 11 * fracTotalWeight classes' := by
  intro D' classes' hfc
  have hsum : ((List.range 22).foldl (fun acc v => acc + dualWeights[v]!) 0) = 39 := by decide
  have hdl := dual_chif_lower_bound dual_wmis_le_11 hfc
  rwa [hsum] at hdl

#print axioms vertices_distinct
#print axioms edges_and_non_edges_exact
#print axioms not_3_colorable
#print axioms upper_4_colorable
#print axioms primal_frac_39_11
#print axioms dual_wmis_le_11
#print axioms chi_f_lower_bound_39_11

end HNCert.Certs.Chif22R2
