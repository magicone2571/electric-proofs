import HNCert.Ring
import HNCert.Coloring

open HNCert

namespace HNCert.Certs.MoserSpindleR2

def numVertices : Nat := 7
def kColors : Nat := 3
def commonDenom : Int := 12
def denomSq : Int := 144

def verts : Array (List (List Int)) := #[
  [[0, 0, 0, 0], [0, 0, 0, 0]],
  [[0, -1, 3, 0], [3, 0, 0, 1]],
  [[0, 1, 3, 0], [3, 0, 0, -1]],
  [[0, 0, 6, 0], [6, 0, 0, 0]],
  [[0, -1, 3, 0], [-3, 0, 0, -1]],
  [[0, 1, 3, 0], [-3, 0, 0, 1]],
  [[0, 0, 6, 0], [-6, 0, 0, 0]]
]

def perm : Array Nat := #[4, 1, 0, 6, 3, 5, 2]
def invPerm : Array Nat := #[2, 1, 6, 4, 0, 5, 3]

def edges : List (Nat × Nat) := [
  (0, 1),
  (0, 2),
  (0, 4),
  (0, 5),
  (1, 2),
  (1, 3),
  (2, 3),
  (3, 6),
  (4, 5),
  (4, 6),
  (5, 6)
]

def lratSteps : List LratStep := [
  .add 41 [-20, -21] [40, 37, 36, 39, 5, 6, 32],
  .add 42 [-10, -3] [13, 10, 23, 26, 2, 3, 21],
  .add 43 [-3, 12] [10, 13, 42, 4, 24, 27, 2, 3, 20],
  .add 44 [-2, -21] [40, 37, 15, 18, 5, 6, 32],
  .add 45 [-11, -1] [11, 8, 24, 27, 2, 3, 22],
  .add 46 [-21] [31, 37, 40, 43, 44, 1, 14, 17, 5, 6, 33],
  .add 47 [-20, -1] [17, 14, 36, 39, 5, 6, 34],
  .add 48 [-1] [46, 8, 11, 45, 47, 7, 29, 4, 25, 28, 2, 3, 21],
  .add 49 [-7, 11, 5] [20, 26, 2, 4, 25],
  .add 50 [11, -2] [12, 9, 49, 3, 22, 28, 2, 4, 23],
  .add 51 [-2] [46, 15, 18, 50, 30, 7, 35, 38, 5, 6, 34],
  .add 52 [3] [51, 48, 1],
  .add 53 [-6] [52, 10],
  .add 54 [-9] [52, 13],
  .add 55 [-15] [52, 16],
  .add 56 [-18] [52, 19],
  .add 57 [-10] [52, 42],
  .add 58 [12] [52, 43],
  .add 59 [-19] [55, 56, 35, 38, 5, 6, 33],
  .add 60 [20] [59, 46, 7],
  .add 61 [-11] [60, 30],
  .add 62 [-14] [60, 36],
  .add 63 [-17] [60, 39],
  .add 64 [13] [62, 55, 5],
  .add 65 [16] [63, 56, 6],
  .add 66 [] [64, 65, 32]
]

theorem distinct_witness_ok : checkDistinctWitness verts perm invPerm = true := by decide

theorem vertices_distinct :
    ∀ i j, i < verts.size → j < verts.size → i ≠ j → verts[i]! ≠ verts[j]! :=
  checkDistinctWitness_sound distinct_witness_ok

def radicands : List Int := [3, 11]
theorem edges_unit_distance : checkMQEdges radicands denomSq verts edges = true := by decide

theorem non_edges_not_unit_distance : checkMQNonEdges radicands denomSq verts edges = true := by decide

theorem lrat_proof_ok : checkLratProof (coloringCNF numVertices kColors edges) lratSteps = true := by decide

theorem not_k_colorable : ¬ Colorable numVertices kColors edges :=
  not_colorable_of_lrat lrat_proof_ok

end HNCert.Certs.MoserSpindleR2
