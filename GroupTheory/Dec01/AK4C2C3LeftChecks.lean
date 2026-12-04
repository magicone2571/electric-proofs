import Dec01.AK3FourMulFiniteChecks

/-!
# Left Subtree Finite Checks (`1,405` Nodes) for `AK(4)` Three-`T_4` (`C₂ * C₃`) (`Dec01.AK4C2C3LeftChecks`)

First half (`sub_0..255`, `1,405` reduced pair `P` nodes) of the `AK(4)` (`n = 4`) `C₂ * C₃`
bounded-coat B-tree table (`c2c3_4_left_tree_hold`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

namespace Dec01.AK4C2C3LeftChecks

open Dec01.AK3FourMulFiniteChecks

def c2c3_4_ms0 : List (List SylC) := [
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2],
  [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a],
  [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
]

def c2c3_4_checkP (P : List SylC) : Bool :=
  andBool (Nat.ble (lenC P) 40) (checkKRotFastC okFinalC2C3_4Fast c2c3_4_ms0 P)

def c2c3_4_sub_0 : BTree (List SylC) :=
  (.node [.c1]
    (.node []
      .leaf
      .leaf)
    (.node [.c2]
      .leaf
      (.node [.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_1 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_2 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_3 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_4 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_5 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_6 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_7 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_8 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_9 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_10 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_11 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_12 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_13 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_14 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_15 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_16 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_17 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_18 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_19 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_20 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_21 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_22 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_23 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_24 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_25 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_26 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_27 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_28 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_29 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_30 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_31 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_32 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_33 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_34 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_35 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_36 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_37 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_38 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_39 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_40 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_41 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_42 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_43 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_44 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_45 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_46 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_47 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_48 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_49 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_50 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_51 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_52 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_53 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_54 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_55 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_56 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_57 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_58 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_59 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_60 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_61 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_62 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_63 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_64 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_65 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_66 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_67 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_68 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_69 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_70 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_71 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_72 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_73 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_74 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_75 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_76 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_77 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_78 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_79 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_80 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_81 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_82 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_83 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_84 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_85 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_86 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_87 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_88 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_89 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_90 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_91 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_92 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_93 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_94 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_95 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_96 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_97 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_98 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_99 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_100 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_101 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_102 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_103 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_104 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_105 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_106 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_107 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_108 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_109 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_110 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_111 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_112 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_113 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_114 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_115 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_116 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_117 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_118 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_119 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_120 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_121 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_122 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_123 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_124 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_125 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_126 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_127 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_128 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_129 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_130 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_131 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_132 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_133 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_134 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_135 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_136 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_137 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_138 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_139 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_140 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_141 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_142 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_143 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_144 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_145 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_146 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_147 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_148 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_149 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_150 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_151 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_152 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_153 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_154 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_155 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_156 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_157 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_158 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_159 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_160 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_161 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_162 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_163 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_164 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_165 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_166 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_167 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_168 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_169 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_170 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_171 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_172 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_173 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_174 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_175 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_176 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_177 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_178 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_179 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_180 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_181 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_182 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_183 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_184 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_185 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_186 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_187 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_188 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_189 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_190 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_191 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_192 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_193 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_194 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_195 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_196 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_197 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_198 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_199 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_200 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_201 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_202 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_203 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_204 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_205 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_206 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_207 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_208 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_209 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_210 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_211 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_212 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_213 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_214 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_215 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_216 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_217 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_218 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_219 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_220 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_221 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_222 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_223 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_224 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_225 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_226 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_227 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_228 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_229 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_230 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_231 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_232 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_233 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_234 : BTree (List SylC) :=
  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_235 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_236 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_237 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_238 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_239 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_240 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_241 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_242 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_243 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_244 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_245 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_246 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_247 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_248 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_249 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_250 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_251 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_252 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_253 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_254 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_255 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_left_tree : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
          (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
            (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a]
                  (.node [.a,.c2,.a]
                    c2c3_4_sub_0
                    c2c3_4_sub_1)
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_2
                    c2c3_4_sub_3))
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_4
                    c2c3_4_sub_5)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_6
                    c2c3_4_sub_7)))
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_8
                    c2c3_4_sub_9)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_10
                    c2c3_4_sub_11))
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_12
                    c2c3_4_sub_13)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                    c2c3_4_sub_14
                    c2c3_4_sub_15))))
            (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_16
                    c2c3_4_sub_17)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_18
                    c2c3_4_sub_19))
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_20
                    c2c3_4_sub_21)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_22
                    c2c3_4_sub_23)))
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_24
                    c2c3_4_sub_25)
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_26
                    c2c3_4_sub_27))
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_28
                    c2c3_4_sub_29)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_30
                    c2c3_4_sub_31)))))
          (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
            (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_32
                    c2c3_4_sub_33)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_34
                    c2c3_4_sub_35))
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_36
                    c2c3_4_sub_37)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_38
                    c2c3_4_sub_39)))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_40
                    c2c3_4_sub_41)
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_42
                    c2c3_4_sub_43))
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_44
                    c2c3_4_sub_45)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_46
                    c2c3_4_sub_47))))
            (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_48
                    c2c3_4_sub_49)
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_50
                    c2c3_4_sub_51))
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_52
                    c2c3_4_sub_53)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_54
                    c2c3_4_sub_55)))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_56
                    c2c3_4_sub_57)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_58
                    c2c3_4_sub_59))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_60
                    c2c3_4_sub_61)
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_62
                    c2c3_4_sub_63))))))
        (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
          (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
            (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_64
                    c2c3_4_sub_65)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_66
                    c2c3_4_sub_67))
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_68
                    c2c3_4_sub_69)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_70
                    c2c3_4_sub_71)))
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_72
                    c2c3_4_sub_73)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_74
                    c2c3_4_sub_75))
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_76
                    c2c3_4_sub_77)
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_78
                    c2c3_4_sub_79))))
            (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_80
                    c2c3_4_sub_81)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_82
                    c2c3_4_sub_83))
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_84
                    c2c3_4_sub_85)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_86
                    c2c3_4_sub_87)))
              (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_88
                    c2c3_4_sub_89)
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_90
                    c2c3_4_sub_91))
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_92
                    c2c3_4_sub_93)
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                    c2c3_4_sub_94
                    c2c3_4_sub_95)))))
          (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
            (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_96
                    c2c3_4_sub_97)
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_98
                    c2c3_4_sub_99))
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_100
                    c2c3_4_sub_101)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_102
                    c2c3_4_sub_103)))
              (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_104
                    c2c3_4_sub_105)
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_106
                    c2c3_4_sub_107))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_108
                    c2c3_4_sub_109)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_110
                    c2c3_4_sub_111))))
            (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_112
                    c2c3_4_sub_113)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_114
                    c2c3_4_sub_115))
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_116
                    c2c3_4_sub_117)
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_118
                    c2c3_4_sub_119)))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_120
                    c2c3_4_sub_121)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_122
                    c2c3_4_sub_123))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_124
                    c2c3_4_sub_125)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_126
                    c2c3_4_sub_127)))))))
      (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
          (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
            (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_128
                    c2c3_4_sub_129)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_130
                    c2c3_4_sub_131))
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_132
                    c2c3_4_sub_133)
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_134
                    c2c3_4_sub_135)))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_136
                    c2c3_4_sub_137)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_138
                    c2c3_4_sub_139))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_140
                    c2c3_4_sub_141)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_142
                    c2c3_4_sub_143))))
            (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_144
                    c2c3_4_sub_145)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_146
                    c2c3_4_sub_147))
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_148
                    c2c3_4_sub_149)
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                    c2c3_4_sub_150
                    c2c3_4_sub_151)))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_152
                    c2c3_4_sub_153)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_154
                    c2c3_4_sub_155))
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_156
                    c2c3_4_sub_157)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_158
                    c2c3_4_sub_159)))))
          (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
            (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_160
                    c2c3_4_sub_161)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_162
                    c2c3_4_sub_163))
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_164
                    c2c3_4_sub_165)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_166
                    c2c3_4_sub_167)))
              (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_168
                    c2c3_4_sub_169)
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_170
                    c2c3_4_sub_171))
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_172
                    c2c3_4_sub_173)
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_174
                    c2c3_4_sub_175))))
            (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
              (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_176
                    c2c3_4_sub_177)
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_178
                    c2c3_4_sub_179))
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_180
                    c2c3_4_sub_181)
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_182
                    c2c3_4_sub_183)))
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_184
                    c2c3_4_sub_185)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_186
                    c2c3_4_sub_187))
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_188
                    c2c3_4_sub_189)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_190
                    c2c3_4_sub_191))))))
        (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
          (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
            (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_192
                    c2c3_4_sub_193)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_194
                    c2c3_4_sub_195))
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_196
                    c2c3_4_sub_197)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_198
                    c2c3_4_sub_199)))
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_200
                    c2c3_4_sub_201)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_202
                    c2c3_4_sub_203))
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_204
                    c2c3_4_sub_205)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_206
                    c2c3_4_sub_207))))
            (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
              (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_208
                    c2c3_4_sub_209)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_210
                    c2c3_4_sub_211))
                (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                    c2c3_4_sub_212
                    c2c3_4_sub_213)
                  (.node [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                    c2c3_4_sub_214
                    c2c3_4_sub_215)))
              (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_216
                    c2c3_4_sub_217)
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_218
                    c2c3_4_sub_219))
                (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_220
                    c2c3_4_sub_221)
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_222
                    c2c3_4_sub_223)))))
          (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
            (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
              (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_224
                    c2c3_4_sub_225)
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_226
                    c2c3_4_sub_227))
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_228
                    c2c3_4_sub_229)
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_230
                    c2c3_4_sub_231)))
              (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_232
                    c2c3_4_sub_233)
                  (.node [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_234
                    c2c3_4_sub_235))
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_236
                    c2c3_4_sub_237)
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_238
                    c2c3_4_sub_239))))
            (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
              (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_240
                    c2c3_4_sub_241)
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_242
                    c2c3_4_sub_243))
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  (.node [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_244
                    c2c3_4_sub_245)
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_246
                    c2c3_4_sub_247)))
              (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                    c2c3_4_sub_248
                    c2c3_4_sub_249)
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_250
                    c2c3_4_sub_251))
                (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_252
                    c2c3_4_sub_253)
                  (.node [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_254
                    c2c3_4_sub_255))))))))

private theorem c2c3_4_sub_ok_0 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_0) := .mk rfl
private theorem c2c3_4_sub_ok_1 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_1) := .mk rfl
private theorem c2c3_4_sub_ok_2 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_2) := .mk rfl
private theorem c2c3_4_sub_ok_3 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_3) := .mk rfl
private theorem c2c3_4_sub_ok_4 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_4) := .mk rfl
private theorem c2c3_4_sub_ok_5 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_5) := .mk rfl
private theorem c2c3_4_sub_ok_6 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_6) := .mk rfl
private theorem c2c3_4_sub_ok_7 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_7) := .mk rfl
private theorem c2c3_4_sub_ok_8 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_8) := .mk rfl
private theorem c2c3_4_sub_ok_9 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_9) := .mk rfl
private theorem c2c3_4_sub_ok_10 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_10) := .mk rfl
private theorem c2c3_4_sub_ok_11 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_11) := .mk rfl
private theorem c2c3_4_sub_ok_12 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_12) := .mk rfl
private theorem c2c3_4_sub_ok_13 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_13) := .mk rfl
private theorem c2c3_4_sub_ok_14 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_14) := .mk rfl
private theorem c2c3_4_sub_ok_15 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_15) := .mk rfl
private theorem c2c3_4_sub_ok_16 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_16) := .mk rfl
private theorem c2c3_4_sub_ok_17 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_17) := .mk rfl
private theorem c2c3_4_sub_ok_18 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_18) := .mk rfl
private theorem c2c3_4_sub_ok_19 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_19) := .mk rfl
private theorem c2c3_4_sub_ok_20 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_20) := .mk rfl
private theorem c2c3_4_sub_ok_21 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_21) := .mk rfl
private theorem c2c3_4_sub_ok_22 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_22) := .mk rfl
private theorem c2c3_4_sub_ok_23 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_23) := .mk rfl
private theorem c2c3_4_sub_ok_24 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_24) := .mk rfl
private theorem c2c3_4_sub_ok_25 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_25) := .mk rfl
private theorem c2c3_4_sub_ok_26 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_26) := .mk rfl
private theorem c2c3_4_sub_ok_27 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_27) := .mk rfl
private theorem c2c3_4_sub_ok_28 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_28) := .mk rfl
private theorem c2c3_4_sub_ok_29 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_29) := .mk rfl
private theorem c2c3_4_sub_ok_30 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_30) := .mk rfl
private theorem c2c3_4_sub_ok_31 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_31) := .mk rfl
private theorem c2c3_4_sub_ok_32 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_32) := .mk rfl
private theorem c2c3_4_sub_ok_33 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_33) := .mk rfl
private theorem c2c3_4_sub_ok_34 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_34) := .mk rfl
private theorem c2c3_4_sub_ok_35 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_35) := .mk rfl
private theorem c2c3_4_sub_ok_36 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_36) := .mk rfl
private theorem c2c3_4_sub_ok_37 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_37) := .mk rfl
private theorem c2c3_4_sub_ok_38 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_38) := .mk rfl
private theorem c2c3_4_sub_ok_39 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_39) := .mk rfl
private theorem c2c3_4_sub_ok_40 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_40) := .mk rfl
private theorem c2c3_4_sub_ok_41 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_41) := .mk rfl
private theorem c2c3_4_sub_ok_42 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_42) := .mk rfl
private theorem c2c3_4_sub_ok_43 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_43) := .mk rfl
private theorem c2c3_4_sub_ok_44 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_44) := .mk rfl
private theorem c2c3_4_sub_ok_45 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_45) := .mk rfl
private theorem c2c3_4_sub_ok_46 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_46) := .mk rfl
private theorem c2c3_4_sub_ok_47 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_47) := .mk rfl
private theorem c2c3_4_sub_ok_48 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_48) := .mk rfl
private theorem c2c3_4_sub_ok_49 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_49) := .mk rfl
private theorem c2c3_4_sub_ok_50 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_50) := .mk rfl
private theorem c2c3_4_sub_ok_51 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_51) := .mk rfl
private theorem c2c3_4_sub_ok_52 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_52) := .mk rfl
private theorem c2c3_4_sub_ok_53 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_53) := .mk rfl
private theorem c2c3_4_sub_ok_54 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_54) := .mk rfl
private theorem c2c3_4_sub_ok_55 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_55) := .mk rfl
private theorem c2c3_4_sub_ok_56 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_56) := .mk rfl
private theorem c2c3_4_sub_ok_57 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_57) := .mk rfl
private theorem c2c3_4_sub_ok_58 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_58) := .mk rfl
private theorem c2c3_4_sub_ok_59 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_59) := .mk rfl
private theorem c2c3_4_sub_ok_60 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_60) := .mk rfl
private theorem c2c3_4_sub_ok_61 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_61) := .mk rfl
private theorem c2c3_4_sub_ok_62 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_62) := .mk rfl
private theorem c2c3_4_sub_ok_63 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_63) := .mk rfl
private theorem c2c3_4_sub_ok_64 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_64) := .mk rfl
private theorem c2c3_4_sub_ok_65 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_65) := .mk rfl
private theorem c2c3_4_sub_ok_66 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_66) := .mk rfl
private theorem c2c3_4_sub_ok_67 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_67) := .mk rfl
private theorem c2c3_4_sub_ok_68 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_68) := .mk rfl
private theorem c2c3_4_sub_ok_69 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_69) := .mk rfl
private theorem c2c3_4_sub_ok_70 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_70) := .mk rfl
private theorem c2c3_4_sub_ok_71 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_71) := .mk rfl
private theorem c2c3_4_sub_ok_72 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_72) := .mk rfl
private theorem c2c3_4_sub_ok_73 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_73) := .mk rfl
private theorem c2c3_4_sub_ok_74 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_74) := .mk rfl
private theorem c2c3_4_sub_ok_75 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_75) := .mk rfl
private theorem c2c3_4_sub_ok_76 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_76) := .mk rfl
private theorem c2c3_4_sub_ok_77 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_77) := .mk rfl
private theorem c2c3_4_sub_ok_78 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_78) := .mk rfl
private theorem c2c3_4_sub_ok_79 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_79) := .mk rfl
private theorem c2c3_4_sub_ok_80 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_80) := .mk rfl
private theorem c2c3_4_sub_ok_81 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_81) := .mk rfl
private theorem c2c3_4_sub_ok_82 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_82) := .mk rfl
private theorem c2c3_4_sub_ok_83 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_83) := .mk rfl
private theorem c2c3_4_sub_ok_84 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_84) := .mk rfl
private theorem c2c3_4_sub_ok_85 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_85) := .mk rfl
private theorem c2c3_4_sub_ok_86 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_86) := .mk rfl
private theorem c2c3_4_sub_ok_87 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_87) := .mk rfl
private theorem c2c3_4_sub_ok_88 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_88) := .mk rfl
private theorem c2c3_4_sub_ok_89 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_89) := .mk rfl
private theorem c2c3_4_sub_ok_90 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_90) := .mk rfl
private theorem c2c3_4_sub_ok_91 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_91) := .mk rfl
private theorem c2c3_4_sub_ok_92 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_92) := .mk rfl
private theorem c2c3_4_sub_ok_93 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_93) := .mk rfl
private theorem c2c3_4_sub_ok_94 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_94) := .mk rfl
private theorem c2c3_4_sub_ok_95 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_95) := .mk rfl
private theorem c2c3_4_sub_ok_96 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_96) := .mk rfl
private theorem c2c3_4_sub_ok_97 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_97) := .mk rfl
private theorem c2c3_4_sub_ok_98 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_98) := .mk rfl
private theorem c2c3_4_sub_ok_99 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_99) := .mk rfl
private theorem c2c3_4_sub_ok_100 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_100) := .mk rfl
private theorem c2c3_4_sub_ok_101 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_101) := .mk rfl
private theorem c2c3_4_sub_ok_102 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_102) := .mk rfl
private theorem c2c3_4_sub_ok_103 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_103) := .mk rfl
private theorem c2c3_4_sub_ok_104 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_104) := .mk rfl
private theorem c2c3_4_sub_ok_105 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_105) := .mk rfl
private theorem c2c3_4_sub_ok_106 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_106) := .mk rfl
private theorem c2c3_4_sub_ok_107 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_107) := .mk rfl
private theorem c2c3_4_sub_ok_108 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_108) := .mk rfl
private theorem c2c3_4_sub_ok_109 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_109) := .mk rfl
private theorem c2c3_4_sub_ok_110 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_110) := .mk rfl
private theorem c2c3_4_sub_ok_111 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_111) := .mk rfl
private theorem c2c3_4_sub_ok_112 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_112) := .mk rfl
private theorem c2c3_4_sub_ok_113 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_113) := .mk rfl
private theorem c2c3_4_sub_ok_114 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_114) := .mk rfl
private theorem c2c3_4_sub_ok_115 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_115) := .mk rfl
private theorem c2c3_4_sub_ok_116 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_116) := .mk rfl
private theorem c2c3_4_sub_ok_117 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_117) := .mk rfl
private theorem c2c3_4_sub_ok_118 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_118) := .mk rfl
private theorem c2c3_4_sub_ok_119 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_119) := .mk rfl
private theorem c2c3_4_sub_ok_120 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_120) := .mk rfl
private theorem c2c3_4_sub_ok_121 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_121) := .mk rfl
private theorem c2c3_4_sub_ok_122 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_122) := .mk rfl
private theorem c2c3_4_sub_ok_123 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_123) := .mk rfl
private theorem c2c3_4_sub_ok_124 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_124) := .mk rfl
private theorem c2c3_4_sub_ok_125 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_125) := .mk rfl
private theorem c2c3_4_sub_ok_126 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_126) := .mk rfl
private theorem c2c3_4_sub_ok_127 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_127) := .mk rfl
private theorem c2c3_4_sub_ok_128 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_128) := .mk rfl
private theorem c2c3_4_sub_ok_129 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_129) := .mk rfl
private theorem c2c3_4_sub_ok_130 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_130) := .mk rfl
private theorem c2c3_4_sub_ok_131 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_131) := .mk rfl
private theorem c2c3_4_sub_ok_132 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_132) := .mk rfl
private theorem c2c3_4_sub_ok_133 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_133) := .mk rfl
private theorem c2c3_4_sub_ok_134 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_134) := .mk rfl
private theorem c2c3_4_sub_ok_135 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_135) := .mk rfl
private theorem c2c3_4_sub_ok_136 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_136) := .mk rfl
private theorem c2c3_4_sub_ok_137 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_137) := .mk rfl
private theorem c2c3_4_sub_ok_138 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_138) := .mk rfl
private theorem c2c3_4_sub_ok_139 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_139) := .mk rfl
private theorem c2c3_4_sub_ok_140 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_140) := .mk rfl
private theorem c2c3_4_sub_ok_141 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_141) := .mk rfl
private theorem c2c3_4_sub_ok_142 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_142) := .mk rfl
private theorem c2c3_4_sub_ok_143 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_143) := .mk rfl
private theorem c2c3_4_sub_ok_144 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_144) := .mk rfl
private theorem c2c3_4_sub_ok_145 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_145) := .mk rfl
private theorem c2c3_4_sub_ok_146 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_146) := .mk rfl
private theorem c2c3_4_sub_ok_147 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_147) := .mk rfl
private theorem c2c3_4_sub_ok_148 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_148) := .mk rfl
private theorem c2c3_4_sub_ok_149 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_149) := .mk rfl
private theorem c2c3_4_sub_ok_150 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_150) := .mk rfl
private theorem c2c3_4_sub_ok_151 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_151) := .mk rfl
private theorem c2c3_4_sub_ok_152 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_152) := .mk rfl
private theorem c2c3_4_sub_ok_153 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_153) := .mk rfl
private theorem c2c3_4_sub_ok_154 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_154) := .mk rfl
private theorem c2c3_4_sub_ok_155 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_155) := .mk rfl
private theorem c2c3_4_sub_ok_156 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_156) := .mk rfl
private theorem c2c3_4_sub_ok_157 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_157) := .mk rfl
private theorem c2c3_4_sub_ok_158 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_158) := .mk rfl
private theorem c2c3_4_sub_ok_159 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_159) := .mk rfl
private theorem c2c3_4_sub_ok_160 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_160) := .mk rfl
private theorem c2c3_4_sub_ok_161 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_161) := .mk rfl
private theorem c2c3_4_sub_ok_162 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_162) := .mk rfl
private theorem c2c3_4_sub_ok_163 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_163) := .mk rfl
private theorem c2c3_4_sub_ok_164 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_164) := .mk rfl
private theorem c2c3_4_sub_ok_165 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_165) := .mk rfl
private theorem c2c3_4_sub_ok_166 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_166) := .mk rfl
private theorem c2c3_4_sub_ok_167 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_167) := .mk rfl
private theorem c2c3_4_sub_ok_168 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_168) := .mk rfl
private theorem c2c3_4_sub_ok_169 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_169) := .mk rfl
private theorem c2c3_4_sub_ok_170 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_170) := .mk rfl
private theorem c2c3_4_sub_ok_171 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_171) := .mk rfl
private theorem c2c3_4_sub_ok_172 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_172) := .mk rfl
private theorem c2c3_4_sub_ok_173 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_173) := .mk rfl
private theorem c2c3_4_sub_ok_174 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_174) := .mk rfl
private theorem c2c3_4_sub_ok_175 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_175) := .mk rfl
private theorem c2c3_4_sub_ok_176 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_176) := .mk rfl
private theorem c2c3_4_sub_ok_177 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_177) := .mk rfl
private theorem c2c3_4_sub_ok_178 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_178) := .mk rfl
private theorem c2c3_4_sub_ok_179 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_179) := .mk rfl
private theorem c2c3_4_sub_ok_180 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_180) := .mk rfl
private theorem c2c3_4_sub_ok_181 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_181) := .mk rfl
private theorem c2c3_4_sub_ok_182 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_182) := .mk rfl
private theorem c2c3_4_sub_ok_183 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_183) := .mk rfl
private theorem c2c3_4_sub_ok_184 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_184) := .mk rfl
private theorem c2c3_4_sub_ok_185 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_185) := .mk rfl
private theorem c2c3_4_sub_ok_186 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_186) := .mk rfl
private theorem c2c3_4_sub_ok_187 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_187) := .mk rfl
private theorem c2c3_4_sub_ok_188 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_188) := .mk rfl
private theorem c2c3_4_sub_ok_189 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_189) := .mk rfl
private theorem c2c3_4_sub_ok_190 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_190) := .mk rfl
private theorem c2c3_4_sub_ok_191 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_191) := .mk rfl
private theorem c2c3_4_sub_ok_192 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_192) := .mk rfl
private theorem c2c3_4_sub_ok_193 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_193) := .mk rfl
private theorem c2c3_4_sub_ok_194 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_194) := .mk rfl
private theorem c2c3_4_sub_ok_195 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_195) := .mk rfl
private theorem c2c3_4_sub_ok_196 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_196) := .mk rfl
private theorem c2c3_4_sub_ok_197 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_197) := .mk rfl
private theorem c2c3_4_sub_ok_198 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_198) := .mk rfl
private theorem c2c3_4_sub_ok_199 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_199) := .mk rfl
private theorem c2c3_4_sub_ok_200 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_200) := .mk rfl
private theorem c2c3_4_sub_ok_201 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_201) := .mk rfl
private theorem c2c3_4_sub_ok_202 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_202) := .mk rfl
private theorem c2c3_4_sub_ok_203 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_203) := .mk rfl
private theorem c2c3_4_sub_ok_204 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_204) := .mk rfl
private theorem c2c3_4_sub_ok_205 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_205) := .mk rfl
private theorem c2c3_4_sub_ok_206 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_206) := .mk rfl
private theorem c2c3_4_sub_ok_207 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_207) := .mk rfl
private theorem c2c3_4_sub_ok_208 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_208) := .mk rfl
private theorem c2c3_4_sub_ok_209 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_209) := .mk rfl
private theorem c2c3_4_sub_ok_210 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_210) := .mk rfl
private theorem c2c3_4_sub_ok_211 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_211) := .mk rfl
private theorem c2c3_4_sub_ok_212 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_212) := .mk rfl
private theorem c2c3_4_sub_ok_213 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_213) := .mk rfl
private theorem c2c3_4_sub_ok_214 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_214) := .mk rfl
private theorem c2c3_4_sub_ok_215 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_215) := .mk rfl
private theorem c2c3_4_sub_ok_216 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_216) := .mk rfl
private theorem c2c3_4_sub_ok_217 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_217) := .mk rfl
private theorem c2c3_4_sub_ok_218 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_218) := .mk rfl
private theorem c2c3_4_sub_ok_219 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_219) := .mk rfl
private theorem c2c3_4_sub_ok_220 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_220) := .mk rfl
private theorem c2c3_4_sub_ok_221 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_221) := .mk rfl
private theorem c2c3_4_sub_ok_222 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_222) := .mk rfl
private theorem c2c3_4_sub_ok_223 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_223) := .mk rfl
private theorem c2c3_4_sub_ok_224 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_224) := .mk rfl
private theorem c2c3_4_sub_ok_225 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_225) := .mk rfl
private theorem c2c3_4_sub_ok_226 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_226) := .mk rfl
private theorem c2c3_4_sub_ok_227 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_227) := .mk rfl
private theorem c2c3_4_sub_ok_228 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_228) := .mk rfl
private theorem c2c3_4_sub_ok_229 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_229) := .mk rfl
private theorem c2c3_4_sub_ok_230 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_230) := .mk rfl
private theorem c2c3_4_sub_ok_231 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_231) := .mk rfl
private theorem c2c3_4_sub_ok_232 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_232) := .mk rfl
private theorem c2c3_4_sub_ok_233 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_233) := .mk rfl
private theorem c2c3_4_sub_ok_234 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_234) := .mk rfl
private theorem c2c3_4_sub_ok_235 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_235) := .mk rfl
private theorem c2c3_4_sub_ok_236 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_236) := .mk rfl
private theorem c2c3_4_sub_ok_237 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_237) := .mk rfl
private theorem c2c3_4_sub_ok_238 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_238) := .mk rfl
private theorem c2c3_4_sub_ok_239 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_239) := .mk rfl
private theorem c2c3_4_sub_ok_240 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_240) := .mk rfl
private theorem c2c3_4_sub_ok_241 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_241) := .mk rfl
private theorem c2c3_4_sub_ok_242 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_242) := .mk rfl
private theorem c2c3_4_sub_ok_243 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_243) := .mk rfl
private theorem c2c3_4_sub_ok_244 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_244) := .mk rfl
private theorem c2c3_4_sub_ok_245 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_245) := .mk rfl
private theorem c2c3_4_sub_ok_246 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_246) := .mk rfl
private theorem c2c3_4_sub_ok_247 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_247) := .mk rfl
private theorem c2c3_4_sub_ok_248 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_248) := .mk rfl
private theorem c2c3_4_sub_ok_249 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_249) := .mk rfl
private theorem c2c3_4_sub_ok_250 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_250) := .mk rfl
private theorem c2c3_4_sub_ok_251 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_251) := .mk rfl
private theorem c2c3_4_sub_ok_252 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_252) := .mk rfl
private theorem c2c3_4_sub_ok_253 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_253) := .mk rfl
private theorem c2c3_4_sub_ok_254 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_254) := .mk rfl
private theorem c2c3_4_sub_ok_255 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_255) := .mk rfl
private theorem c2c3_4_piv_ok_4 : HoldTrue (c2c3_4_checkP [.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_14 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_9 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_25 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_36 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_31 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_20 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_47 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_58 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_53 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_69 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_80 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_75 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_64 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_42 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_91 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_102 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_97 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_113 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_124 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_119 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_108 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_135 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_146 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_141 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_157 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_168 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_163 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_152 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_130 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_86 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_179 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_190 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_185 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_201 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_212 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_207 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_196 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_223 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_234 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_229 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_245 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_256 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_251 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_240 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_218 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_267 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_278 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_273 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_289 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_300 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_295 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_284 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_311 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_322 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_317 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_333 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_344 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_339 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_328 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_306 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_262 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_174 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_355 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_366 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_361 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_377 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_388 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_383 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_372 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_399 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_410 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_405 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_421 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_432 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_427 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_416 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_394 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_443 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_454 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_449 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_465 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_476 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_471 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_460 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_487 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_498 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_493 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_509 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_520 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_515 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_504 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_482 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_438 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_531 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_542 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_537 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_553 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_564 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_559 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_548 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_575 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_586 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_581 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_597 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_608 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_603 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_592 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_570 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_619 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_630 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_625 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_641 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_652 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_647 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_636 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_663 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_674 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_669 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_685 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_696 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_691 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_680 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_658 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_614 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_526 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_350 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_707 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_717 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_712 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_728 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_739 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_734 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_723 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_750 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_761 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_756 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_772 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_783 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_778 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_767 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_745 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_794 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_805 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_800 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_816 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_827 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_822 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_811 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_838 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_849 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_844 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_860 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_871 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_866 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_855 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_833 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_789 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_882 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_893 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_888 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_904 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_915 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_910 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_899 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_926 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_937 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_932 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_948 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_959 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_954 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_943 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_921 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_970 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_981 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_976 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_992 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1003 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_998 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_987 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1014 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1025 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1020 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1036 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1047 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1042 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1031 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1009 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_965 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_877 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1058 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1069 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1064 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1080 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1091 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1086 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1075 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1102 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1113 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1108 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1124 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1135 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1130 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1119 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1097 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1146 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1157 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1152 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1168 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1179 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1174 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1163 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1190 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1201 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1196 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1212 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1223 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1218 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1207 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1185 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1141 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1234 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1245 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1240 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1256 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1267 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1262 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1251 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1278 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1289 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1284 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1300 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1311 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1306 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1295 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1273 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1322 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1333 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1328 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1344 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1355 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1350 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1339 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1366 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1377 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1372 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1388 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1399 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1394 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1383 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1361 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1317 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1229 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1053 : HoldTrue (c2c3_4_checkP [.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_702 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl

theorem c2c3_4_left_tree_hold : HoldTrue (allBTree c2c3_4_checkP c2c3_4_left_tree) :=
  (allBTree_node_hold c2c3_4_piv_ok_702 (allBTree_node_hold c2c3_4_piv_ok_350 (allBTree_node_hold c2c3_4_piv_ok_174 (allBTree_node_hold c2c3_4_piv_ok_86 (allBTree_node_hold c2c3_4_piv_ok_42 (allBTree_node_hold c2c3_4_piv_ok_20 (allBTree_node_hold c2c3_4_piv_ok_9 (allBTree_node_hold c2c3_4_piv_ok_4 c2c3_4_sub_ok_0 c2c3_4_sub_ok_1) (allBTree_node_hold c2c3_4_piv_ok_14 c2c3_4_sub_ok_2 c2c3_4_sub_ok_3)) (allBTree_node_hold c2c3_4_piv_ok_31 (allBTree_node_hold c2c3_4_piv_ok_25 c2c3_4_sub_ok_4 c2c3_4_sub_ok_5) (allBTree_node_hold c2c3_4_piv_ok_36 c2c3_4_sub_ok_6 c2c3_4_sub_ok_7))) (allBTree_node_hold c2c3_4_piv_ok_64 (allBTree_node_hold c2c3_4_piv_ok_53 (allBTree_node_hold c2c3_4_piv_ok_47 c2c3_4_sub_ok_8 c2c3_4_sub_ok_9) (allBTree_node_hold c2c3_4_piv_ok_58 c2c3_4_sub_ok_10 c2c3_4_sub_ok_11)) (allBTree_node_hold c2c3_4_piv_ok_75 (allBTree_node_hold c2c3_4_piv_ok_69 c2c3_4_sub_ok_12 c2c3_4_sub_ok_13) (allBTree_node_hold c2c3_4_piv_ok_80 c2c3_4_sub_ok_14 c2c3_4_sub_ok_15)))) (allBTree_node_hold c2c3_4_piv_ok_130 (allBTree_node_hold c2c3_4_piv_ok_108 (allBTree_node_hold c2c3_4_piv_ok_97 (allBTree_node_hold c2c3_4_piv_ok_91 c2c3_4_sub_ok_16 c2c3_4_sub_ok_17) (allBTree_node_hold c2c3_4_piv_ok_102 c2c3_4_sub_ok_18 c2c3_4_sub_ok_19)) (allBTree_node_hold c2c3_4_piv_ok_119 (allBTree_node_hold c2c3_4_piv_ok_113 c2c3_4_sub_ok_20 c2c3_4_sub_ok_21) (allBTree_node_hold c2c3_4_piv_ok_124 c2c3_4_sub_ok_22 c2c3_4_sub_ok_23))) (allBTree_node_hold c2c3_4_piv_ok_152 (allBTree_node_hold c2c3_4_piv_ok_141 (allBTree_node_hold c2c3_4_piv_ok_135 c2c3_4_sub_ok_24 c2c3_4_sub_ok_25) (allBTree_node_hold c2c3_4_piv_ok_146 c2c3_4_sub_ok_26 c2c3_4_sub_ok_27)) (allBTree_node_hold c2c3_4_piv_ok_163 (allBTree_node_hold c2c3_4_piv_ok_157 c2c3_4_sub_ok_28 c2c3_4_sub_ok_29) (allBTree_node_hold c2c3_4_piv_ok_168 c2c3_4_sub_ok_30 c2c3_4_sub_ok_31))))) (allBTree_node_hold c2c3_4_piv_ok_262 (allBTree_node_hold c2c3_4_piv_ok_218 (allBTree_node_hold c2c3_4_piv_ok_196 (allBTree_node_hold c2c3_4_piv_ok_185 (allBTree_node_hold c2c3_4_piv_ok_179 c2c3_4_sub_ok_32 c2c3_4_sub_ok_33) (allBTree_node_hold c2c3_4_piv_ok_190 c2c3_4_sub_ok_34 c2c3_4_sub_ok_35)) (allBTree_node_hold c2c3_4_piv_ok_207 (allBTree_node_hold c2c3_4_piv_ok_201 c2c3_4_sub_ok_36 c2c3_4_sub_ok_37) (allBTree_node_hold c2c3_4_piv_ok_212 c2c3_4_sub_ok_38 c2c3_4_sub_ok_39))) (allBTree_node_hold c2c3_4_piv_ok_240 (allBTree_node_hold c2c3_4_piv_ok_229 (allBTree_node_hold c2c3_4_piv_ok_223 c2c3_4_sub_ok_40 c2c3_4_sub_ok_41) (allBTree_node_hold c2c3_4_piv_ok_234 c2c3_4_sub_ok_42 c2c3_4_sub_ok_43)) (allBTree_node_hold c2c3_4_piv_ok_251 (allBTree_node_hold c2c3_4_piv_ok_245 c2c3_4_sub_ok_44 c2c3_4_sub_ok_45) (allBTree_node_hold c2c3_4_piv_ok_256 c2c3_4_sub_ok_46 c2c3_4_sub_ok_47)))) (allBTree_node_hold c2c3_4_piv_ok_306 (allBTree_node_hold c2c3_4_piv_ok_284 (allBTree_node_hold c2c3_4_piv_ok_273 (allBTree_node_hold c2c3_4_piv_ok_267 c2c3_4_sub_ok_48 c2c3_4_sub_ok_49) (allBTree_node_hold c2c3_4_piv_ok_278 c2c3_4_sub_ok_50 c2c3_4_sub_ok_51)) (allBTree_node_hold c2c3_4_piv_ok_295 (allBTree_node_hold c2c3_4_piv_ok_289 c2c3_4_sub_ok_52 c2c3_4_sub_ok_53) (allBTree_node_hold c2c3_4_piv_ok_300 c2c3_4_sub_ok_54 c2c3_4_sub_ok_55))) (allBTree_node_hold c2c3_4_piv_ok_328 (allBTree_node_hold c2c3_4_piv_ok_317 (allBTree_node_hold c2c3_4_piv_ok_311 c2c3_4_sub_ok_56 c2c3_4_sub_ok_57) (allBTree_node_hold c2c3_4_piv_ok_322 c2c3_4_sub_ok_58 c2c3_4_sub_ok_59)) (allBTree_node_hold c2c3_4_piv_ok_339 (allBTree_node_hold c2c3_4_piv_ok_333 c2c3_4_sub_ok_60 c2c3_4_sub_ok_61) (allBTree_node_hold c2c3_4_piv_ok_344 c2c3_4_sub_ok_62 c2c3_4_sub_ok_63)))))) (allBTree_node_hold c2c3_4_piv_ok_526 (allBTree_node_hold c2c3_4_piv_ok_438 (allBTree_node_hold c2c3_4_piv_ok_394 (allBTree_node_hold c2c3_4_piv_ok_372 (allBTree_node_hold c2c3_4_piv_ok_361 (allBTree_node_hold c2c3_4_piv_ok_355 c2c3_4_sub_ok_64 c2c3_4_sub_ok_65) (allBTree_node_hold c2c3_4_piv_ok_366 c2c3_4_sub_ok_66 c2c3_4_sub_ok_67)) (allBTree_node_hold c2c3_4_piv_ok_383 (allBTree_node_hold c2c3_4_piv_ok_377 c2c3_4_sub_ok_68 c2c3_4_sub_ok_69) (allBTree_node_hold c2c3_4_piv_ok_388 c2c3_4_sub_ok_70 c2c3_4_sub_ok_71))) (allBTree_node_hold c2c3_4_piv_ok_416 (allBTree_node_hold c2c3_4_piv_ok_405 (allBTree_node_hold c2c3_4_piv_ok_399 c2c3_4_sub_ok_72 c2c3_4_sub_ok_73) (allBTree_node_hold c2c3_4_piv_ok_410 c2c3_4_sub_ok_74 c2c3_4_sub_ok_75)) (allBTree_node_hold c2c3_4_piv_ok_427 (allBTree_node_hold c2c3_4_piv_ok_421 c2c3_4_sub_ok_76 c2c3_4_sub_ok_77) (allBTree_node_hold c2c3_4_piv_ok_432 c2c3_4_sub_ok_78 c2c3_4_sub_ok_79)))) (allBTree_node_hold c2c3_4_piv_ok_482 (allBTree_node_hold c2c3_4_piv_ok_460 (allBTree_node_hold c2c3_4_piv_ok_449 (allBTree_node_hold c2c3_4_piv_ok_443 c2c3_4_sub_ok_80 c2c3_4_sub_ok_81) (allBTree_node_hold c2c3_4_piv_ok_454 c2c3_4_sub_ok_82 c2c3_4_sub_ok_83)) (allBTree_node_hold c2c3_4_piv_ok_471 (allBTree_node_hold c2c3_4_piv_ok_465 c2c3_4_sub_ok_84 c2c3_4_sub_ok_85) (allBTree_node_hold c2c3_4_piv_ok_476 c2c3_4_sub_ok_86 c2c3_4_sub_ok_87))) (allBTree_node_hold c2c3_4_piv_ok_504 (allBTree_node_hold c2c3_4_piv_ok_493 (allBTree_node_hold c2c3_4_piv_ok_487 c2c3_4_sub_ok_88 c2c3_4_sub_ok_89) (allBTree_node_hold c2c3_4_piv_ok_498 c2c3_4_sub_ok_90 c2c3_4_sub_ok_91)) (allBTree_node_hold c2c3_4_piv_ok_515 (allBTree_node_hold c2c3_4_piv_ok_509 c2c3_4_sub_ok_92 c2c3_4_sub_ok_93) (allBTree_node_hold c2c3_4_piv_ok_520 c2c3_4_sub_ok_94 c2c3_4_sub_ok_95))))) (allBTree_node_hold c2c3_4_piv_ok_614 (allBTree_node_hold c2c3_4_piv_ok_570 (allBTree_node_hold c2c3_4_piv_ok_548 (allBTree_node_hold c2c3_4_piv_ok_537 (allBTree_node_hold c2c3_4_piv_ok_531 c2c3_4_sub_ok_96 c2c3_4_sub_ok_97) (allBTree_node_hold c2c3_4_piv_ok_542 c2c3_4_sub_ok_98 c2c3_4_sub_ok_99)) (allBTree_node_hold c2c3_4_piv_ok_559 (allBTree_node_hold c2c3_4_piv_ok_553 c2c3_4_sub_ok_100 c2c3_4_sub_ok_101) (allBTree_node_hold c2c3_4_piv_ok_564 c2c3_4_sub_ok_102 c2c3_4_sub_ok_103))) (allBTree_node_hold c2c3_4_piv_ok_592 (allBTree_node_hold c2c3_4_piv_ok_581 (allBTree_node_hold c2c3_4_piv_ok_575 c2c3_4_sub_ok_104 c2c3_4_sub_ok_105) (allBTree_node_hold c2c3_4_piv_ok_586 c2c3_4_sub_ok_106 c2c3_4_sub_ok_107)) (allBTree_node_hold c2c3_4_piv_ok_603 (allBTree_node_hold c2c3_4_piv_ok_597 c2c3_4_sub_ok_108 c2c3_4_sub_ok_109) (allBTree_node_hold c2c3_4_piv_ok_608 c2c3_4_sub_ok_110 c2c3_4_sub_ok_111)))) (allBTree_node_hold c2c3_4_piv_ok_658 (allBTree_node_hold c2c3_4_piv_ok_636 (allBTree_node_hold c2c3_4_piv_ok_625 (allBTree_node_hold c2c3_4_piv_ok_619 c2c3_4_sub_ok_112 c2c3_4_sub_ok_113) (allBTree_node_hold c2c3_4_piv_ok_630 c2c3_4_sub_ok_114 c2c3_4_sub_ok_115)) (allBTree_node_hold c2c3_4_piv_ok_647 (allBTree_node_hold c2c3_4_piv_ok_641 c2c3_4_sub_ok_116 c2c3_4_sub_ok_117) (allBTree_node_hold c2c3_4_piv_ok_652 c2c3_4_sub_ok_118 c2c3_4_sub_ok_119))) (allBTree_node_hold c2c3_4_piv_ok_680 (allBTree_node_hold c2c3_4_piv_ok_669 (allBTree_node_hold c2c3_4_piv_ok_663 c2c3_4_sub_ok_120 c2c3_4_sub_ok_121) (allBTree_node_hold c2c3_4_piv_ok_674 c2c3_4_sub_ok_122 c2c3_4_sub_ok_123)) (allBTree_node_hold c2c3_4_piv_ok_691 (allBTree_node_hold c2c3_4_piv_ok_685 c2c3_4_sub_ok_124 c2c3_4_sub_ok_125) (allBTree_node_hold c2c3_4_piv_ok_696 c2c3_4_sub_ok_126 c2c3_4_sub_ok_127))))))) (allBTree_node_hold c2c3_4_piv_ok_1053 (allBTree_node_hold c2c3_4_piv_ok_877 (allBTree_node_hold c2c3_4_piv_ok_789 (allBTree_node_hold c2c3_4_piv_ok_745 (allBTree_node_hold c2c3_4_piv_ok_723 (allBTree_node_hold c2c3_4_piv_ok_712 (allBTree_node_hold c2c3_4_piv_ok_707 c2c3_4_sub_ok_128 c2c3_4_sub_ok_129) (allBTree_node_hold c2c3_4_piv_ok_717 c2c3_4_sub_ok_130 c2c3_4_sub_ok_131)) (allBTree_node_hold c2c3_4_piv_ok_734 (allBTree_node_hold c2c3_4_piv_ok_728 c2c3_4_sub_ok_132 c2c3_4_sub_ok_133) (allBTree_node_hold c2c3_4_piv_ok_739 c2c3_4_sub_ok_134 c2c3_4_sub_ok_135))) (allBTree_node_hold c2c3_4_piv_ok_767 (allBTree_node_hold c2c3_4_piv_ok_756 (allBTree_node_hold c2c3_4_piv_ok_750 c2c3_4_sub_ok_136 c2c3_4_sub_ok_137) (allBTree_node_hold c2c3_4_piv_ok_761 c2c3_4_sub_ok_138 c2c3_4_sub_ok_139)) (allBTree_node_hold c2c3_4_piv_ok_778 (allBTree_node_hold c2c3_4_piv_ok_772 c2c3_4_sub_ok_140 c2c3_4_sub_ok_141) (allBTree_node_hold c2c3_4_piv_ok_783 c2c3_4_sub_ok_142 c2c3_4_sub_ok_143)))) (allBTree_node_hold c2c3_4_piv_ok_833 (allBTree_node_hold c2c3_4_piv_ok_811 (allBTree_node_hold c2c3_4_piv_ok_800 (allBTree_node_hold c2c3_4_piv_ok_794 c2c3_4_sub_ok_144 c2c3_4_sub_ok_145) (allBTree_node_hold c2c3_4_piv_ok_805 c2c3_4_sub_ok_146 c2c3_4_sub_ok_147)) (allBTree_node_hold c2c3_4_piv_ok_822 (allBTree_node_hold c2c3_4_piv_ok_816 c2c3_4_sub_ok_148 c2c3_4_sub_ok_149) (allBTree_node_hold c2c3_4_piv_ok_827 c2c3_4_sub_ok_150 c2c3_4_sub_ok_151))) (allBTree_node_hold c2c3_4_piv_ok_855 (allBTree_node_hold c2c3_4_piv_ok_844 (allBTree_node_hold c2c3_4_piv_ok_838 c2c3_4_sub_ok_152 c2c3_4_sub_ok_153) (allBTree_node_hold c2c3_4_piv_ok_849 c2c3_4_sub_ok_154 c2c3_4_sub_ok_155)) (allBTree_node_hold c2c3_4_piv_ok_866 (allBTree_node_hold c2c3_4_piv_ok_860 c2c3_4_sub_ok_156 c2c3_4_sub_ok_157) (allBTree_node_hold c2c3_4_piv_ok_871 c2c3_4_sub_ok_158 c2c3_4_sub_ok_159))))) (allBTree_node_hold c2c3_4_piv_ok_965 (allBTree_node_hold c2c3_4_piv_ok_921 (allBTree_node_hold c2c3_4_piv_ok_899 (allBTree_node_hold c2c3_4_piv_ok_888 (allBTree_node_hold c2c3_4_piv_ok_882 c2c3_4_sub_ok_160 c2c3_4_sub_ok_161) (allBTree_node_hold c2c3_4_piv_ok_893 c2c3_4_sub_ok_162 c2c3_4_sub_ok_163)) (allBTree_node_hold c2c3_4_piv_ok_910 (allBTree_node_hold c2c3_4_piv_ok_904 c2c3_4_sub_ok_164 c2c3_4_sub_ok_165) (allBTree_node_hold c2c3_4_piv_ok_915 c2c3_4_sub_ok_166 c2c3_4_sub_ok_167))) (allBTree_node_hold c2c3_4_piv_ok_943 (allBTree_node_hold c2c3_4_piv_ok_932 (allBTree_node_hold c2c3_4_piv_ok_926 c2c3_4_sub_ok_168 c2c3_4_sub_ok_169) (allBTree_node_hold c2c3_4_piv_ok_937 c2c3_4_sub_ok_170 c2c3_4_sub_ok_171)) (allBTree_node_hold c2c3_4_piv_ok_954 (allBTree_node_hold c2c3_4_piv_ok_948 c2c3_4_sub_ok_172 c2c3_4_sub_ok_173) (allBTree_node_hold c2c3_4_piv_ok_959 c2c3_4_sub_ok_174 c2c3_4_sub_ok_175)))) (allBTree_node_hold c2c3_4_piv_ok_1009 (allBTree_node_hold c2c3_4_piv_ok_987 (allBTree_node_hold c2c3_4_piv_ok_976 (allBTree_node_hold c2c3_4_piv_ok_970 c2c3_4_sub_ok_176 c2c3_4_sub_ok_177) (allBTree_node_hold c2c3_4_piv_ok_981 c2c3_4_sub_ok_178 c2c3_4_sub_ok_179)) (allBTree_node_hold c2c3_4_piv_ok_998 (allBTree_node_hold c2c3_4_piv_ok_992 c2c3_4_sub_ok_180 c2c3_4_sub_ok_181) (allBTree_node_hold c2c3_4_piv_ok_1003 c2c3_4_sub_ok_182 c2c3_4_sub_ok_183))) (allBTree_node_hold c2c3_4_piv_ok_1031 (allBTree_node_hold c2c3_4_piv_ok_1020 (allBTree_node_hold c2c3_4_piv_ok_1014 c2c3_4_sub_ok_184 c2c3_4_sub_ok_185) (allBTree_node_hold c2c3_4_piv_ok_1025 c2c3_4_sub_ok_186 c2c3_4_sub_ok_187)) (allBTree_node_hold c2c3_4_piv_ok_1042 (allBTree_node_hold c2c3_4_piv_ok_1036 c2c3_4_sub_ok_188 c2c3_4_sub_ok_189) (allBTree_node_hold c2c3_4_piv_ok_1047 c2c3_4_sub_ok_190 c2c3_4_sub_ok_191)))))) (allBTree_node_hold c2c3_4_piv_ok_1229 (allBTree_node_hold c2c3_4_piv_ok_1141 (allBTree_node_hold c2c3_4_piv_ok_1097 (allBTree_node_hold c2c3_4_piv_ok_1075 (allBTree_node_hold c2c3_4_piv_ok_1064 (allBTree_node_hold c2c3_4_piv_ok_1058 c2c3_4_sub_ok_192 c2c3_4_sub_ok_193) (allBTree_node_hold c2c3_4_piv_ok_1069 c2c3_4_sub_ok_194 c2c3_4_sub_ok_195)) (allBTree_node_hold c2c3_4_piv_ok_1086 (allBTree_node_hold c2c3_4_piv_ok_1080 c2c3_4_sub_ok_196 c2c3_4_sub_ok_197) (allBTree_node_hold c2c3_4_piv_ok_1091 c2c3_4_sub_ok_198 c2c3_4_sub_ok_199))) (allBTree_node_hold c2c3_4_piv_ok_1119 (allBTree_node_hold c2c3_4_piv_ok_1108 (allBTree_node_hold c2c3_4_piv_ok_1102 c2c3_4_sub_ok_200 c2c3_4_sub_ok_201) (allBTree_node_hold c2c3_4_piv_ok_1113 c2c3_4_sub_ok_202 c2c3_4_sub_ok_203)) (allBTree_node_hold c2c3_4_piv_ok_1130 (allBTree_node_hold c2c3_4_piv_ok_1124 c2c3_4_sub_ok_204 c2c3_4_sub_ok_205) (allBTree_node_hold c2c3_4_piv_ok_1135 c2c3_4_sub_ok_206 c2c3_4_sub_ok_207)))) (allBTree_node_hold c2c3_4_piv_ok_1185 (allBTree_node_hold c2c3_4_piv_ok_1163 (allBTree_node_hold c2c3_4_piv_ok_1152 (allBTree_node_hold c2c3_4_piv_ok_1146 c2c3_4_sub_ok_208 c2c3_4_sub_ok_209) (allBTree_node_hold c2c3_4_piv_ok_1157 c2c3_4_sub_ok_210 c2c3_4_sub_ok_211)) (allBTree_node_hold c2c3_4_piv_ok_1174 (allBTree_node_hold c2c3_4_piv_ok_1168 c2c3_4_sub_ok_212 c2c3_4_sub_ok_213) (allBTree_node_hold c2c3_4_piv_ok_1179 c2c3_4_sub_ok_214 c2c3_4_sub_ok_215))) (allBTree_node_hold c2c3_4_piv_ok_1207 (allBTree_node_hold c2c3_4_piv_ok_1196 (allBTree_node_hold c2c3_4_piv_ok_1190 c2c3_4_sub_ok_216 c2c3_4_sub_ok_217) (allBTree_node_hold c2c3_4_piv_ok_1201 c2c3_4_sub_ok_218 c2c3_4_sub_ok_219)) (allBTree_node_hold c2c3_4_piv_ok_1218 (allBTree_node_hold c2c3_4_piv_ok_1212 c2c3_4_sub_ok_220 c2c3_4_sub_ok_221) (allBTree_node_hold c2c3_4_piv_ok_1223 c2c3_4_sub_ok_222 c2c3_4_sub_ok_223))))) (allBTree_node_hold c2c3_4_piv_ok_1317 (allBTree_node_hold c2c3_4_piv_ok_1273 (allBTree_node_hold c2c3_4_piv_ok_1251 (allBTree_node_hold c2c3_4_piv_ok_1240 (allBTree_node_hold c2c3_4_piv_ok_1234 c2c3_4_sub_ok_224 c2c3_4_sub_ok_225) (allBTree_node_hold c2c3_4_piv_ok_1245 c2c3_4_sub_ok_226 c2c3_4_sub_ok_227)) (allBTree_node_hold c2c3_4_piv_ok_1262 (allBTree_node_hold c2c3_4_piv_ok_1256 c2c3_4_sub_ok_228 c2c3_4_sub_ok_229) (allBTree_node_hold c2c3_4_piv_ok_1267 c2c3_4_sub_ok_230 c2c3_4_sub_ok_231))) (allBTree_node_hold c2c3_4_piv_ok_1295 (allBTree_node_hold c2c3_4_piv_ok_1284 (allBTree_node_hold c2c3_4_piv_ok_1278 c2c3_4_sub_ok_232 c2c3_4_sub_ok_233) (allBTree_node_hold c2c3_4_piv_ok_1289 c2c3_4_sub_ok_234 c2c3_4_sub_ok_235)) (allBTree_node_hold c2c3_4_piv_ok_1306 (allBTree_node_hold c2c3_4_piv_ok_1300 c2c3_4_sub_ok_236 c2c3_4_sub_ok_237) (allBTree_node_hold c2c3_4_piv_ok_1311 c2c3_4_sub_ok_238 c2c3_4_sub_ok_239)))) (allBTree_node_hold c2c3_4_piv_ok_1361 (allBTree_node_hold c2c3_4_piv_ok_1339 (allBTree_node_hold c2c3_4_piv_ok_1328 (allBTree_node_hold c2c3_4_piv_ok_1322 c2c3_4_sub_ok_240 c2c3_4_sub_ok_241) (allBTree_node_hold c2c3_4_piv_ok_1333 c2c3_4_sub_ok_242 c2c3_4_sub_ok_243)) (allBTree_node_hold c2c3_4_piv_ok_1350 (allBTree_node_hold c2c3_4_piv_ok_1344 c2c3_4_sub_ok_244 c2c3_4_sub_ok_245) (allBTree_node_hold c2c3_4_piv_ok_1355 c2c3_4_sub_ok_246 c2c3_4_sub_ok_247))) (allBTree_node_hold c2c3_4_piv_ok_1383 (allBTree_node_hold c2c3_4_piv_ok_1372 (allBTree_node_hold c2c3_4_piv_ok_1366 c2c3_4_sub_ok_248 c2c3_4_sub_ok_249) (allBTree_node_hold c2c3_4_piv_ok_1377 c2c3_4_sub_ok_250 c2c3_4_sub_ok_251)) (allBTree_node_hold c2c3_4_piv_ok_1394 (allBTree_node_hold c2c3_4_piv_ok_1388 c2c3_4_sub_ok_252 c2c3_4_sub_ok_253) (allBTree_node_hold c2c3_4_piv_ok_1399 c2c3_4_sub_ok_254 c2c3_4_sub_ok_255))))))))

end Dec01.AK4C2C3LeftChecks
