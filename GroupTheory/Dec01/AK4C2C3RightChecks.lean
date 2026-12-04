import Dec01.AK4C2C3LeftChecks

/-!
# Right Subtree Finite Checks (`1,405` Nodes) for `AK(4)` Three-`T_4` (`C₂ * C₃`) (`Dec01.AK4C2C3RightChecks`)

Second half (`sub_256..511`, `1,405` reduced pair `P` nodes) of the `AK(4)` (`n = 4`) `C₂ * C₃`
bounded-coat B-tree table (`c2c3_4_right_tree_hold`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 200000

namespace Dec01.AK4C2C3RightChecks

open Dec01.AK3FourMulFiniteChecks Dec01.AK4C2C3LeftChecks

def c2c3_4_sub_256 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_257 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_258 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_259 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_260 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_261 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_262 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_263 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_264 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_265 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_266 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_267 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_268 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_269 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_270 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_271 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_272 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_273 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_274 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_275 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_276 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_277 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_278 : BTree (List SylC) :=
  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_279 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_280 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_281 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_282 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_283 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_284 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_285 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_286 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_287 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_288 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_289 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_290 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_291 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_292 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_293 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_294 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_295 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_296 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_297 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_298 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_299 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_300 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_301 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_302 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_303 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_304 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_305 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_306 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_307 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_308 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_309 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_310 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_311 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_312 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_313 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_314 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_315 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_316 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_317 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_318 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_319 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_320 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_321 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_322 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_323 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_324 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_325 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_326 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_327 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_328 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_329 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_330 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_331 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_332 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_333 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_334 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_335 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_336 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_337 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_338 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_339 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_340 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_341 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_342 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_343 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_344 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_345 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_346 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_347 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_348 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_349 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_350 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_351 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_352 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_353 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_354 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_355 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_356 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_357 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_358 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_359 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_360 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_361 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_362 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_363 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_364 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_365 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
        .leaf
        .leaf)))

def c2c3_4_sub_366 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_367 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_368 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_369 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_370 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_371 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_372 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_373 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_374 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_375 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_376 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_377 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_378 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_379 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_380 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_381 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_382 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_383 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_384 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_385 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_386 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_387 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_388 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_389 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_390 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_391 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_392 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_393 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_394 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_395 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_396 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_397 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_398 : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_399 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_400 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_401 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_402 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_403 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_404 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_405 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_406 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_407 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_408 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_409 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_410 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_411 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_412 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_413 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_414 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_415 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_416 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_417 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_418 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_419 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_420 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_421 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_422 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_423 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_424 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_425 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_426 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_427 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_428 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_429 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_430 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_431 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_432 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_433 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_434 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_435 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_436 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_437 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_438 : BTree (List SylC) :=
  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_439 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_440 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_441 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_442 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_443 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_444 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_445 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_446 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_447 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_448 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_449 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_450 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_451 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_452 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_453 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_454 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_455 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_456 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_457 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_458 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_459 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_460 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_461 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_462 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_463 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_464 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_465 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_466 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_467 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_468 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_469 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_470 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_471 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_472 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_473 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_474 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_475 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_476 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_477 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_478 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_479 : BTree (List SylC) :=
  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_480 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_481 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_482 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_483 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_484 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_485 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_486 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_487 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_488 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_489 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_490 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_491 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_492 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_493 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_494 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_495 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_496 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_497 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_498 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_499 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_500 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_501 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_502 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_503 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_504 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_505 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_506 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_507 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_508 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_509 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_sub_510 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
      .leaf
      .leaf)
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf)))

def c2c3_4_sub_511 : BTree (List SylC) :=
  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
        .leaf
        .leaf))
    (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
      .leaf
      (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
        .leaf
        .leaf)))

def c2c3_4_right_tree : BTree (List SylC) :=
  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
      (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
        (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
          (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
            (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_256
                    c2c3_4_sub_257)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                    c2c3_4_sub_258
                    c2c3_4_sub_259))
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_260
                    c2c3_4_sub_261)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_262
                    c2c3_4_sub_263)))
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_264
                    c2c3_4_sub_265)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_266
                    c2c3_4_sub_267))
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_268
                    c2c3_4_sub_269)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_270
                    c2c3_4_sub_271))))
            (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
              (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_272
                    c2c3_4_sub_273)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_274
                    c2c3_4_sub_275))
                (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_276
                    c2c3_4_sub_277)
                  (.node [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_278
                    c2c3_4_sub_279)))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_280
                    c2c3_4_sub_281)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_282
                    c2c3_4_sub_283))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_284
                    c2c3_4_sub_285)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_286
                    c2c3_4_sub_287)))))
          (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
            (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_288
                    c2c3_4_sub_289)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_290
                    c2c3_4_sub_291))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_292
                    c2c3_4_sub_293)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_294
                    c2c3_4_sub_295)))
              (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_296
                    c2c3_4_sub_297)
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_298
                    c2c3_4_sub_299))
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_300
                    c2c3_4_sub_301)
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_302
                    c2c3_4_sub_303))))
            (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
              (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_304
                    c2c3_4_sub_305)
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_306
                    c2c3_4_sub_307))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_308
                    c2c3_4_sub_309)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_310
                    c2c3_4_sub_311)))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_312
                    c2c3_4_sub_313)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_314
                    c2c3_4_sub_315))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_316
                    c2c3_4_sub_317)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_318
                    c2c3_4_sub_319))))))
        (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
          (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
            (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_320
                    c2c3_4_sub_321)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_322
                    c2c3_4_sub_323))
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_324
                    c2c3_4_sub_325)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_326
                    c2c3_4_sub_327)))
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_328
                    c2c3_4_sub_329)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_330
                    c2c3_4_sub_331))
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_332
                    c2c3_4_sub_333)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_334
                    c2c3_4_sub_335))))
            (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]
              (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_336
                    c2c3_4_sub_337)
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_338
                    c2c3_4_sub_339))
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_340
                    c2c3_4_sub_341)
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_342
                    c2c3_4_sub_343)))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_344
                    c2c3_4_sub_345)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                    c2c3_4_sub_346
                    c2c3_4_sub_347))
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_348
                    c2c3_4_sub_349)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_350
                    c2c3_4_sub_351)))))
          (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
            (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_352
                    c2c3_4_sub_353)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_354
                    c2c3_4_sub_355))
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_356
                    c2c3_4_sub_357)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                    c2c3_4_sub_358
                    c2c3_4_sub_359)))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]
                    c2c3_4_sub_360
                    c2c3_4_sub_361)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_362
                    c2c3_4_sub_363))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]
                    c2c3_4_sub_364
                    c2c3_4_sub_365)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_366
                    c2c3_4_sub_367))))
            (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_368
                    c2c3_4_sub_369)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_370
                    c2c3_4_sub_371))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_372
                    c2c3_4_sub_373)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_374
                    c2c3_4_sub_375)))
              (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_376
                    c2c3_4_sub_377)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_378
                    c2c3_4_sub_379))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_380
                    c2c3_4_sub_381)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_382
                    c2c3_4_sub_383)))))))
      (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
        (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
          (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
            (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
              (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_384
                    c2c3_4_sub_385)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_386
                    c2c3_4_sub_387))
                (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_388
                    c2c3_4_sub_389)
                  (.node [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_390
                    c2c3_4_sub_391)))
              (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_392
                    c2c3_4_sub_393)
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_394
                    c2c3_4_sub_395))
                (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_396
                    c2c3_4_sub_397)
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_398
                    c2c3_4_sub_399))))
            (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
              (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_400
                    c2c3_4_sub_401)
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_402
                    c2c3_4_sub_403))
                (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_404
                    c2c3_4_sub_405)
                  (.node [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_406
                    c2c3_4_sub_407)))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_408
                    c2c3_4_sub_409)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                    c2c3_4_sub_410
                    c2c3_4_sub_411))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                    c2c3_4_sub_412
                    c2c3_4_sub_413)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_414
                    c2c3_4_sub_415)))))
          (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
            (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_416
                    c2c3_4_sub_417)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_418
                    c2c3_4_sub_419))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_420
                    c2c3_4_sub_421)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_422
                    c2c3_4_sub_423)))
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_424
                    c2c3_4_sub_425)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_426
                    c2c3_4_sub_427))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_428
                    c2c3_4_sub_429)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_430
                    c2c3_4_sub_431))))
            (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
              (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_432
                    c2c3_4_sub_433)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_434
                    c2c3_4_sub_435))
                (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_436
                    c2c3_4_sub_437)
                  (.node [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_438
                    c2c3_4_sub_439)))
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_440
                    c2c3_4_sub_441)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_442
                    c2c3_4_sub_443))
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                    c2c3_4_sub_444
                    c2c3_4_sub_445)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_446
                    c2c3_4_sub_447))))))
        (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
          (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
            (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_448
                    c2c3_4_sub_449)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_450
                    c2c3_4_sub_451))
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_452
                    c2c3_4_sub_453)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_454
                    c2c3_4_sub_455)))
              (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_456
                    c2c3_4_sub_457)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_458
                    c2c3_4_sub_459))
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_460
                    c2c3_4_sub_461)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_462
                    c2c3_4_sub_463))))
            (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
              (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_464
                    c2c3_4_sub_465)
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_466
                    c2c3_4_sub_467))
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_468
                    c2c3_4_sub_469)
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_470
                    c2c3_4_sub_471)))
              (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_472
                    c2c3_4_sub_473)
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                    c2c3_4_sub_474
                    c2c3_4_sub_475))
                (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]
                    c2c3_4_sub_476
                    c2c3_4_sub_477)
                  (.node [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]
                    c2c3_4_sub_478
                    c2c3_4_sub_479)))))
          (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
            (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
              (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                    c2c3_4_sub_480
                    c2c3_4_sub_481)
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_482
                    c2c3_4_sub_483))
                (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_484
                    c2c3_4_sub_485)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                    c2c3_4_sub_486
                    c2c3_4_sub_487)))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_488
                    c2c3_4_sub_489)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_490
                    c2c3_4_sub_491))
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_492
                    c2c3_4_sub_493)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_494
                    c2c3_4_sub_495))))
            (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_496
                    c2c3_4_sub_497)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_498
                    c2c3_4_sub_499))
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_500
                    c2c3_4_sub_501)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_502
                    c2c3_4_sub_503)))
              (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]
                    c2c3_4_sub_504
                    c2c3_4_sub_505)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]
                    c2c3_4_sub_506
                    c2c3_4_sub_507))
                (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]
                    c2c3_4_sub_508
                    c2c3_4_sub_509)
                  (.node [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]
                    c2c3_4_sub_510
                    c2c3_4_sub_511))))))))

private theorem c2c3_4_sub_ok_256 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_256) := .mk rfl
private theorem c2c3_4_sub_ok_257 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_257) := .mk rfl
private theorem c2c3_4_sub_ok_258 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_258) := .mk rfl
private theorem c2c3_4_sub_ok_259 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_259) := .mk rfl
private theorem c2c3_4_sub_ok_260 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_260) := .mk rfl
private theorem c2c3_4_sub_ok_261 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_261) := .mk rfl
private theorem c2c3_4_sub_ok_262 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_262) := .mk rfl
private theorem c2c3_4_sub_ok_263 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_263) := .mk rfl
private theorem c2c3_4_sub_ok_264 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_264) := .mk rfl
private theorem c2c3_4_sub_ok_265 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_265) := .mk rfl
private theorem c2c3_4_sub_ok_266 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_266) := .mk rfl
private theorem c2c3_4_sub_ok_267 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_267) := .mk rfl
private theorem c2c3_4_sub_ok_268 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_268) := .mk rfl
private theorem c2c3_4_sub_ok_269 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_269) := .mk rfl
private theorem c2c3_4_sub_ok_270 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_270) := .mk rfl
private theorem c2c3_4_sub_ok_271 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_271) := .mk rfl
private theorem c2c3_4_sub_ok_272 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_272) := .mk rfl
private theorem c2c3_4_sub_ok_273 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_273) := .mk rfl
private theorem c2c3_4_sub_ok_274 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_274) := .mk rfl
private theorem c2c3_4_sub_ok_275 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_275) := .mk rfl
private theorem c2c3_4_sub_ok_276 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_276) := .mk rfl
private theorem c2c3_4_sub_ok_277 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_277) := .mk rfl
private theorem c2c3_4_sub_ok_278 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_278) := .mk rfl
private theorem c2c3_4_sub_ok_279 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_279) := .mk rfl
private theorem c2c3_4_sub_ok_280 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_280) := .mk rfl
private theorem c2c3_4_sub_ok_281 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_281) := .mk rfl
private theorem c2c3_4_sub_ok_282 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_282) := .mk rfl
private theorem c2c3_4_sub_ok_283 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_283) := .mk rfl
private theorem c2c3_4_sub_ok_284 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_284) := .mk rfl
private theorem c2c3_4_sub_ok_285 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_285) := .mk rfl
private theorem c2c3_4_sub_ok_286 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_286) := .mk rfl
private theorem c2c3_4_sub_ok_287 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_287) := .mk rfl
private theorem c2c3_4_sub_ok_288 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_288) := .mk rfl
private theorem c2c3_4_sub_ok_289 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_289) := .mk rfl
private theorem c2c3_4_sub_ok_290 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_290) := .mk rfl
private theorem c2c3_4_sub_ok_291 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_291) := .mk rfl
private theorem c2c3_4_sub_ok_292 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_292) := .mk rfl
private theorem c2c3_4_sub_ok_293 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_293) := .mk rfl
private theorem c2c3_4_sub_ok_294 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_294) := .mk rfl
private theorem c2c3_4_sub_ok_295 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_295) := .mk rfl
private theorem c2c3_4_sub_ok_296 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_296) := .mk rfl
private theorem c2c3_4_sub_ok_297 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_297) := .mk rfl
private theorem c2c3_4_sub_ok_298 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_298) := .mk rfl
private theorem c2c3_4_sub_ok_299 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_299) := .mk rfl
private theorem c2c3_4_sub_ok_300 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_300) := .mk rfl
private theorem c2c3_4_sub_ok_301 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_301) := .mk rfl
private theorem c2c3_4_sub_ok_302 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_302) := .mk rfl
private theorem c2c3_4_sub_ok_303 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_303) := .mk rfl
private theorem c2c3_4_sub_ok_304 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_304) := .mk rfl
private theorem c2c3_4_sub_ok_305 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_305) := .mk rfl
private theorem c2c3_4_sub_ok_306 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_306) := .mk rfl
private theorem c2c3_4_sub_ok_307 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_307) := .mk rfl
private theorem c2c3_4_sub_ok_308 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_308) := .mk rfl
private theorem c2c3_4_sub_ok_309 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_309) := .mk rfl
private theorem c2c3_4_sub_ok_310 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_310) := .mk rfl
private theorem c2c3_4_sub_ok_311 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_311) := .mk rfl
private theorem c2c3_4_sub_ok_312 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_312) := .mk rfl
private theorem c2c3_4_sub_ok_313 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_313) := .mk rfl
private theorem c2c3_4_sub_ok_314 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_314) := .mk rfl
private theorem c2c3_4_sub_ok_315 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_315) := .mk rfl
private theorem c2c3_4_sub_ok_316 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_316) := .mk rfl
private theorem c2c3_4_sub_ok_317 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_317) := .mk rfl
private theorem c2c3_4_sub_ok_318 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_318) := .mk rfl
private theorem c2c3_4_sub_ok_319 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_319) := .mk rfl
private theorem c2c3_4_sub_ok_320 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_320) := .mk rfl
private theorem c2c3_4_sub_ok_321 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_321) := .mk rfl
private theorem c2c3_4_sub_ok_322 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_322) := .mk rfl
private theorem c2c3_4_sub_ok_323 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_323) := .mk rfl
private theorem c2c3_4_sub_ok_324 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_324) := .mk rfl
private theorem c2c3_4_sub_ok_325 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_325) := .mk rfl
private theorem c2c3_4_sub_ok_326 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_326) := .mk rfl
private theorem c2c3_4_sub_ok_327 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_327) := .mk rfl
private theorem c2c3_4_sub_ok_328 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_328) := .mk rfl
private theorem c2c3_4_sub_ok_329 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_329) := .mk rfl
private theorem c2c3_4_sub_ok_330 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_330) := .mk rfl
private theorem c2c3_4_sub_ok_331 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_331) := .mk rfl
private theorem c2c3_4_sub_ok_332 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_332) := .mk rfl
private theorem c2c3_4_sub_ok_333 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_333) := .mk rfl
private theorem c2c3_4_sub_ok_334 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_334) := .mk rfl
private theorem c2c3_4_sub_ok_335 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_335) := .mk rfl
private theorem c2c3_4_sub_ok_336 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_336) := .mk rfl
private theorem c2c3_4_sub_ok_337 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_337) := .mk rfl
private theorem c2c3_4_sub_ok_338 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_338) := .mk rfl
private theorem c2c3_4_sub_ok_339 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_339) := .mk rfl
private theorem c2c3_4_sub_ok_340 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_340) := .mk rfl
private theorem c2c3_4_sub_ok_341 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_341) := .mk rfl
private theorem c2c3_4_sub_ok_342 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_342) := .mk rfl
private theorem c2c3_4_sub_ok_343 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_343) := .mk rfl
private theorem c2c3_4_sub_ok_344 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_344) := .mk rfl
private theorem c2c3_4_sub_ok_345 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_345) := .mk rfl
private theorem c2c3_4_sub_ok_346 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_346) := .mk rfl
private theorem c2c3_4_sub_ok_347 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_347) := .mk rfl
private theorem c2c3_4_sub_ok_348 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_348) := .mk rfl
private theorem c2c3_4_sub_ok_349 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_349) := .mk rfl
private theorem c2c3_4_sub_ok_350 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_350) := .mk rfl
private theorem c2c3_4_sub_ok_351 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_351) := .mk rfl
private theorem c2c3_4_sub_ok_352 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_352) := .mk rfl
private theorem c2c3_4_sub_ok_353 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_353) := .mk rfl
private theorem c2c3_4_sub_ok_354 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_354) := .mk rfl
private theorem c2c3_4_sub_ok_355 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_355) := .mk rfl
private theorem c2c3_4_sub_ok_356 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_356) := .mk rfl
private theorem c2c3_4_sub_ok_357 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_357) := .mk rfl
private theorem c2c3_4_sub_ok_358 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_358) := .mk rfl
private theorem c2c3_4_sub_ok_359 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_359) := .mk rfl
private theorem c2c3_4_sub_ok_360 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_360) := .mk rfl
private theorem c2c3_4_sub_ok_361 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_361) := .mk rfl
private theorem c2c3_4_sub_ok_362 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_362) := .mk rfl
private theorem c2c3_4_sub_ok_363 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_363) := .mk rfl
private theorem c2c3_4_sub_ok_364 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_364) := .mk rfl
private theorem c2c3_4_sub_ok_365 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_365) := .mk rfl
private theorem c2c3_4_sub_ok_366 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_366) := .mk rfl
private theorem c2c3_4_sub_ok_367 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_367) := .mk rfl
private theorem c2c3_4_sub_ok_368 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_368) := .mk rfl
private theorem c2c3_4_sub_ok_369 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_369) := .mk rfl
private theorem c2c3_4_sub_ok_370 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_370) := .mk rfl
private theorem c2c3_4_sub_ok_371 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_371) := .mk rfl
private theorem c2c3_4_sub_ok_372 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_372) := .mk rfl
private theorem c2c3_4_sub_ok_373 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_373) := .mk rfl
private theorem c2c3_4_sub_ok_374 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_374) := .mk rfl
private theorem c2c3_4_sub_ok_375 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_375) := .mk rfl
private theorem c2c3_4_sub_ok_376 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_376) := .mk rfl
private theorem c2c3_4_sub_ok_377 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_377) := .mk rfl
private theorem c2c3_4_sub_ok_378 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_378) := .mk rfl
private theorem c2c3_4_sub_ok_379 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_379) := .mk rfl
private theorem c2c3_4_sub_ok_380 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_380) := .mk rfl
private theorem c2c3_4_sub_ok_381 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_381) := .mk rfl
private theorem c2c3_4_sub_ok_382 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_382) := .mk rfl
private theorem c2c3_4_sub_ok_383 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_383) := .mk rfl
private theorem c2c3_4_sub_ok_384 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_384) := .mk rfl
private theorem c2c3_4_sub_ok_385 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_385) := .mk rfl
private theorem c2c3_4_sub_ok_386 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_386) := .mk rfl
private theorem c2c3_4_sub_ok_387 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_387) := .mk rfl
private theorem c2c3_4_sub_ok_388 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_388) := .mk rfl
private theorem c2c3_4_sub_ok_389 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_389) := .mk rfl
private theorem c2c3_4_sub_ok_390 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_390) := .mk rfl
private theorem c2c3_4_sub_ok_391 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_391) := .mk rfl
private theorem c2c3_4_sub_ok_392 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_392) := .mk rfl
private theorem c2c3_4_sub_ok_393 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_393) := .mk rfl
private theorem c2c3_4_sub_ok_394 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_394) := .mk rfl
private theorem c2c3_4_sub_ok_395 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_395) := .mk rfl
private theorem c2c3_4_sub_ok_396 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_396) := .mk rfl
private theorem c2c3_4_sub_ok_397 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_397) := .mk rfl
private theorem c2c3_4_sub_ok_398 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_398) := .mk rfl
private theorem c2c3_4_sub_ok_399 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_399) := .mk rfl
private theorem c2c3_4_sub_ok_400 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_400) := .mk rfl
private theorem c2c3_4_sub_ok_401 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_401) := .mk rfl
private theorem c2c3_4_sub_ok_402 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_402) := .mk rfl
private theorem c2c3_4_sub_ok_403 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_403) := .mk rfl
private theorem c2c3_4_sub_ok_404 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_404) := .mk rfl
private theorem c2c3_4_sub_ok_405 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_405) := .mk rfl
private theorem c2c3_4_sub_ok_406 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_406) := .mk rfl
private theorem c2c3_4_sub_ok_407 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_407) := .mk rfl
private theorem c2c3_4_sub_ok_408 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_408) := .mk rfl
private theorem c2c3_4_sub_ok_409 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_409) := .mk rfl
private theorem c2c3_4_sub_ok_410 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_410) := .mk rfl
private theorem c2c3_4_sub_ok_411 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_411) := .mk rfl
private theorem c2c3_4_sub_ok_412 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_412) := .mk rfl
private theorem c2c3_4_sub_ok_413 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_413) := .mk rfl
private theorem c2c3_4_sub_ok_414 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_414) := .mk rfl
private theorem c2c3_4_sub_ok_415 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_415) := .mk rfl
private theorem c2c3_4_sub_ok_416 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_416) := .mk rfl
private theorem c2c3_4_sub_ok_417 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_417) := .mk rfl
private theorem c2c3_4_sub_ok_418 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_418) := .mk rfl
private theorem c2c3_4_sub_ok_419 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_419) := .mk rfl
private theorem c2c3_4_sub_ok_420 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_420) := .mk rfl
private theorem c2c3_4_sub_ok_421 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_421) := .mk rfl
private theorem c2c3_4_sub_ok_422 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_422) := .mk rfl
private theorem c2c3_4_sub_ok_423 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_423) := .mk rfl
private theorem c2c3_4_sub_ok_424 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_424) := .mk rfl
private theorem c2c3_4_sub_ok_425 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_425) := .mk rfl
private theorem c2c3_4_sub_ok_426 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_426) := .mk rfl
private theorem c2c3_4_sub_ok_427 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_427) := .mk rfl
private theorem c2c3_4_sub_ok_428 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_428) := .mk rfl
private theorem c2c3_4_sub_ok_429 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_429) := .mk rfl
private theorem c2c3_4_sub_ok_430 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_430) := .mk rfl
private theorem c2c3_4_sub_ok_431 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_431) := .mk rfl
private theorem c2c3_4_sub_ok_432 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_432) := .mk rfl
private theorem c2c3_4_sub_ok_433 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_433) := .mk rfl
private theorem c2c3_4_sub_ok_434 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_434) := .mk rfl
private theorem c2c3_4_sub_ok_435 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_435) := .mk rfl
private theorem c2c3_4_sub_ok_436 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_436) := .mk rfl
private theorem c2c3_4_sub_ok_437 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_437) := .mk rfl
private theorem c2c3_4_sub_ok_438 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_438) := .mk rfl
private theorem c2c3_4_sub_ok_439 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_439) := .mk rfl
private theorem c2c3_4_sub_ok_440 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_440) := .mk rfl
private theorem c2c3_4_sub_ok_441 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_441) := .mk rfl
private theorem c2c3_4_sub_ok_442 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_442) := .mk rfl
private theorem c2c3_4_sub_ok_443 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_443) := .mk rfl
private theorem c2c3_4_sub_ok_444 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_444) := .mk rfl
private theorem c2c3_4_sub_ok_445 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_445) := .mk rfl
private theorem c2c3_4_sub_ok_446 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_446) := .mk rfl
private theorem c2c3_4_sub_ok_447 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_447) := .mk rfl
private theorem c2c3_4_sub_ok_448 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_448) := .mk rfl
private theorem c2c3_4_sub_ok_449 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_449) := .mk rfl
private theorem c2c3_4_sub_ok_450 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_450) := .mk rfl
private theorem c2c3_4_sub_ok_451 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_451) := .mk rfl
private theorem c2c3_4_sub_ok_452 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_452) := .mk rfl
private theorem c2c3_4_sub_ok_453 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_453) := .mk rfl
private theorem c2c3_4_sub_ok_454 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_454) := .mk rfl
private theorem c2c3_4_sub_ok_455 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_455) := .mk rfl
private theorem c2c3_4_sub_ok_456 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_456) := .mk rfl
private theorem c2c3_4_sub_ok_457 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_457) := .mk rfl
private theorem c2c3_4_sub_ok_458 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_458) := .mk rfl
private theorem c2c3_4_sub_ok_459 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_459) := .mk rfl
private theorem c2c3_4_sub_ok_460 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_460) := .mk rfl
private theorem c2c3_4_sub_ok_461 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_461) := .mk rfl
private theorem c2c3_4_sub_ok_462 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_462) := .mk rfl
private theorem c2c3_4_sub_ok_463 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_463) := .mk rfl
private theorem c2c3_4_sub_ok_464 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_464) := .mk rfl
private theorem c2c3_4_sub_ok_465 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_465) := .mk rfl
private theorem c2c3_4_sub_ok_466 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_466) := .mk rfl
private theorem c2c3_4_sub_ok_467 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_467) := .mk rfl
private theorem c2c3_4_sub_ok_468 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_468) := .mk rfl
private theorem c2c3_4_sub_ok_469 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_469) := .mk rfl
private theorem c2c3_4_sub_ok_470 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_470) := .mk rfl
private theorem c2c3_4_sub_ok_471 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_471) := .mk rfl
private theorem c2c3_4_sub_ok_472 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_472) := .mk rfl
private theorem c2c3_4_sub_ok_473 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_473) := .mk rfl
private theorem c2c3_4_sub_ok_474 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_474) := .mk rfl
private theorem c2c3_4_sub_ok_475 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_475) := .mk rfl
private theorem c2c3_4_sub_ok_476 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_476) := .mk rfl
private theorem c2c3_4_sub_ok_477 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_477) := .mk rfl
private theorem c2c3_4_sub_ok_478 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_478) := .mk rfl
private theorem c2c3_4_sub_ok_479 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_479) := .mk rfl
private theorem c2c3_4_sub_ok_480 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_480) := .mk rfl
private theorem c2c3_4_sub_ok_481 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_481) := .mk rfl
private theorem c2c3_4_sub_ok_482 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_482) := .mk rfl
private theorem c2c3_4_sub_ok_483 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_483) := .mk rfl
private theorem c2c3_4_sub_ok_484 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_484) := .mk rfl
private theorem c2c3_4_sub_ok_485 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_485) := .mk rfl
private theorem c2c3_4_sub_ok_486 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_486) := .mk rfl
private theorem c2c3_4_sub_ok_487 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_487) := .mk rfl
private theorem c2c3_4_sub_ok_488 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_488) := .mk rfl
private theorem c2c3_4_sub_ok_489 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_489) := .mk rfl
private theorem c2c3_4_sub_ok_490 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_490) := .mk rfl
private theorem c2c3_4_sub_ok_491 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_491) := .mk rfl
private theorem c2c3_4_sub_ok_492 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_492) := .mk rfl
private theorem c2c3_4_sub_ok_493 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_493) := .mk rfl
private theorem c2c3_4_sub_ok_494 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_494) := .mk rfl
private theorem c2c3_4_sub_ok_495 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_495) := .mk rfl
private theorem c2c3_4_sub_ok_496 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_496) := .mk rfl
private theorem c2c3_4_sub_ok_497 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_497) := .mk rfl
private theorem c2c3_4_sub_ok_498 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_498) := .mk rfl
private theorem c2c3_4_sub_ok_499 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_499) := .mk rfl
private theorem c2c3_4_sub_ok_500 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_500) := .mk rfl
private theorem c2c3_4_sub_ok_501 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_501) := .mk rfl
private theorem c2c3_4_sub_ok_502 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_502) := .mk rfl
private theorem c2c3_4_sub_ok_503 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_503) := .mk rfl
private theorem c2c3_4_sub_ok_504 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_504) := .mk rfl
private theorem c2c3_4_sub_ok_505 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_505) := .mk rfl
private theorem c2c3_4_sub_ok_506 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_506) := .mk rfl
private theorem c2c3_4_sub_ok_507 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_507) := .mk rfl
private theorem c2c3_4_sub_ok_508 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_508) := .mk rfl
private theorem c2c3_4_sub_ok_509 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_509) := .mk rfl
private theorem c2c3_4_sub_ok_510 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_510) := .mk rfl
private theorem c2c3_4_sub_ok_511 : HoldTrue (allBTree c2c3_4_checkP c2c3_4_sub_511) := .mk rfl
private theorem c2c3_4_piv_ok_1410 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1420 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1415 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1431 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1442 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1437 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1426 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1453 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1464 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1459 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1475 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1486 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1481 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1470 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1448 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1497 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1508 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1503 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1519 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1530 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1525 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_1514 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1541 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1552 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1547 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1563 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1574 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1569 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1558 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1536 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1492 : HoldTrue (c2c3_4_checkP [.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1585 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1596 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1591 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1607 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1618 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1613 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1602 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1629 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1640 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1635 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1651 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1662 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1657 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1646 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1624 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1673 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1684 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1679 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1695 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1706 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1701 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1690 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1717 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1728 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1723 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1739 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1750 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1745 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1734 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1712 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1668 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1580 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1761 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1772 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1767 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1783 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1794 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1789 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1778 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1805 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1816 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1811 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1827 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1838 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1833 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1822 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1800 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1849 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1860 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1855 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1871 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1882 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1877 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1866 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1893 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1904 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1899 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1915 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1926 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1921 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1910 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1888 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1844 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1937 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1948 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1943 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1959 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1970 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1965 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1954 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1981 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1992 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1987 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_2003 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_2014 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2009 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1998 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1976 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_2025 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2036 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2031 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2047 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2058 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2053 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2042 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2069 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2080 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2075 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2091 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2102 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2097 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2086 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2064 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2020 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_1932 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_1756 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a]) := .mk rfl
private theorem c2c3_4_piv_ok_2113 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2123 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2118 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2134 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2145 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2140 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2129 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2156 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2167 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2162 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2178 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2189 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2184 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2173 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2151 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2200 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2211 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2206 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2222 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2233 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2228 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2217 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2244 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2255 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2250 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2266 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2277 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2272 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2261 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2239 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2195 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2288 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2299 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2294 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2310 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2321 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2316 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2305 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2332 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2343 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2338 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2354 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2365 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2360 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2349 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2327 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2376 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2387 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2382 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2398 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2409 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2404 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2393 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2420 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2431 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2426 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2442 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2453 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2448 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2437 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2415 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2371 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2283 : HoldTrue (c2c3_4_checkP [.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2464 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2475 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2470 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2486 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2497 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2492 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2481 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2508 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2519 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2514 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2530 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2541 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2536 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2525 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2503 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2552 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2563 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2558 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2574 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2585 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2580 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2569 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2596 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2607 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2602 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2618 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2629 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2624 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2613 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2591 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2547 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2640 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2651 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2646 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2662 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2673 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2668 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2657 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2684 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2695 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2690 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2706 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2717 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2712 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2701 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2679 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2728 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2739 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2734 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2750 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2761 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2756 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2745 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2772 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2783 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2778 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2794 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2805 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2800 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2789 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2767 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c2]) := .mk rfl
private theorem c2c3_4_piv_ok_2723 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2635 : HoldTrue (c2c3_4_checkP [.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2459 : HoldTrue (c2c3_4_checkP [.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1]) := .mk rfl
private theorem c2c3_4_piv_ok_2108 : HoldTrue (c2c3_4_checkP [.c1,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c1,.a,.c1,.a,.c1,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2,.a,.c2]) := .mk rfl

theorem c2c3_4_right_tree_hold : HoldTrue (allBTree c2c3_4_checkP c2c3_4_right_tree) :=
  (allBTree_node_hold c2c3_4_piv_ok_2108 (allBTree_node_hold c2c3_4_piv_ok_1756 (allBTree_node_hold c2c3_4_piv_ok_1580 (allBTree_node_hold c2c3_4_piv_ok_1492 (allBTree_node_hold c2c3_4_piv_ok_1448 (allBTree_node_hold c2c3_4_piv_ok_1426 (allBTree_node_hold c2c3_4_piv_ok_1415 (allBTree_node_hold c2c3_4_piv_ok_1410 c2c3_4_sub_ok_256 c2c3_4_sub_ok_257) (allBTree_node_hold c2c3_4_piv_ok_1420 c2c3_4_sub_ok_258 c2c3_4_sub_ok_259)) (allBTree_node_hold c2c3_4_piv_ok_1437 (allBTree_node_hold c2c3_4_piv_ok_1431 c2c3_4_sub_ok_260 c2c3_4_sub_ok_261) (allBTree_node_hold c2c3_4_piv_ok_1442 c2c3_4_sub_ok_262 c2c3_4_sub_ok_263))) (allBTree_node_hold c2c3_4_piv_ok_1470 (allBTree_node_hold c2c3_4_piv_ok_1459 (allBTree_node_hold c2c3_4_piv_ok_1453 c2c3_4_sub_ok_264 c2c3_4_sub_ok_265) (allBTree_node_hold c2c3_4_piv_ok_1464 c2c3_4_sub_ok_266 c2c3_4_sub_ok_267)) (allBTree_node_hold c2c3_4_piv_ok_1481 (allBTree_node_hold c2c3_4_piv_ok_1475 c2c3_4_sub_ok_268 c2c3_4_sub_ok_269) (allBTree_node_hold c2c3_4_piv_ok_1486 c2c3_4_sub_ok_270 c2c3_4_sub_ok_271)))) (allBTree_node_hold c2c3_4_piv_ok_1536 (allBTree_node_hold c2c3_4_piv_ok_1514 (allBTree_node_hold c2c3_4_piv_ok_1503 (allBTree_node_hold c2c3_4_piv_ok_1497 c2c3_4_sub_ok_272 c2c3_4_sub_ok_273) (allBTree_node_hold c2c3_4_piv_ok_1508 c2c3_4_sub_ok_274 c2c3_4_sub_ok_275)) (allBTree_node_hold c2c3_4_piv_ok_1525 (allBTree_node_hold c2c3_4_piv_ok_1519 c2c3_4_sub_ok_276 c2c3_4_sub_ok_277) (allBTree_node_hold c2c3_4_piv_ok_1530 c2c3_4_sub_ok_278 c2c3_4_sub_ok_279))) (allBTree_node_hold c2c3_4_piv_ok_1558 (allBTree_node_hold c2c3_4_piv_ok_1547 (allBTree_node_hold c2c3_4_piv_ok_1541 c2c3_4_sub_ok_280 c2c3_4_sub_ok_281) (allBTree_node_hold c2c3_4_piv_ok_1552 c2c3_4_sub_ok_282 c2c3_4_sub_ok_283)) (allBTree_node_hold c2c3_4_piv_ok_1569 (allBTree_node_hold c2c3_4_piv_ok_1563 c2c3_4_sub_ok_284 c2c3_4_sub_ok_285) (allBTree_node_hold c2c3_4_piv_ok_1574 c2c3_4_sub_ok_286 c2c3_4_sub_ok_287))))) (allBTree_node_hold c2c3_4_piv_ok_1668 (allBTree_node_hold c2c3_4_piv_ok_1624 (allBTree_node_hold c2c3_4_piv_ok_1602 (allBTree_node_hold c2c3_4_piv_ok_1591 (allBTree_node_hold c2c3_4_piv_ok_1585 c2c3_4_sub_ok_288 c2c3_4_sub_ok_289) (allBTree_node_hold c2c3_4_piv_ok_1596 c2c3_4_sub_ok_290 c2c3_4_sub_ok_291)) (allBTree_node_hold c2c3_4_piv_ok_1613 (allBTree_node_hold c2c3_4_piv_ok_1607 c2c3_4_sub_ok_292 c2c3_4_sub_ok_293) (allBTree_node_hold c2c3_4_piv_ok_1618 c2c3_4_sub_ok_294 c2c3_4_sub_ok_295))) (allBTree_node_hold c2c3_4_piv_ok_1646 (allBTree_node_hold c2c3_4_piv_ok_1635 (allBTree_node_hold c2c3_4_piv_ok_1629 c2c3_4_sub_ok_296 c2c3_4_sub_ok_297) (allBTree_node_hold c2c3_4_piv_ok_1640 c2c3_4_sub_ok_298 c2c3_4_sub_ok_299)) (allBTree_node_hold c2c3_4_piv_ok_1657 (allBTree_node_hold c2c3_4_piv_ok_1651 c2c3_4_sub_ok_300 c2c3_4_sub_ok_301) (allBTree_node_hold c2c3_4_piv_ok_1662 c2c3_4_sub_ok_302 c2c3_4_sub_ok_303)))) (allBTree_node_hold c2c3_4_piv_ok_1712 (allBTree_node_hold c2c3_4_piv_ok_1690 (allBTree_node_hold c2c3_4_piv_ok_1679 (allBTree_node_hold c2c3_4_piv_ok_1673 c2c3_4_sub_ok_304 c2c3_4_sub_ok_305) (allBTree_node_hold c2c3_4_piv_ok_1684 c2c3_4_sub_ok_306 c2c3_4_sub_ok_307)) (allBTree_node_hold c2c3_4_piv_ok_1701 (allBTree_node_hold c2c3_4_piv_ok_1695 c2c3_4_sub_ok_308 c2c3_4_sub_ok_309) (allBTree_node_hold c2c3_4_piv_ok_1706 c2c3_4_sub_ok_310 c2c3_4_sub_ok_311))) (allBTree_node_hold c2c3_4_piv_ok_1734 (allBTree_node_hold c2c3_4_piv_ok_1723 (allBTree_node_hold c2c3_4_piv_ok_1717 c2c3_4_sub_ok_312 c2c3_4_sub_ok_313) (allBTree_node_hold c2c3_4_piv_ok_1728 c2c3_4_sub_ok_314 c2c3_4_sub_ok_315)) (allBTree_node_hold c2c3_4_piv_ok_1745 (allBTree_node_hold c2c3_4_piv_ok_1739 c2c3_4_sub_ok_316 c2c3_4_sub_ok_317) (allBTree_node_hold c2c3_4_piv_ok_1750 c2c3_4_sub_ok_318 c2c3_4_sub_ok_319)))))) (allBTree_node_hold c2c3_4_piv_ok_1932 (allBTree_node_hold c2c3_4_piv_ok_1844 (allBTree_node_hold c2c3_4_piv_ok_1800 (allBTree_node_hold c2c3_4_piv_ok_1778 (allBTree_node_hold c2c3_4_piv_ok_1767 (allBTree_node_hold c2c3_4_piv_ok_1761 c2c3_4_sub_ok_320 c2c3_4_sub_ok_321) (allBTree_node_hold c2c3_4_piv_ok_1772 c2c3_4_sub_ok_322 c2c3_4_sub_ok_323)) (allBTree_node_hold c2c3_4_piv_ok_1789 (allBTree_node_hold c2c3_4_piv_ok_1783 c2c3_4_sub_ok_324 c2c3_4_sub_ok_325) (allBTree_node_hold c2c3_4_piv_ok_1794 c2c3_4_sub_ok_326 c2c3_4_sub_ok_327))) (allBTree_node_hold c2c3_4_piv_ok_1822 (allBTree_node_hold c2c3_4_piv_ok_1811 (allBTree_node_hold c2c3_4_piv_ok_1805 c2c3_4_sub_ok_328 c2c3_4_sub_ok_329) (allBTree_node_hold c2c3_4_piv_ok_1816 c2c3_4_sub_ok_330 c2c3_4_sub_ok_331)) (allBTree_node_hold c2c3_4_piv_ok_1833 (allBTree_node_hold c2c3_4_piv_ok_1827 c2c3_4_sub_ok_332 c2c3_4_sub_ok_333) (allBTree_node_hold c2c3_4_piv_ok_1838 c2c3_4_sub_ok_334 c2c3_4_sub_ok_335)))) (allBTree_node_hold c2c3_4_piv_ok_1888 (allBTree_node_hold c2c3_4_piv_ok_1866 (allBTree_node_hold c2c3_4_piv_ok_1855 (allBTree_node_hold c2c3_4_piv_ok_1849 c2c3_4_sub_ok_336 c2c3_4_sub_ok_337) (allBTree_node_hold c2c3_4_piv_ok_1860 c2c3_4_sub_ok_338 c2c3_4_sub_ok_339)) (allBTree_node_hold c2c3_4_piv_ok_1877 (allBTree_node_hold c2c3_4_piv_ok_1871 c2c3_4_sub_ok_340 c2c3_4_sub_ok_341) (allBTree_node_hold c2c3_4_piv_ok_1882 c2c3_4_sub_ok_342 c2c3_4_sub_ok_343))) (allBTree_node_hold c2c3_4_piv_ok_1910 (allBTree_node_hold c2c3_4_piv_ok_1899 (allBTree_node_hold c2c3_4_piv_ok_1893 c2c3_4_sub_ok_344 c2c3_4_sub_ok_345) (allBTree_node_hold c2c3_4_piv_ok_1904 c2c3_4_sub_ok_346 c2c3_4_sub_ok_347)) (allBTree_node_hold c2c3_4_piv_ok_1921 (allBTree_node_hold c2c3_4_piv_ok_1915 c2c3_4_sub_ok_348 c2c3_4_sub_ok_349) (allBTree_node_hold c2c3_4_piv_ok_1926 c2c3_4_sub_ok_350 c2c3_4_sub_ok_351))))) (allBTree_node_hold c2c3_4_piv_ok_2020 (allBTree_node_hold c2c3_4_piv_ok_1976 (allBTree_node_hold c2c3_4_piv_ok_1954 (allBTree_node_hold c2c3_4_piv_ok_1943 (allBTree_node_hold c2c3_4_piv_ok_1937 c2c3_4_sub_ok_352 c2c3_4_sub_ok_353) (allBTree_node_hold c2c3_4_piv_ok_1948 c2c3_4_sub_ok_354 c2c3_4_sub_ok_355)) (allBTree_node_hold c2c3_4_piv_ok_1965 (allBTree_node_hold c2c3_4_piv_ok_1959 c2c3_4_sub_ok_356 c2c3_4_sub_ok_357) (allBTree_node_hold c2c3_4_piv_ok_1970 c2c3_4_sub_ok_358 c2c3_4_sub_ok_359))) (allBTree_node_hold c2c3_4_piv_ok_1998 (allBTree_node_hold c2c3_4_piv_ok_1987 (allBTree_node_hold c2c3_4_piv_ok_1981 c2c3_4_sub_ok_360 c2c3_4_sub_ok_361) (allBTree_node_hold c2c3_4_piv_ok_1992 c2c3_4_sub_ok_362 c2c3_4_sub_ok_363)) (allBTree_node_hold c2c3_4_piv_ok_2009 (allBTree_node_hold c2c3_4_piv_ok_2003 c2c3_4_sub_ok_364 c2c3_4_sub_ok_365) (allBTree_node_hold c2c3_4_piv_ok_2014 c2c3_4_sub_ok_366 c2c3_4_sub_ok_367)))) (allBTree_node_hold c2c3_4_piv_ok_2064 (allBTree_node_hold c2c3_4_piv_ok_2042 (allBTree_node_hold c2c3_4_piv_ok_2031 (allBTree_node_hold c2c3_4_piv_ok_2025 c2c3_4_sub_ok_368 c2c3_4_sub_ok_369) (allBTree_node_hold c2c3_4_piv_ok_2036 c2c3_4_sub_ok_370 c2c3_4_sub_ok_371)) (allBTree_node_hold c2c3_4_piv_ok_2053 (allBTree_node_hold c2c3_4_piv_ok_2047 c2c3_4_sub_ok_372 c2c3_4_sub_ok_373) (allBTree_node_hold c2c3_4_piv_ok_2058 c2c3_4_sub_ok_374 c2c3_4_sub_ok_375))) (allBTree_node_hold c2c3_4_piv_ok_2086 (allBTree_node_hold c2c3_4_piv_ok_2075 (allBTree_node_hold c2c3_4_piv_ok_2069 c2c3_4_sub_ok_376 c2c3_4_sub_ok_377) (allBTree_node_hold c2c3_4_piv_ok_2080 c2c3_4_sub_ok_378 c2c3_4_sub_ok_379)) (allBTree_node_hold c2c3_4_piv_ok_2097 (allBTree_node_hold c2c3_4_piv_ok_2091 c2c3_4_sub_ok_380 c2c3_4_sub_ok_381) (allBTree_node_hold c2c3_4_piv_ok_2102 c2c3_4_sub_ok_382 c2c3_4_sub_ok_383))))))) (allBTree_node_hold c2c3_4_piv_ok_2459 (allBTree_node_hold c2c3_4_piv_ok_2283 (allBTree_node_hold c2c3_4_piv_ok_2195 (allBTree_node_hold c2c3_4_piv_ok_2151 (allBTree_node_hold c2c3_4_piv_ok_2129 (allBTree_node_hold c2c3_4_piv_ok_2118 (allBTree_node_hold c2c3_4_piv_ok_2113 c2c3_4_sub_ok_384 c2c3_4_sub_ok_385) (allBTree_node_hold c2c3_4_piv_ok_2123 c2c3_4_sub_ok_386 c2c3_4_sub_ok_387)) (allBTree_node_hold c2c3_4_piv_ok_2140 (allBTree_node_hold c2c3_4_piv_ok_2134 c2c3_4_sub_ok_388 c2c3_4_sub_ok_389) (allBTree_node_hold c2c3_4_piv_ok_2145 c2c3_4_sub_ok_390 c2c3_4_sub_ok_391))) (allBTree_node_hold c2c3_4_piv_ok_2173 (allBTree_node_hold c2c3_4_piv_ok_2162 (allBTree_node_hold c2c3_4_piv_ok_2156 c2c3_4_sub_ok_392 c2c3_4_sub_ok_393) (allBTree_node_hold c2c3_4_piv_ok_2167 c2c3_4_sub_ok_394 c2c3_4_sub_ok_395)) (allBTree_node_hold c2c3_4_piv_ok_2184 (allBTree_node_hold c2c3_4_piv_ok_2178 c2c3_4_sub_ok_396 c2c3_4_sub_ok_397) (allBTree_node_hold c2c3_4_piv_ok_2189 c2c3_4_sub_ok_398 c2c3_4_sub_ok_399)))) (allBTree_node_hold c2c3_4_piv_ok_2239 (allBTree_node_hold c2c3_4_piv_ok_2217 (allBTree_node_hold c2c3_4_piv_ok_2206 (allBTree_node_hold c2c3_4_piv_ok_2200 c2c3_4_sub_ok_400 c2c3_4_sub_ok_401) (allBTree_node_hold c2c3_4_piv_ok_2211 c2c3_4_sub_ok_402 c2c3_4_sub_ok_403)) (allBTree_node_hold c2c3_4_piv_ok_2228 (allBTree_node_hold c2c3_4_piv_ok_2222 c2c3_4_sub_ok_404 c2c3_4_sub_ok_405) (allBTree_node_hold c2c3_4_piv_ok_2233 c2c3_4_sub_ok_406 c2c3_4_sub_ok_407))) (allBTree_node_hold c2c3_4_piv_ok_2261 (allBTree_node_hold c2c3_4_piv_ok_2250 (allBTree_node_hold c2c3_4_piv_ok_2244 c2c3_4_sub_ok_408 c2c3_4_sub_ok_409) (allBTree_node_hold c2c3_4_piv_ok_2255 c2c3_4_sub_ok_410 c2c3_4_sub_ok_411)) (allBTree_node_hold c2c3_4_piv_ok_2272 (allBTree_node_hold c2c3_4_piv_ok_2266 c2c3_4_sub_ok_412 c2c3_4_sub_ok_413) (allBTree_node_hold c2c3_4_piv_ok_2277 c2c3_4_sub_ok_414 c2c3_4_sub_ok_415))))) (allBTree_node_hold c2c3_4_piv_ok_2371 (allBTree_node_hold c2c3_4_piv_ok_2327 (allBTree_node_hold c2c3_4_piv_ok_2305 (allBTree_node_hold c2c3_4_piv_ok_2294 (allBTree_node_hold c2c3_4_piv_ok_2288 c2c3_4_sub_ok_416 c2c3_4_sub_ok_417) (allBTree_node_hold c2c3_4_piv_ok_2299 c2c3_4_sub_ok_418 c2c3_4_sub_ok_419)) (allBTree_node_hold c2c3_4_piv_ok_2316 (allBTree_node_hold c2c3_4_piv_ok_2310 c2c3_4_sub_ok_420 c2c3_4_sub_ok_421) (allBTree_node_hold c2c3_4_piv_ok_2321 c2c3_4_sub_ok_422 c2c3_4_sub_ok_423))) (allBTree_node_hold c2c3_4_piv_ok_2349 (allBTree_node_hold c2c3_4_piv_ok_2338 (allBTree_node_hold c2c3_4_piv_ok_2332 c2c3_4_sub_ok_424 c2c3_4_sub_ok_425) (allBTree_node_hold c2c3_4_piv_ok_2343 c2c3_4_sub_ok_426 c2c3_4_sub_ok_427)) (allBTree_node_hold c2c3_4_piv_ok_2360 (allBTree_node_hold c2c3_4_piv_ok_2354 c2c3_4_sub_ok_428 c2c3_4_sub_ok_429) (allBTree_node_hold c2c3_4_piv_ok_2365 c2c3_4_sub_ok_430 c2c3_4_sub_ok_431)))) (allBTree_node_hold c2c3_4_piv_ok_2415 (allBTree_node_hold c2c3_4_piv_ok_2393 (allBTree_node_hold c2c3_4_piv_ok_2382 (allBTree_node_hold c2c3_4_piv_ok_2376 c2c3_4_sub_ok_432 c2c3_4_sub_ok_433) (allBTree_node_hold c2c3_4_piv_ok_2387 c2c3_4_sub_ok_434 c2c3_4_sub_ok_435)) (allBTree_node_hold c2c3_4_piv_ok_2404 (allBTree_node_hold c2c3_4_piv_ok_2398 c2c3_4_sub_ok_436 c2c3_4_sub_ok_437) (allBTree_node_hold c2c3_4_piv_ok_2409 c2c3_4_sub_ok_438 c2c3_4_sub_ok_439))) (allBTree_node_hold c2c3_4_piv_ok_2437 (allBTree_node_hold c2c3_4_piv_ok_2426 (allBTree_node_hold c2c3_4_piv_ok_2420 c2c3_4_sub_ok_440 c2c3_4_sub_ok_441) (allBTree_node_hold c2c3_4_piv_ok_2431 c2c3_4_sub_ok_442 c2c3_4_sub_ok_443)) (allBTree_node_hold c2c3_4_piv_ok_2448 (allBTree_node_hold c2c3_4_piv_ok_2442 c2c3_4_sub_ok_444 c2c3_4_sub_ok_445) (allBTree_node_hold c2c3_4_piv_ok_2453 c2c3_4_sub_ok_446 c2c3_4_sub_ok_447)))))) (allBTree_node_hold c2c3_4_piv_ok_2635 (allBTree_node_hold c2c3_4_piv_ok_2547 (allBTree_node_hold c2c3_4_piv_ok_2503 (allBTree_node_hold c2c3_4_piv_ok_2481 (allBTree_node_hold c2c3_4_piv_ok_2470 (allBTree_node_hold c2c3_4_piv_ok_2464 c2c3_4_sub_ok_448 c2c3_4_sub_ok_449) (allBTree_node_hold c2c3_4_piv_ok_2475 c2c3_4_sub_ok_450 c2c3_4_sub_ok_451)) (allBTree_node_hold c2c3_4_piv_ok_2492 (allBTree_node_hold c2c3_4_piv_ok_2486 c2c3_4_sub_ok_452 c2c3_4_sub_ok_453) (allBTree_node_hold c2c3_4_piv_ok_2497 c2c3_4_sub_ok_454 c2c3_4_sub_ok_455))) (allBTree_node_hold c2c3_4_piv_ok_2525 (allBTree_node_hold c2c3_4_piv_ok_2514 (allBTree_node_hold c2c3_4_piv_ok_2508 c2c3_4_sub_ok_456 c2c3_4_sub_ok_457) (allBTree_node_hold c2c3_4_piv_ok_2519 c2c3_4_sub_ok_458 c2c3_4_sub_ok_459)) (allBTree_node_hold c2c3_4_piv_ok_2536 (allBTree_node_hold c2c3_4_piv_ok_2530 c2c3_4_sub_ok_460 c2c3_4_sub_ok_461) (allBTree_node_hold c2c3_4_piv_ok_2541 c2c3_4_sub_ok_462 c2c3_4_sub_ok_463)))) (allBTree_node_hold c2c3_4_piv_ok_2591 (allBTree_node_hold c2c3_4_piv_ok_2569 (allBTree_node_hold c2c3_4_piv_ok_2558 (allBTree_node_hold c2c3_4_piv_ok_2552 c2c3_4_sub_ok_464 c2c3_4_sub_ok_465) (allBTree_node_hold c2c3_4_piv_ok_2563 c2c3_4_sub_ok_466 c2c3_4_sub_ok_467)) (allBTree_node_hold c2c3_4_piv_ok_2580 (allBTree_node_hold c2c3_4_piv_ok_2574 c2c3_4_sub_ok_468 c2c3_4_sub_ok_469) (allBTree_node_hold c2c3_4_piv_ok_2585 c2c3_4_sub_ok_470 c2c3_4_sub_ok_471))) (allBTree_node_hold c2c3_4_piv_ok_2613 (allBTree_node_hold c2c3_4_piv_ok_2602 (allBTree_node_hold c2c3_4_piv_ok_2596 c2c3_4_sub_ok_472 c2c3_4_sub_ok_473) (allBTree_node_hold c2c3_4_piv_ok_2607 c2c3_4_sub_ok_474 c2c3_4_sub_ok_475)) (allBTree_node_hold c2c3_4_piv_ok_2624 (allBTree_node_hold c2c3_4_piv_ok_2618 c2c3_4_sub_ok_476 c2c3_4_sub_ok_477) (allBTree_node_hold c2c3_4_piv_ok_2629 c2c3_4_sub_ok_478 c2c3_4_sub_ok_479))))) (allBTree_node_hold c2c3_4_piv_ok_2723 (allBTree_node_hold c2c3_4_piv_ok_2679 (allBTree_node_hold c2c3_4_piv_ok_2657 (allBTree_node_hold c2c3_4_piv_ok_2646 (allBTree_node_hold c2c3_4_piv_ok_2640 c2c3_4_sub_ok_480 c2c3_4_sub_ok_481) (allBTree_node_hold c2c3_4_piv_ok_2651 c2c3_4_sub_ok_482 c2c3_4_sub_ok_483)) (allBTree_node_hold c2c3_4_piv_ok_2668 (allBTree_node_hold c2c3_4_piv_ok_2662 c2c3_4_sub_ok_484 c2c3_4_sub_ok_485) (allBTree_node_hold c2c3_4_piv_ok_2673 c2c3_4_sub_ok_486 c2c3_4_sub_ok_487))) (allBTree_node_hold c2c3_4_piv_ok_2701 (allBTree_node_hold c2c3_4_piv_ok_2690 (allBTree_node_hold c2c3_4_piv_ok_2684 c2c3_4_sub_ok_488 c2c3_4_sub_ok_489) (allBTree_node_hold c2c3_4_piv_ok_2695 c2c3_4_sub_ok_490 c2c3_4_sub_ok_491)) (allBTree_node_hold c2c3_4_piv_ok_2712 (allBTree_node_hold c2c3_4_piv_ok_2706 c2c3_4_sub_ok_492 c2c3_4_sub_ok_493) (allBTree_node_hold c2c3_4_piv_ok_2717 c2c3_4_sub_ok_494 c2c3_4_sub_ok_495)))) (allBTree_node_hold c2c3_4_piv_ok_2767 (allBTree_node_hold c2c3_4_piv_ok_2745 (allBTree_node_hold c2c3_4_piv_ok_2734 (allBTree_node_hold c2c3_4_piv_ok_2728 c2c3_4_sub_ok_496 c2c3_4_sub_ok_497) (allBTree_node_hold c2c3_4_piv_ok_2739 c2c3_4_sub_ok_498 c2c3_4_sub_ok_499)) (allBTree_node_hold c2c3_4_piv_ok_2756 (allBTree_node_hold c2c3_4_piv_ok_2750 c2c3_4_sub_ok_500 c2c3_4_sub_ok_501) (allBTree_node_hold c2c3_4_piv_ok_2761 c2c3_4_sub_ok_502 c2c3_4_sub_ok_503))) (allBTree_node_hold c2c3_4_piv_ok_2789 (allBTree_node_hold c2c3_4_piv_ok_2778 (allBTree_node_hold c2c3_4_piv_ok_2772 c2c3_4_sub_ok_504 c2c3_4_sub_ok_505) (allBTree_node_hold c2c3_4_piv_ok_2783 c2c3_4_sub_ok_506 c2c3_4_sub_ok_507)) (allBTree_node_hold c2c3_4_piv_ok_2800 (allBTree_node_hold c2c3_4_piv_ok_2794 c2c3_4_sub_ok_508 c2c3_4_sub_ok_509) (allBTree_node_hold c2c3_4_piv_ok_2805 c2c3_4_sub_ok_510 c2c3_4_sub_ok_511))))))))

end Dec01.AK4C2C3RightChecks
