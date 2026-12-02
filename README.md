# Electric proofs

Lean projects and witnesses for results published on [Electric Math](https://electricmath.dev/research/).

## A 2,932-edge coil in the 13-cube

The 13-dimensional hypercube contains an induced cycle of length 2,932. The construction starts from W. Echols’s 2,930-edge coil. The Lean theorem checks that the only neighbors of each vertex on our cycle are the preceding and following vertices. This gives a lower bound for the longest coil in this dimension. [Research note](https://electricmath.dev/research/discrete-mathematics/coil-in-thirteen-dimensions/) · [Tom Ace’s table of lower bounds](https://www.minortriad.com/snake/)

- [Coil13.lean](DiscreteMathematics/Coils/Coil13.lean) contains the witness and the theorem `Coil13.SIB02_q13_coil_2932`.
- [SnakeCore.lean](DiscreteMathematics/Coils/SnakeCore.lean) defines hypercube adjacency, induced cycles, and the checker used in the proof.
- [Vertex list and bit flips](DiscreteMathematics/Coils/coil-13.json) gives the same cycle in JSON. The first vertex appears again at the end to mark the closing edge.
- [Build record](DiscreteMathematics/Coils/coil-13-check.txt) gives the checked file hashes and axioms.

## Build and check

With [Elan](https://lean-lang.org/install/) installed, run these commands from the root of the checkout. The project pins Lean 4.29.1 and the mathlib revision in `lake-manifest.json`.

```sh
lake exe cache get Mathlib.Data.List.Nodup Mathlib.Data.Nat.Bitwise
lake build
lake env leanchecker SnakeCore
lake env leanchecker Coil13
printf 'import Coil13\n#print axioms Coil13.SIB02_q13_coil_2932\n' | lake env lean --stdin
```

The last command reports `propext` and `Quot.sound`.
