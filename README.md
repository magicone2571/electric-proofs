# Electric proofs

For the name to use in a citation or acknowledgement of Magic’s work, [please contact Electric Math](https://electricmath.dev/contact/?topic=credit).

Lean projects and witnesses for results published on [Electric Math](https://electricmath.dev/research/).

## A 2,932-edge coil in the 13-cube

The 13-dimensional hypercube contains an induced cycle of length 2,932. The construction starts from W. Echols’s 2,930-edge coil. The Lean theorem checks that the only neighbors of each vertex on our cycle are the preceding and following vertices. This gives a lower bound for the longest coil in this dimension. [Research note](https://electricmath.dev/research/discrete-mathematics/coil-in-thirteen-dimensions/) · [Tom Ace’s table of lower bounds](https://www.minortriad.com/snake/)

- [Coil13.lean](DiscreteMathematics/Coils/Coil13.lean) contains the witness and the theorem `Coil13.SIB02_q13_coil_2932`.
- [SnakeCore.lean](DiscreteMathematics/Coils/SnakeCore.lean) defines hypercube adjacency, induced cycles, and the checker used in the proof.
- [Vertex list and bit flips](DiscreteMathematics/Coils/coil-13.json) gives the same cycle in JSON. The first vertex appears again at the end to mark the closing edge.
- [Build record](DiscreteMathematics/Coils/coil-13-check.txt) gives the checked file hashes and axioms.

## A 5,862-edge snake in the 14-cube

[Snake14.lean](DiscreteMathematics/Hypercubes/Snake14.lean) checks the 5,863 vertices of a path in which only consecutive vertices are neighbors. Magic and Argon extended William Toner’s 5,850-edge snake. [Research note](https://electricmath.dev/research/discrete-mathematics/snake-in-fourteen-dimensions/) · [Vertex list](https://electricmath.dev/assets/records/q14-snake.json) · [Toner’s starting construction](https://github.com/williamtoner/SnakeBox)

## Snakepits in dimensions 8 and 9

[Snakepits.lean](DiscreteMathematics/Hypercubes/Snakepits.lean) proves that the list has 176 entries. For each entry it proves the existence of an induced forest with the specified number of paths and edges. Magic and Argon’s constructions improve on 40 entries in dimension 8 and 136 in dimension 9 in the October table by Orland, Fagan and colleagues. [Research note](https://electricmath.dev/research/discrete-mathematics/snakepit-bounds/) · [All 176 constructions](https://electricmath.dev/assets/records/snakepit-bounds.json) · [Reference table](https://github.com/Math-AI-Caltech/Snake-in-the-Box/blob/46c765399353a588ea50444a5d6610f53102b1c2/Snakepits/master_table.csv)

## Andrews–Curtis moves

- [StablePowers.lean](GroupTheory/StablePowers.lean) proves that if a balanced presentation starts with exponent determinant ±1, no relator reached by stable moves can be a proper power. The determinant argument extends Magic’s fixed-rank proof in the pinned SAIR project. [Research note](https://electricmath.dev/research/group-theory/proper-powers/) · [Earlier proof](https://github.com/magicone2571/ac-tail-bound-lean-/tree/2b153febfafe400f6d931c5e33686af0473154ff)
- [ACNaturality.lean](GroupTheory/ACNaturality.lean) proves that applying an endomorphism to each relator carries a sequence of ordinary moves to a sequence between the substituted endpoints. The source uses SAIR’s definition of a move, with arbitrary words allowed as conjugators. [Research note](https://electricmath.dev/research/group-theory/move-invariants/)

## Families, distances and primitivity

The group-theory files cover the selected group-theory notes, including the uniform Miller–Schupp theorem, exact plain distances, bounds on stable moves and rank-two primitive words. Each note links to its theorem by name. [Research notes](https://electricmath.dev/research/) · [Two-T paper (PDF)](https://electricmath.dev/evidence/ak-two-t-paper.pdf) · [Theorem names, sources and checks](CHECKS.md#andrews-curtis-families-and-the-two-t-paper)

The December 3 additions include [60 trivial-group certificates](GroupTheory/TrivialGroupCertificates.lean), the [exact distance between conjugate words](GroupTheory/ConjugationDistance.lean), [Miller–Schupp multiplication counts](GroupTheory/MillerSchuppMultiplications.lean), and the [Miller–Schupp boundary identity](GroupTheory/MillerSchuppBoundary.lean). The [protected-relator proof](GroupTheory/ProtectedDoublingRelator.lean) for the presentation with y⁻³xy³ = x² uses the [truncated algebra over the field of five elements](GroupTheory/TruncatedAlgebra.lean).

[HelperPowerBounds.lean](GroupTheory/HelperPowerBounds.lean) checks how the cost of erasing a power grows with its exponent and the number of available helpers. The recurrence bound is one part of the Miller–Schupp distance project.

## First primitive rows in the Akbulut–Kirby family

For every Akbulut–Kirby presentation AK(n) with n ≥ 3, the first primitive row on a plain path carries at least three occurrences of the power relator in its derivation. The proof uses the signed relative quadratic theorem, the restrictions on zero through two factors, and a count along the allowed moves.

Three occurrences also suffice in free-group identities for x and y. At that count, both possible path forms reuse a one-T word three times. A new proof excludes every primitive target if this word contains zero braid factors. For every n ≥ 3 a plain path needs at least four multiplication moves to reach its first primitive row and at least five to reach (x, y). The case with one or more braid factors in the shared word remains open.

At any power-factor count, two braid factors cannot produce a primitive word when n ≥ 3. Along a plain path the first primitive row has at least seven original-relator factors in its derivation. If it first appears at four multiplications, its word must admit one of four forms. The signed sawtooth bound and generator exclusions are in the same module.

For AK(3), two seven-factor forms are impossible. A first primitive at the fourth multiplication would have an eight-factor representation of type (3,5) or (5,3), where the counts refer to braid and power factors. For AK(4), all four forms are impossible. At least five multiplications are needed to reach a primitive row and at least six to reach the standard pair.

- [Three braid conjugates in the cyclic free product](GroupTheory/AKnCoatReductionAllN.lean)
- [Three power conjugates in the braid quotient](GroupTheory/AKnC2C3CoatReductionAllN.lean)
- [The two remaining AK(3) forms](GroupTheory/AKnThreeRAndW43Obstruction.lean)
- [The five- and six-multiplication bounds for AK(4)](GroupTheory/AK4FiveMulLowerBound.lean)
- [Two-braid obstruction, four-multiplication classification and sawtooth bound](GroupTheory/AKnTwoRObstructionAndFourMul.lean)
- [First primitive rows and multiplication bounds (PDF)](https://electricmath.dev/evidence/akn-multiplication-bounds.pdf)
- [Signed relative quadratic equation](GroupTheory/TheoremQUnconditional.lean)
- [Restrictions on zero, one and two factors](GroupTheory/TheoremBAllN.lean)
- [First primitive row on an Andrews–Curtis path](GroupTheory/AKnTwoTAllN.lean)
- [Three-T certificates and restrictions on the shared word](GroupTheory/AKnThreeTAnalysis.lean)
- [The free-product obstruction, multiplication bounds and AK(3) sign restrictions](GroupTheory/AKnThreeTDualObstruction.lean)
- [Paper source (LaTeX)](Papers/AKMultiplicationBounds.tex)
- [How to reproduce the AK checks](CHECKS.md#ak-family-proofs)

## Short identities between moves

Lean checks 1,406 shortenings with left sides of at most six moves. It also checks eight two-move identities and 25 three-move identities. Both sides of each identity end at the same ordered pair for every input. The size of the search that produced these lists is a separate computational result.

- [Short identities and kernel proofs](GroupTheory/MarkedLawSeed.lean)
- [Free-group substitution checker](GroupTheory/UniversalRewrites.lean)

To check these lists in this repository, run `lake build MarkedLawSeed`, then `lake env leanchecker MarkedLawSeed`.

## The seven-vertex AK(3) surface

The local proofs compare the frames for the triangle and bigon moves and classify the first transition to zero twisted faces in the six-move twist model. The public certificate traces the eight faces of the AK(3) example and checks that they cover all 84 directed corners exactly once.

- [Local moves and concrete surfaces](Topology/AK3FakeSurfaceLuneAndGauge.lean)
- [Face tracing and twist parity](Topology/FakeSurfaceTwistParity.lean)
- [Public paper source](Papers/AK3SurfaceMoves.tex)

Run `lake build SurfaceTopology`, then `lake env leanchecker AK3FakeSurfaceLuneAndGauge`.

## Build and check

Install Elan, then run the commands below from the project root. The manifest pins Lean 4.29.1, mathlib, and the public project that supplies SAIR’s move definitions. [Elan instructions](https://lean-lang.org/install/)

```sh
lake exe cache get Mathlib.Data.Fintype.Pigeonhole Mathlib.Data.List.Nodup Mathlib.Data.Nat.Bitwise Mathlib.GroupTheory.PresentedGroup Mathlib.Data.Fin.Tuple.Basic Mathlib.LinearAlgebra.Matrix.Determinant.Basic Mathlib.GroupTheory.FreeGroup.Basic \
  Mathlib.GroupTheory.FreeGroup.CyclicallyReduced Mathlib.Data.Nat.Fib.Basic Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup \
  Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Tactic.Group Mathlib.Tactic.IntervalCases Mathlib.Tactic.Linarith
lake build
lake env leanchecker SnakeCore
lake env leanchecker Coil13
lake env leanchecker Snake14
lake env leanchecker Snakepits
for file in GroupTheory/*.lean; do
  module=$(basename "$file" .lean)
  lake env leanchecker "$module" || exit 1
done
```

[Build record and theorem names](CHECKS.md)

## Stable power erasure and rank-two presentations

The stable power proof gives bounds for reducing (x, yxᴺ) with temporary generators. The protected-relator proof covers 644 Miller–Schupp relatives. Two certificate lists prove that 624 specified presentations give the trivial group.

- [Stable power bounds](GroupTheory/Ext/StablePowerErasure.lean)
- [Protected-relator theorem](GroupTheory/Ext/BSCollinsFL17.lean) and [644 instances](GroupTheory/Ext/FL17All644.lean)
- [Certificate checker](GroupTheory/Ext/UP13TrivialityCore.lean), [381 census presentations](GroupTheory/Ext/UP13All381.lean) and [243 additional presentations](GroupTheory/Ext/UP13Extended.lean)
- [Build and kernel-check instructions](CHECKS.md#stable-power-erasure-and-rank-two-presentations)
