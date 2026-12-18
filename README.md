# Electric proofs

Lean proofs, constructions and verification records from [Electric Math](https://electricmath.dev/research/). For the name to use when citing Magic’s work, [contact Electric Math](https://electricmath.dev/contact/?topic=credit).

## 18 December 2026

| Start here | What you can check |
| --- | --- |
| [AK(3) proof archive](Verification/AK3-L20.md) | Five multiplications to one primitive row, six to two and the separate 35-letter peak bound |
| [Unit-distance graphs](DiscreteGeometry/README.md) | Five colours on 12 points, fractional colouring on 22 points, six colours on 117 points and girth six on 634 points |
| [Hypercube constructions](#hypercube-constructions) | Nine snakes and coils across four dimensions and a new snakepit in dimension nine |
| [Stable power erasure](#stable-power-erasure-and-rank-two-presentations) | Matching logarithmic bounds when the number of generators may grow |
| [Corrections and verification](CHECKS.md) | Which statements Lean checks, what was computed separately and which conclusions changed |
| [December research notes](Verification/NOTES.md) | 59 new or revised notes since the 4 December release, with the evidence label for each claim |
| [Download index](Verification/DOWNLOADS.md) | The AK3-L20 archive and the 35 individual Lean downloads |

There are two Lean projects. Run commands from the directory in the first column so Elan selects the correct toolchain.

| Directory | Lean | First build |
| --- | --- | --- |
| Repository root | 4.29.1 | [Root build instructions](#build-and-check) |
| `DiscreteGeometry/` | 4.36.0 | [Graph build instructions](DiscreteGeometry/README.md#build-and-check) |

## Hypercube constructions

A snake is an induced path. A coil is an induced cycle. The table counts edges. Each number links to the Lean witness for that length. These constructions give lower bounds. A longer path or cycle could exist.

| Dimension | Snake | Coil | Symmetric coil |
| --- | ---: | ---: | ---: |
| 12 | [1,482](DiscreteMathematics/Hypercubes/Q12Snake1482.lean) | — | — |
| 13 | — | [2,932](DiscreteMathematics/Coils/Coil13.lean) | [2,928](DiscreteMathematics/Hypercubes/Q13SymCoil2928.lean) |
| 14 | [5,866](DiscreteMathematics/Hypercubes/Q14Snake5866.lean) | [5,840](DiscreteMathematics/Hypercubes/Q14Coil5840.lean) | [5,812](DiscreteMathematics/Hypercubes/Q14SymCoil5812.lean) |
| 15 | [11,720](DiscreteMathematics/Hypercubes/Q15Snake11720.lean) | [11,686](DiscreteMathematics/Hypercubes/Q15Coil11686.lean) | [11,652](DiscreteMathematics/Hypercubes/Q15SymCoil11652.lean) |

The [coordinate sequences](DiscreteMathematics/Hypercubes/hypercube-records-2026-12.json) start at zero. Each hexadecimal digit gives the index of the bit to flip. For a coil the final flip returns to zero.

The [223-component witness](DiscreteMathematics/Hypercubes/Q9Snakepit223.lean) adds a 177th snakepit improvement. Four paths and 219 isolated vertices improve the previous edge count by two. The [vertex list](DiscreteMathematics/Hypercubes/q9-snakepit-223.json) is separate from the original collection of 176.

## A 2,932-edge coil in the 13-cube

The 13-dimensional hypercube contains an induced cycle of length 2,932. The construction starts from W. Echols’s 2,930-edge coil. The Lean theorem checks that the only neighbors of each vertex on our cycle are the preceding and following vertices. This gives a lower bound for the longest coil in this dimension. [Research note](https://electricmath.dev/research/discrete-mathematics/coil-in-thirteen-dimensions/) · [Tom Ace’s table of lower bounds](https://www.minortriad.com/snake/)

- [Coil13.lean](DiscreteMathematics/Coils/Coil13.lean) contains the witness and the theorem `Coil13.SIB02_q13_coil_2932`.
- [SnakeCore.lean](DiscreteMathematics/Coils/SnakeCore.lean) defines hypercube adjacency, induced cycles, and the checker used in the proof.
- [Vertex list and bit flips](DiscreteMathematics/Coils/coil-13.json) gives the same cycle in JSON. The first vertex appears again at the end to mark the closing edge.
- [Build record](DiscreteMathematics/Coils/coil-13-check.txt) gives the checked file hashes and axioms.

## A 5,862-edge snake in the 14-cube

This is the earlier construction. The [four intermediate paths](DiscreteMathematics/Hypercubes/SnakeEdits.lean) document the edits leading to 5,862. The December witness above reaches 5,866.

[Snake14.lean](DiscreteMathematics/Hypercubes/Snake14.lean) checks the 5,863 vertices of a path in which only consecutive vertices are neighbors. Magic and Argon extended William Toner’s 5,850-edge snake. [Research note](https://electricmath.dev/research/discrete-mathematics/snake-in-fourteen-dimensions/) · [Vertex list](https://electricmath.dev/assets/records/q14-snake.json) · [Toner’s starting construction](https://github.com/williamtoner/SnakeBox)

## Snakepits in dimensions 8 and 9

The original file covers 176 cases. The separate 223-component witness above brings the total to 177.

[Snakepits.lean](DiscreteMathematics/Hypercubes/Snakepits.lean) proves that the list has 176 entries. For each entry it proves the existence of an induced forest with the specified number of paths and edges. Magic and Argon’s constructions improve on 40 entries in dimension 8 and 136 in dimension 9 in the October table by Orland, Fagan and colleagues. [Research note](https://electricmath.dev/research/discrete-mathematics/snakepit-bounds/) · [All 176 constructions](https://electricmath.dev/assets/records/snakepit-bounds.json) · [Reference table](https://github.com/Math-AI-Caltech/Snake-in-the-Box/blob/46c765399353a588ea50444a5d6610f53102b1c2/Snakepits/master_table.csv)

## Andrews–Curtis moves

- [StablePowers.lean](GroupTheory/StablePowers.lean) proves that if a balanced presentation starts with exponent determinant ±1, no relator reached by stable moves can be a proper power. The determinant argument extends Magic’s fixed-rank proof in the pinned SAIR project. [Research note](https://electricmath.dev/research/group-theory/proper-powers/) · [Earlier proof](https://github.com/magicone2571/ac-tail-bound-lean-/tree/2b153febfafe400f6d931c5e33686af0473154ff)
- [ACNaturality.lean](GroupTheory/ACNaturality.lean) proves that applying an endomorphism to each relator carries a sequence of ordinary moves to a sequence between the substituted endpoints. The source uses SAIR’s definition of a move, with arbitrary words allowed as conjugators. [Research note](https://electricmath.dev/research/group-theory/move-invariants/)

## Families, distances and primitivity

The group-theory files cover the selected group-theory notes, including the uniform Miller–Schupp theorem, exact plain distances, bounds on stable moves and rank-two primitive words. Each note links to its theorem by name. [Research notes](https://electricmath.dev/research/) · [Two-T paper (PDF)](https://electricmath.dev/evidence/ak-two-t-paper.pdf) · [Theorem names, sources and checks](CHECKS.md#andrews-curtis-families-and-the-two-t-paper)

The December 3 additions include [60 trivial-group certificates](GroupTheory/TrivialGroupCertificates.lean), the [exact distance between conjugate words](GroupTheory/ConjugationDistance.lean), [Miller–Schupp multiplication counts](GroupTheory/MillerSchuppMultiplications.lean), and the [Miller–Schupp boundary identity](GroupTheory/MillerSchuppBoundary.lean). The [protected-relator proof](GroupTheory/ProtectedDoublingRelator.lean) for the presentation with y⁻³xy³ = x² uses the [truncated algebra over the field of five elements](GroupTheory/TruncatedAlgebra.lean).

[HelperPowerBounds.lean](GroupTheory/HelperPowerBounds.lean) checks how the cost of erasing a power grows with its exponent and the number of available helpers. The recurrence bound is one part of the Miller–Schupp distance project.

## First primitive rows in the Akbulut–Kirby family

AK(3) remains open. Every plain solution would need at least six multiplications and reach at least 35 letters across the two freely reduced words. The peak comes from a corrected December computation. The original 35-letter claim remains withdrawn.

- [Proof download and build instructions](Verification/AK3-L20.md)
- [Cap-34 results and verified connections](Verification/ak3-length-cap34.json)
- [Earlier cap-33 results](Verification/ak3-length-floor.json)

For every Akbulut–Kirby presentation AK(n) with n ≥ 3, the first primitive row on a plain path carries at least three occurrences of the power relator in its derivation. The proof uses the signed relative quadratic theorem, the restrictions on zero through two factors, and a count along the allowed moves.

Three occurrences also suffice in free-group identities for x and y. At that count, both possible path forms reuse a one-T word three times. The free-product argument excludes every primitive target if this word contains zero braid factors. For every n ≥ 3 a plain path needs at least four multiplication moves to reach its first primitive row and at least five to reach (x, y). The general case with braid factors in the shared word remains open. The restrictions below narrow it further.

At any power-factor count, two braid factors cannot produce a primitive word when n ≥ 3. Along a plain path the first primitive row has at least seven original-relator factors in its derivation. If it first appears at four multiplications, its word must admit one of four forms. The signed sawtooth bound and generator exclusions are in the same module.

For AK(3), the first reduction left the two eight-factor patterns (3,5) and (5,3). The new proof closes both at four multiplications, with no limit on conjugating word length. AK(3) and AK(4) now have separate proofs of the same lower bounds. A first primitive row costs at least five multiplications and reaching two costs at least six.

- [Three braid conjugates in the cyclic free product](GroupTheory/AKnCoatReductionAllN.lean)
- [Three power conjugates in the braid quotient](GroupTheory/AKnC2C3CoatReductionAllN.lean)
- [Earlier reduction to two AK(3) forms](GroupTheory/AKnThreeRAndW43Obstruction.lean)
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

- [Cellular and extended searches through eleven vertices](Verification/ak3-surfaces-eleven.json)
- [Local moves and concrete surfaces](Topology/AK3FakeSurfaceLuneAndGauge.lean)
- [Face tracing and twist parity](Topology/FakeSurfaceTwistParity.lean)
- [Public paper source](Papers/AK3SurfaceMoves.tex)

Run `lake build SurfaceTopology`, then `lake env leanchecker AK3FakeSurfaceLuneAndGauge`.

## Stable power erasure and rank-two presentations

How many stable moves does it take to reduce (x, yxᴺ) to the empty presentation? With room to add generators, the answer grows as Θ(log N). Every move sequence has length at least ⌊log₂(N + 2)⌋. The construction in [StablePowerLogN.lean](GroupTheory/StablePowerLogN.lean) gives an upper bound of 68(⌊log₂ N⌋ + 1) for N ≥ 2. The construction leaves intermediate word lengths unrestricted. A logarithmic bound at fixed rank remains open.

The protected-relator proof covers 644 Miller–Schupp relatives. Two certificate lists prove that 624 specified presentations give the trivial group. This conclusion concerns the presented groups. It does not supply Andrews–Curtis paths. The [census](Verification/rank-two-census.json) records the separate steps used to group related presentations.

- [Stable power bounds](GroupTheory/Ext/StablePowerErasure.lean)
- [Protected-relator theorem](GroupTheory/Ext/BSCollinsFL17.lean) and [644 instances](GroupTheory/Ext/FL17All644.lean)
- [Certificate checker](GroupTheory/Ext/UP13TrivialityCore.lean), [381 census presentations](GroupTheory/Ext/UP13All381.lean) and [243 additional presentations](GroupTheory/Ext/UP13Extended.lean)
- [Build and kernel-check instructions](CHECKS.md#stable-power-erasure-and-rank-two-presentations)

## Build and check

Install [Elan](https://lean-lang.org/install/) and run the following from the repository root. The toolchain file selects Lean 4.29.1. The manifest pins mathlib and SAIR’s move definitions. The first build can take time, especially for the large hypercube witnesses. Set `LEAN_NUM_THREADS=3` to limit the number of simultaneous build jobs.

```sh
lake exe cache get
lake build
lake env leanchecker Q14Snake5866
lake env leanchecker StablePowerLogN
```

For a smaller first check, use `lake build Q14Snake5866` in place of the full build and check just that module. The large rank-two census has [separate build instructions](CHECKS.md#stable-power-erasure-and-rank-two-presentations). The [verification record](CHECKS.md) lists the new modules and their checks.

The [Miller–Schupp inspection file](Inspection/MsFamilyTheorems.lean) prints statements from two archived modules. It is outside the default build. The [standalone arithmetic lemma](GroupTheory/BlockChoice.lean) checks a bound given a move count.
