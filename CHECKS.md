# Verification record

## 18 December 2026

The AK(3) archive has its own Lake project. The first primitive row requires at least five multiplications and two primitive rows require at least six. The separate cap-34 enumeration gives a peak of at least 35 letters.

- [AK3-L20 sources, scope and replay instructions](Verification/AK3-L20.md)
- [Verification and checksum](Verification/ak3-l20.json)
- [Corrected peak-length evidence](Verification/ak3-length-cap34.json)

## 16 December 2026

The two projects have separate toolchains. Run each command from the stated directory. The earlier records below describe their original snapshots. For example, the 176-entry theorem still checks the original list. The new witness has its own theorem.

- [Download map](Verification/DOWNLOADS.md) · 35 website names, 34 distinct files. Two aliases point to the same inspection file.
- [Research index](Verification/NOTES.md) · December additions and revisions, with evidence labels.
- [File digests](Verification/SHA256SUMS) · From the repository root run `sha256sum -c Verification/SHA256SUMS`. This checks file identity. Follow the build instructions below for mathematical verification.

### Root project · Lean 4.29.1

The root build uses `autoImplicit = false` and treats warnings as errors. Run `lake build` first. The following loop replays the 22 additional root modules with Lean’s kernel checker.

```sh
while read -r module; do
  lake env leanchecker "$module" || exit 1
done < Verification/ROOT-MODULES.txt
```

| Evidence | What the files establish |
| --- | --- |
| [Cube witnesses](Verification/cube-proof-checks.json) | Eight December paths or cycles and the Q9 snakepit. The ninth path or cycle in the table uses the original Coil13 proof. |
| [Four intermediate snakes](DiscreteMathematics/Hypercubes/SnakeEdits.lean) | The four intermediate Q14 paths leading to 5,862 edges. The 5,866-edge construction is a separate certificate. |
| [Stable power erasure](GroupTheory/StablePowerLogN.lean) | `Ext.StablePowerLogN.shear_exact_theta_logN` proves both the all-rank lower bound and a matching order of growth when rank can grow. |
| [Tower, window, torus and dyadic checks](Verification/group-proof-checks.json) | The tower bound assumes the build inequalities. SplitWindow checks peak arithmetic. The torus result distinguishes an exact annular count from disk lower bounds. |
| [Family checks](Verification/december-rechecks.json) | Cached conjugations, power relations, a torus factorization and block arithmetic have separate hypotheses. |
| [Other root modules](Verification/ROOT-MODULES.txt) | ClassBoundary checks quotient identities. MSConjugation proves the need for an x-conjugation for n ≥ 2. ShortWordCount counts 92 candidates. |

### Unit distances · Lean 4.36.0

Follow the [geometry instructions](DiscreteGeometry/README.md) to build the eight certificate modules, including the seven-point spindle. In particular, the 12-point geometry and the 634-point drawing use separate interval calculations. A separate LRAT check supplies the 117-point lower bound. For 22 points Lean proves the fractional value, while the 22 deletion checks are separate computations.

### Corrections and scope

- **AK(3).** The original cap-33 audit gave a floor of 34. The patched December run above supersedes that floor. The corrected four-multiplication templates have factor counts (3,4) and (3,5).
- **Folding.** Of the 1,203 improvements in the audit, 272 beat an earlier record and 931 shortened a record already held.
- **Tilted cell count.** [FL22DyadicChain](GroupTheory/FL22DyadicChain.lean) gives the counterexample at k = −1,026 and the corrected expression. The definition includes a fixed contribution of 128.
- **Miller–Schupp.** [MsFamilyTheorems](Inspection/MsFamilyTheorems.lean) requires `Ext.MSPlainComposite` and `Ext.MSLinearStableTower`. These archived dependencies are outside the public tree. The [archived check record](Verification/december-family-proof-checks.json) identifies their hashes. [BlockChoice](GroupTheory/BlockChoice.lean) proves an arithmetic implication only.
- **Group certificates.** The 624 Lean certificates establish group triviality for individual presentations. The [census mapping](Verification/rank-two-census.json) covers 602 of 934 clusters before the final merge. The separate plain-text replay covers 381 examples.

[Full correction history](https://electricmath.dev/research/computational-methods/research-corrections/)

## Verification record, 2 December 2026

The public modules compiled with Lean 4.29.1 and mathlib at `5e932f97dd25535344f80f9dd8da3aab83df0fe6`. The build uses `autoImplicit = false` and treats warnings as errors. The four new modules also passed standalone kernel replay with `leanchecker`. The archive proofs had previously been rebuilt in a separate AI-assisted review.

| Public source | What it checks | SHA-256 |
| --- | --- | --- |
| [SnakeCore.lean](DiscreteMathematics/Coils/SnakeCore.lean) | Shared definitions and verifier soundness | `ee454f453501dbeee2233a22e90f60cde18563f7392185aa322c50a19bb28532` |
| [Snake14.lean](DiscreteMathematics/Hypercubes/Snake14.lean) | Induced path and edge count | `c45192a8cf998db42597d763878c648758fd3d4f2dbeda25f2403cd72836757d` |
| [Snakepits.lean](DiscreteMathematics/Hypercubes/Snakepits.lean) | 176 entries and 176 existence proofs | `24bc59c624e2b2b947148f65546ade705e876f8d06a9705d66b597250680a428` |
| [ACNaturality.lean](GroupTheory/ACNaturality.lean) | Substitution preserves ordinary reachability | `04b7b378024e41a8f906dd289bb61831ccd33f6da8104045507e0c77702186f9` |
| [StablePowers.lean](GroupTheory/StablePowers.lean) | Stable determinant invariance and proper powers | `fa9a987aa6f0f2aa956f2dd5c86ecb9d0c481f20f70b608ed0ccfc6d887fde4f` |

## Exported theorems

```text
'Snake14.SIB01_q14_snake_5862' depends on axioms: [propext, Quot.sound]
'Snakepits.sib03Specs176_count' depends on axioms: [propext]
'Snakepits.SIB03_all_176_snakepits_verified' depends on axioms: [propext, Quot.sound]
'ACNaturality.mapReachable' depends on axioms: [propext, Quot.sound]
'StablePowers.T3_no_proper_power_stable' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The public JSON for the 14-cube snake contains 5,863 distinct vertices in path order. Checking their one-bit neighbors gives exactly 5,862 path edges and zero chords. For the snakepits, a separate check took each JSON vertex set, counted its connected components and edges, and checked that each component was a path. All 176 pairs of dimension and component count were distinct. Every previous edge count matched the pinned table, and the gains ranged from one to 14 edges. The comparison with the historical table is a separate data check. [October table](https://github.com/Math-AI-Caltech/Snake-in-the-Box/blob/46c765399353a588ea50444a5d6610f53102b1c2/Snakepits/master_table.csv)

The normal-closure result used in the accompanying group-theory note comes from the project’s public SAIR dependency at `2b153febfafe400f6d931c5e33686af0473154ff`. Its group module also passed compilation and kernel replay.

[Build instructions](README.md#build-and-check) · [Earlier coil build record](DiscreteMathematics/Coils/coil-13-check.txt)

## Andrews-Curtis families and the two-T paper

Lean 4.29.1 built all nineteen files below with warnings treated as errors. Each file passed standalone kernel replay. The table lists the public source, its SHA-256 digest and the statement or statements checked for the accompanying notes.

| Source | Result | SHA-256 |
| --- | --- | --- |
| [AKQuadraticCore](GroupTheory/AKQuadraticCore.lean) | Trace calculations for the two-T bound | `f0ab11e07508b6997541f0c69f6bbca1eb5cc09fd3fbd109010fce4e6fd2d4b6` |
| [RelativeQuadratic](GroupTheory/RelativeQuadratic.lean) | Nielsen’s primitive conjugacy theorem and the conditional trace obstruction | `179fce62c1de2a39b33cb02c5e23458bfc214d2b6e5979254036075cdef67899` |
| [MillerSchupp](GroupTheory/MillerSchupp.lean) | The uniform Miller–Schupp family | `1437dffcc57208703d6d923b0b5c4b86914f3dac38b644c9755fe0743467faa0` |
| [ShearDistance](GroupTheory/ShearDistance.lean) | Exact distance of a shear | `a953c767e21d830ac4428644e62f439f80d5403bc700073d5aca3b0a1fa3e74d` |
| [FibonacciBound](GroupTheory/FibonacciBound.lean) | Multiplication counts on plain and signed stable paths | `9f95b3f5ae23af089a903fb42cd526fcc7666d465fcf652b224c48052011b810` |
| [UniversalRewrites](GroupTheory/UniversalRewrites.lean) | 627 strictly shorter identities on all starting pairs | `7b257c59d71fe2e78dd95aa566ecc0be00215bb7b8fb40150933a00d8da352e7` |
| [PrimitiveShort](GroupTheory/PrimitiveShort.lean) | Primitivity of short words with coprime exponent sums | `038b3567b8d25f0a1bdacedb473422d226fc3ca9990265f5238a96715807c5fe` |
| [TwoEvent](GroupTheory/TwoEvent.lean) | The finite two-multiplication criterion for a fixed donor | `0053160f06b862596f4e1faac2f4709031d1047ad0009667373a6732944201a9` |
| [CommutatorBound](GroupTheory/CommutatorBound.lean) | Commutator obstruction beyond the relative matrix distance | `021180881b3478450e987fcc74411b5f85591aba90b6aef90198a9c227bcd60c` |
| [TraceGuard](GroupTheory/TraceGuard.lean) | Guarded trace invariance and its signed-move translation | `0630a08c26265d09a7a7e56e2ef21effaf63045f138f03a155dd902818a680d3` |
| [MoveLaws](GroupTheory/MoveLaws.lean) | Two identities on arbitrary relator pairs | `50d83293dcdb6cdd896926006ee3b83a277e37e26817be664c21fa4056b3806a` |
| [QuotientBound](GroupTheory/QuotientBound.lean) | Lower bounds from a homomorphic image | `16f71a73daec9f5ea166b9a95b405b8b2ead2b37149a552832aab552a5c97958` |
| [MS5Conjugations](GroupTheory/MS5Conjugations.lean) | Three conjugations are necessary for MS(5) | `e46cecccec2dfacd6867fc37232f5c709782bbe35ee87bc086de2af8d3896bad` |
| [TwoFamilies](GroupTheory/TwoFamilies.lean) | Two more infinite families of ordinary reductions | `5e86d3408ae14186d8669e5c3522ea985b042b82463c4a929d4d912732d6d6f8` |
| [CommonBasis](GroupTheory/CommonBasis.lean) | A change of basis for the CF04 family | `652272c0136c85e8f48ee79df324a4da70ab1136f445221f5b550bd4a579170e` |
| [LinearDistance](GroupTheory/LinearDistance.lean) | Exact plain distance m + 3 | `f60572de55bc47951b06d7b5808adf7ea46afccf5c5c1ae3edae73ff3190a9fb` |
| [OneHelper](GroupTheory/OneHelper.lean) | A rank-three construction of length 2m + 3q + r + 9 | `8b2100333292a1cc60aa45bbfec88c1fb4439b3d8e13d146c8496bc6c0ba224f` |
| [NoHelper](GroupTheory/NoHelper.lean) | Distance without adding a generator | `7feea4fefeabadf93743bb6336fd5519d875bbda8d4333bbd9156c3fa9059095` |
| [RankBalance](GroupTheory/RankBalance.lean) | Counting additions and deletions | `d97acbae9ff1ded3fa4957a4c6fc2c36bf11e52ac27e240900d1d211ec18ee9a` |

The original paper covered 3 ≤ n ≤ 30. Its accompanying trace lemma took the surface conclusion as a hypothesis. The AK family proofs below discharge that hypothesis for the full bound. The 22-move MS(5) bound comes from a finite computation. The corresponding Lean file proves the separate three-conjugation bound. [Full paper](https://electricmath.dev/evidence/ak-two-t-paper.pdf) · [MS(5) search counts](https://electricmath.dev/evidence/ms5-lower-bound.json)

### Exported statements and axioms

```text
'AKQuadraticCore.qSeq_ne_trace_Tn_3_to_30' depends on axioms: [propext, Quot.sound]
'RelativeQuadratic.primitive_conj_of_expSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'RelativeQuadratic.no_Tn_solution' depends on axioms: [propext, Classical.choice, Quot.sound]
'MillerSchupp.reachable_MS_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'ShearDistance.T7_exact_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciBound.T2_fibonacci_plain_route' depends on axioms: [propext, Classical.choice, Quot.sound]
'FibonacciBound.fibonacci_for_signed_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'UniversalRewrites.U1_all_627_universal_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
'PrimitiveShort.primitive_of_length_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoEvent.two_event_path' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoEvent.e2B_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommutatorBound.A7_relative_tail_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'TraceGuard.kernel_path_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'TraceGuard.guarded_tape' depends on axioms: [propext, Classical.choice, Quot.sound]
'MoveLaws.five_to_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'MoveLaws.donor_conjugation' depends on axioms: [propext, Classical.choice, Quot.sound]
'QuotientBound.FL13_homomorphic_lower_bound' depends on axioms: [propext, Quot.sound]
'MS5Conjugations.ms41_ms5_to_standard_ge_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoFamilies.reachable_GMS_BS_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'TwoFamilies.reachable_MS_Direct_all' depends on axioms: [propext, Classical.choice, Quot.sound]
'CommonBasis.FL10_cf04_common_basis' depends on axioms: [propext, Quot.sound]
'CommonBasis.FL10_cf04_basis_generates' depends on axioms: [propext, Classical.choice, Quot.sound]
'LinearDistance.R4_exact_distance' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneHelper.S1_reused_helper_tail_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoHelper.T4_S5_noStab_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoHelper.T4_S5_noStab_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'RankBalance.S6_rank2_to_empty' depends on axioms: [propext, Quot.sound]
```

## Conjugation, multiplication and normal-closure certificates

The six new modules listed in the README compiled with the pinned Lean 4.29.1 toolchain on December 3, 2026. Each compiled module passed a separate kernel replay with `lake env leanchecker`. The named distance, lattice, multiplication-count, protected-relator and certificate-soundness results use only standard Lean axioms. The sixty concrete certificates are named by their two relator words. Uppercase letters denote inverses.


## AK family proofs

The signed theorem, `TheoremQUnconditional.theoremQ_signed`, derives conjugacy in the braid group directly from the free-group equation. The family-wide path theorem is `AKnTwoTAllN.akn_ac_path_first_primitive_all_n`. Its conclusion includes the two possible forms when the first primitive row has exactly three T factors.

In `AKnThreeTAnalysis`, the generator identities hold for n ≥ 1. The two `pareto_optimality` theorems give their minimal factor counts for n ≥ 2. The two `three_T_factor_separation` theorems and `three_T_k0_zero_excludes_generators` concern generator targets for n ≥ 3. Projection of the identities to a quotient preserves them.

The four additional modules cover normal forms in the free product of the cyclic groups of orders n and n + 1, the finite syllable tables, induction on arbitrary conjugating words, and the path bounds. In `AKnThreeTDualObstruction`, the main statements are `three_T_k0_zero_impossible_all_n`, `akn_ac_path_first_primitive_min_four_all_n` and `akn_trivialization_min_five_mults_all_n`. The one-braid-factor statements are `k0_one_type13_r_even` and `ak3_k0_one_generator_sign_rigidity`.

In `AKnTwoRObstructionAndFourMul`, `rCount_le_two_never_primitive_all_n` allows any number of power factors. The seven-factor bound and the four remaining forms are in `akn_first_primitive_factors_ge_seven_and_m4_classification_all_n`. The generator restrictions and the inequality in the cyclic free product are in `akn_four_mult_generator_exclusions_all_n` and `sawtooth_x_quasimorphism_bound`.

The two reductions for arbitrary conjugating words are `three_R_zn_coat_reduction` and `three_T_c2c3_coat_reduction`. The AK(3) result is `ac00399_four_mult_collapsed_frontier`. That earlier reduction left two eight-factor patterns. AK3-L20 now excludes both at four multiplications. For AK(4), see `ak4_first_primitive_min_five_mults` for the factor counts and `ak4_trivialization_min_six_mults` for a full plain reduction. Five table modules in `GroupTheory/Dec01/` contain kernel proofs for the finite cores at n = 3 and 4.

Run these commands from the repository root with the pinned toolchain.

```sh
lake build AK4FiveMulLowerBound
for module in AKOneT TheoremQUnconditional TheoremBAllN AKnTwoTAllN AKnThreeTAnalysis \
  AKnZnQuotient AKnZnFiniteChecks AKnZnBridgeObstruction AKnThreeTDualObstruction AKnTwoRObstructionAndFourMul \
  AKnCoatReductionAllN AKnC2C3CoatReductionAllN AKnThreeRTrichotomy \
  Dec01.AK3FourMulFiniteChecks Dec01.AK4ZnFiniteChecks Dec01.AK4C2C3LeftChecks \
  Dec01.AK4C2C3RightChecks Dec01.AK4FourMulFiniteChecks \
  AKnThreeRAndW43Obstruction AK4FiveMulLowerBound; do
  lake env leanchecker "$module" || exit 1
done
```

## Stable power erasure and rank-two presentations

With Lean 4.29.1 and the pinned dependencies, build the power bounds, the obstruction for 644 protected relators and the normal-closure checker from the repository root.

```sh
lake build Ext.StablePowerErasure Ext.FL17All644 Ext.UP13TrivialityCore
lake env leanchecker Ext.StablePowerErasure
lake env leanchecker Ext.FL17All644
lake env leanchecker Ext.UP13TrivialityCore
```

The two census lists import 258 independent certificate files. To rebuild and kernel-check them with at most two files compiling at a time, run the following from the same directory after the commands above. The object files take several gigabytes.

```sh
lake env bash -eu <<'LEAN_CHECK'
out=.lake/build/lib/lean/Ext
for prefix in UP13All381 UP13Extended; do
  printf '%s\n' GroupTheory/Ext/"${prefix}"Part*.lean |
    xargs -P 2 -n 1 bash -ec '
      src=$1
      name=$(basename "$src" .lean)
      lean -j1 --root=GroupTheory -DautoImplicit=false -DwarningAsError=true -o ".lake/build/lib/lean/Ext/$name.olean" "$src"
      leanchecker "Ext.$name"
    ' _
  lean --root=GroupTheory -DautoImplicit=false -DwarningAsError=true -o "$out/$prefix.olean" "GroupTheory/Ext/$prefix.lean"
  leanchecker "Ext.$prefix"
done
LEAN_CHECK
```

The 3 December archive recheck covered 311 modules with 27,485 theorem declarations. The public census checker, both lists, all 258 certificate files and the list of 644 protected relators are byte-for-byte copies of the checked sources. The public power and conjugacy proofs import the corresponding definitions from this repository. The census theorems establish group triviality for each listed presentation.
