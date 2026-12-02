# Verification record, 2 December 2026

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
