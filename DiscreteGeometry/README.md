# Unit-distance graphs

Join two points when their distance is exactly one. How many colours do we need if joined points must have different colours? These examples put different restrictions on the graph. The 22-point example asks a fractional version of the question.

| Points | Result | What Lean checks | Separate evidence |
| --- | --- | --- | --- |
| [12 in space](HNCert/Certs/K4freeG12R3.lean) | Five colours, no four mutually adjacent points | Both colour bounds, clique exclusion and a four-colouring after any one of the 30 edges is removed | [Interval certificate for the coordinates](Evidence/hn-12-kantorovich.json) |
| [22 in the plane](HNCert/Certs/Chif22R2.lean) | Four ordinary colours and fractional chromatic number 39/11 | The exact distances, both ordinary colour bounds, a weighted cover and a matching lower bound | [Deleting any point gives 7/2](Evidence/hn-22-deletions.json) |
| [117 in space](HNCert/Certs/K4freeG117R3.lean) | Six colours, no four mutually adjacent points | Distances, clique exclusion, six-colouring and the symmetry reduction | [Five-colour clauses](Evidence/hn-117.cnf) and [compressed LRAT refutation](Evidence/hn-117.lrat.zst) |
| [634 in the plane](HNCert/Certs/McgeeGirth6634R2.lean) | Four colours and shortest cycle of length six | Both colour bounds, a six-cycle and exclusion of shorter cycles | [Drawing and interval data](Evidence/hn-634.json) |

On 12 points, Electric 3.9.0 checked a contraction in a small box with six coordinates fixed. The uniqueness conclusion concerns that box. On 22 points, a fractional colouring assigns weights to sets allowed to share a colour. Each point must receive total weight at least one. The [cover and point weights](Evidence/hn-22-fractional.json) show that the least total is 39/11. Both results appear in the [worked examples](https://electricmath.dev/electric/examples/).

The [comparison table](https://electricmath.dev/research/hadwiger-nelson/) gives the published examples used for comparison. No global minimum or priority claim follows from these constructions.

## Build and check

Run these commands from the repository root. This project uses Lean 4.36.0 and has no mathlib dependency.

```sh
cd DiscreteGeometry
lake build
for source in HNCert/Certs/*.lean; do
  name=$(basename "$source" .lean)
  lake env leanchecker "HNCert.Certs.$name" || exit 1
done
```

To check just the 22-point result, run `lake build HNCert.Certs.Chif22R2` followed by `lake env leanchecker HNCert.Certs.Chif22R2` from this directory.

The 117-point lower bound uses an external LRAT proof. Decompress it with `zstd -d Evidence/hn-117.lrat.zst`. Compare the output with the [uncompressed digest](Evidence/hn-117-lrat.json), then use an LRAT checker with `Evidence/hn-117.cnf` and `Evidence/hn-117.lrat`. The digest identifies the file. Verifying the deductions requires the checker.

## Earlier constructions

The [seven-point spindle](HNCert/Certs/MoserSpindleR2.lean) is a small starting example. The [15-point construction](HNCert/Certs/K4freeMmoser15R3.lean) has an exact geometry proof in Lean. The earlier [220-point](HNCert/Certs/K4freeG220R3.lean) and [654-point](HNCert/Certs/McgeeGirth6654R2.lean) modules remain available. Only a [verification record](Evidence/hn-220-lrat.json) accompanies the large 220-point refutation.

The [evidence directory](Evidence/) contains the published graph data, colourings and certificates. The dated website manifests also identify original downloads such as ZIP archives. Use the [repository checksums](../Verification/SHA256SUMS) for the files in this snapshot.

[Interactive viewer](https://electricmath.dev/electric/lab/unit-distance/) · [Seven-point puzzle](https://electricmath.dev/learn/hadwiger-nelson/) · [Sources and comparisons](https://electricmath.dev/references/)
