# The common odd coordinate in the four-qubit cube

Lean proves UDP implies UDA at fourteen omissions for a cube family when the four omitted flips are the four coordinate directions and every nonzero measured diagonal character is odd on coordinate zero. The phases of all four shifted labels may vary. This covers the 56 five-character choices with common odd axis zero in that coordinate system. [Frozen-definition theorem](lean/CubeCommonOddExclusion.lean) · [Earlier cube criterion](../four-qubit-fourteen-omissions/README.md)

## What the 224 count measures

The earlier certificate leaves 224 five-element subsets of the fifteen nonzero diagonal characters. Each remaining subset has exactly one axis on which all five characters are odd. There are eight odd characters for each axis, giving $\binom{8}{5}=56$ subsets per axis. Two distinct axes have only four common odd characters, so their families of five-element subsets are disjoint. Each of the four flipped labels still has sixteen possible phases for a given flip. The count concerns the character subsets. [Unique-axis theorem](lean/CubeSurvivorAudit.lean) · [Phase fibre cardinality](lean/CubeCommonOddExample.lean)

## Block argument

Pair the sixteen register basis vectors along coordinate zero. The eight principal 2×2 blocks have within-pair off-diagonal magnitude equal to the magnitude of the coordinate-zero flip coefficient. This coefficient is nonzero at the fourteen-omission boundary. The half-difference of the two diagonals is a Walsh sum over the three omitted odd characters. Their restrictions to the other coordinates are distinct. [Actual Pauli matrix entries](lean/CubePauliBlocks.lean) · [Odd diagonal count and Walsh formula](lean/CubeDiagonalWalsh.lean)

The other three coordinates give the eight blocks a parity colouring. Blocks of the same colour have zero cross entries. With one positive eigenvalue in the register, each colour can have at most one block containing a positive eigenvalue. Let $r(\chi)$ be the radius of a block. The three-character Walsh estimate gives $\sum_\chi r(\chi)>4\max_\chi r(\chi)$. The blocks with a positive eigenvalue can contribute a total half-trace of at most $2\max_\chi r(\chi)$. The other blocks have half-trace at most minus their respective radii. The trace must therefore be negative, contradicting the trace-zero kernel condition. [Walsh radius bound](lean/FourteenWalshSignCoverage.lean) · [Inertia and trace budget](lean/CubeBlockMass.lean)

A concrete example has measured nonzero diagonal character masks `{1,3,5,11,15}` with coordinate zero as the least significant bit. Its omitted odd characters are `{7,9,13}`. The four shifted Pauli words each have phase vector `1111`, so the example exercises the phase-decorated shifts. Lean checks the fourteen omissions and the original UDP ⇒ UDA implication. [Example](lean/CubeCommonOddExample.lean)

## Verification

All eight modules passed strict Lean compilation and kernel replay from fresh source copies with the pinned earlier objects. The final theorem uses `propext`, `Classical.choice` and `Quot.sound`. The full fourteen-omission problem remains open. [Replay record](verification.tsv) · [Axiom report](axioms.txt)

Use Lean 4.35.0 and the topic's Lake lock. First replay the [thirteen-omission bundle](../four-qubit-thirteen-complete/README.md) and then the [fourteen-omission bundle](../four-qubit-fourteen-omissions/README.md). From this directory, run the following with a new destination.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" "$fresh_cube"
```

The older-literature Codex GPT-6 agent checked the survivor data, developed the three-character radius argument and linked it to the actual Pauli blocks and trace. The two-colour inertia proof adapts the earlier `RankEightSpectralPrimitives` argument, and the nonzero-coefficient step uses the previous team's thirteen-omission theorem. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
