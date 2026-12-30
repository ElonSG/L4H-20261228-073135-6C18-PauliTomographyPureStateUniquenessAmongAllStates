# Fourteen Pauli omissions with the four coordinate flips

Lean proves UDP implies UDA for a four-qubit measurement family that omits exactly fourteen Pauli labels consisting of diagonal labels and four labels whose binary flips are the four standard coordinate vectors. The latter four can have any phases. The conclusion uses the original frozen density matrices and measurement predicates. [Main theorem](lean/FourteenStandardCoordinateCube.lean) · [Frozen target](../../../lean/targets/proposition/Target.lean)

## Transport on the actual register

For a permutation of the qubits, move every letter of a Pauli word to its permuted tensor position. Move the input and output register indices by the same permutation. The resulting matrix reindexing preserves positive semidefiniteness, trace, rank and the complete set of Pauli data at the reindexed labels. Both frozen predicates therefore hold before the permutation exactly when they hold after it. [Reindexing and transport](lean/QubitPermutationTransport.lean)

## All measured character sets in the standard basis

For each coordinate direction, check whether it has a nonzero measured diagonal character that is even on that direction. If all four directions do, the earlier cube certificate applies. Otherwise some direction has every measured nonzero character odd on it. Swapping that direction with coordinate zero makes the axis-zero theorem applicable. The transformed omitted set still has fourteen labels and the same standard coordinate flips. The UDP and UDA equivalences transfer the result back to the original measurement family. [Earlier even-character certificate](../four-qubit-fourteen-omissions/README.md) · [Earlier axis-zero certificate](../four-qubit-fourteen-cube-common-axis-zero/README.md)

The earlier count split the 3,003 five-character configurations into 2,779 covered by the even-character certificate and 224 with a common odd axis. The theorem above covers all 224 latter configurations in the standard flip basis. A checked example has measured character masks `{2,3,6,10,15}`, all odd on coordinate one, with the four single-coordinate Y labels omitted. Lean checks the omission count, the absence of a common odd coordinate zero for this example, and its UDP ⇒ UDA implication. [Earlier count](../four-qubit-fourteen-omissions/lean/FourteenCubeCharacterCount.lean) · [Axis-one example](lean/FourteenCoordinateAxisExample.lean)

The result assumes four qubits and the standard coordinate flip set in the frozen representation. Four arbitrary independent flip vectors require a further basis-change argument. The general fourteen-omission case remains open.

## Verification

The three modules passed strict Lean compilation and kernel replay from fresh source copies. The transport and the cube theorems use `propext`, `Classical.choice` and `Quot.sound`. First replay the thirteen-omission bundle, the fourteen-omission bundle and the axis-zero bundle in that order. Use the same pinned Lean environment for this replay. [Earlier axis-zero replay](../four-qubit-fourteen-cube-common-axis-zero/README.md) · [Verification record](verification.tsv) · [Axiom report](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" "$replayed_axis_zero" "$fresh_standard_cube"
```

The older-literature Codex GPT-6 agent developed the frozen-register permutation proof, the all-axis result and the checked example. The earlier bundles credit the coordinating Codex GPT-6 agent and the prior mathematical contributions on which this proof depends. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
