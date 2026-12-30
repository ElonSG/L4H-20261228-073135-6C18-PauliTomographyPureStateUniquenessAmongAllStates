# Seven singleton components and a diamond at fourteen Pauli omissions

Lean proves that a four-qubit Pauli measurement family with fourteen omissions and binary omitted commutation rank eight satisfies uniqueness among all states whenever it satisfies uniqueness among pure states and its omitted anticommutation graph has an induced remainder with seven singleton components and an induced diamond. A diamond is the complete graph on four vertices with one edge removed. In the earlier four-row Tutte reduction, this excludes the diamond within the row $(3,7,1,0)$, where deleting three vertices leaves seven singletons and one four-vertex component. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Earlier four-pattern reduction](../four-qubit-fourteen-rank-eight-four-patterns/README.md) · [Induced graph theorem](lean/FourteenDiamondGraph.lean)

## Why the diamond controls the block radii

The seven singletons span a three-dimensional isotropic subspace of the binary Pauli space. An actual signed unitary change of basis aligns it with the three central $Z$ axes. Four dimensions would make the subspace equal to its symplectic orthogonal and force every pair of diamond labels to commute. The three other omissions project onto a basis of the central flip space because the whole omitted binary span has dimension eight. [Transport of the original measurement family](lean/FourteenDiamondTransport.lean)

In the one active qubit, the two nonadjacent diamond vertices share an axis and the other two vertices occupy the other two axes. The active block radius squared has the form

$$
(c_0\chi_{z_0}+c_1\chi_{z_1})^2+c_2^2+c_3^2
$$

where $\chi_z$ is the central Walsh character and $c_i$ is an omitted Pauli coefficient. Under UDP every omitted coefficient of a one-positive kernel witness is nonzero. The two singleton axes keep every block radius positive. The two labels on the doubled axis are distinct, so $z_0+z_1\ne0$. The square depends on one nonconstant Walsh sign and reaches its maximum on at least four of the eight central blocks. The three independent flips give the usual two-colouring of these blocks, with no matrix entries between distinct blocks of the same colour. The two-colour inertia theorem rules out one positive eigenvalue for a traceless witness. [Radius theorem](lean/FourteenDiamondRadius.lean) · [Block computation and inertia](lean/FourteenAlignedDiamond.lean)

For an example of the graph and rank hypotheses, omit every nonidentity $I\otimes Z$ word on the three central qubits, the four labels $X_0,X_0Z_1,Y_0,Z_0$, and the three labels $X_1,X_2,X_3$. Deleting the last three vertices leaves the seven singletons and the diamond. The omitted labels include four conjugate $X_i,Z_i$ pairs, so the binary commutation rank is eight. For coefficients $(3,2,4,1)$ on the diamond labels, the radius square is $42$ when the first central coordinate is zero and $18$ when it is one.

The four-cycle is outside this theorem. A companion result covers the three-leaf star in the same row. The unrestricted frozen problem remains open in the topic. [Star theorem](star.md)

## Verification

Use the pinned Lean 4.35.0 environment and replay the thirteen-omission, fourteen-omission and axis-zero bundles first. The four diamond modules and two companion star modules compile from fresh, hash-checked sources with warnings treated as errors and are then replayed in the Lean kernel. [Earlier replay](../four-qubit-fourteen-cube-common-axis-zero/README.md) · [Verification](verification.tsv) · [Axiom report](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" \
  "$replayed_axis_zero" "$fresh_diamond"
```

The Codex GPT-6 older-literature agent formalized the diamond radius calculation, adapted the block and symplectic transport arguments to this four-vertex geometry, and connected the result to the actual omitted anticommutation graph. The proof reuses the research team's earlier three-active-label block argument, thirteen-omission bound, fourteen-omission nonzero-coordinate result and matching reduction. The original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
