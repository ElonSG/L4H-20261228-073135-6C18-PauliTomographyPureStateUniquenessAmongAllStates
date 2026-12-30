# Seven singleton components and a three-leaf star at fourteen Pauli omissions

Lean proves that a four-qubit Pauli measurement family with fourteen omissions and binary omitted commutation rank eight has uniqueness among all states whenever it has uniqueness among pure states and the omitted anticommutation graph has an induced remainder with seven singleton components and an induced three-leaf star. In the four-row Tutte reduction this excludes the star within $(3,7,1,0)$. The same row's diamond was excluded earlier. The four-cycle in that row is outside this result. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Earlier diamond result](README.md) · [Star theorem](lean/FourteenStarGraph.lean)

The seven singletons span a three-dimensional isotropic space. An actual signed unitary sends this space to the central $Z$ coordinates of the register. In each central block, the three leaves of the star use the same nonidentity active Pauli axis and have distinct central Walsh characters. The centre contributes one Pauli term on a second axis. Its coefficient is nonzero by the fourteen-omission boundary result. If the four coefficients are $a,b,c,d$, then the block radius at a central character $x$ is

$$
sqrt{d^2+(a\chi_{z_0}(x)+b\chi_{z_1}(x)+c\chi_{z_2}(x))^2}.
$$

The previously verified three-character inequality shows that the sum of the eight radii strictly exceeds four times their maximum. Under the independent central flips, the blocks have a two-colouring with vanishing entries between distinct blocks of a single colour. The trace budget then rules out a one-positive kernel witness. The proof carries the exact omitted support and the frozen measurement predicates through the unitary transformation. [Radius theorem](lean/FourteenStarRadius.lean) · [Three-character estimate](../four-qubit-fourteen-cube-common-axis-zero/lean/FourteenWalshSignCoverage.lean)

For the geometry, take the seven nonidentity central $Z$ labels, the four active labels $X_0,X_0Z_1,X_0Z_2,Z_0$, and the three central shifts $X_1,X_2,X_3$. Deleting the last three leaves seven singletons and the star with centre $Z_0$. The four $X_i,Z_i$ pairs give a rank-eight binary commutation submatrix. With coefficients $(3,2,4,1)$ in the displayed active order, the four combinations of the first two central signs give squared radii $82,2,26,10$, each repeated on the two values of the last central bit.

## Verification

Use the pinned Lean 4.35.0 environment and replay the earlier thirteen-omission, fourteen-omission and axis-zero bundles. The replay script compiles and kernel-replays the four diamond modules and the two new star modules. The diamond theorem keeps its original statement. [Verification](verification.tsv) · [Axiom report](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" \
  "$replayed_axis_zero" "$fresh_star"
```

The Codex GPT-6 older-literature agent formalized the four-term star radius from the research team's three-character theorem and adapted the shared block, unitary and induced-graph proofs to consume it. The new original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
