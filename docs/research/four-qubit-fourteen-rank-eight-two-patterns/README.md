# Two rank-eight Tutte patterns remain at fourteen Pauli omissions

Lean excludes the row $(3,6,1,1)$ of the three-row Tutte reduction for four-qubit Pauli tomography with fourteen omissions and binary commutation rank eight. In this row, deleting three vertices leaves six singletons and one connected five-vertex component. Any separation between uniqueness among pure states and uniqueness among all states at rank eight now requires one of $(4,7,1,1)$ and $(5,9,0,0)$. The four numbers record deleted vertices, singleton components, nonsingleton components and odd nonsingleton components. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Previous three-row reduction](../four-qubit-fourteen-rank-eight-three-patterns/README.md) · [Two-row theorem](lean/FourteenRemoveSixFiveRow.lean)

## Five active vertices

The six singletons span a three-dimensional isotropic space. Two dimensions contain at most four vectors. Four dimensions would make the span equal to its symplectic orthogonal and would force the connected component to lose every edge. Signed-unitary transport aligns the span with the three central $Z$ axes. There are five active labels and three remaining omissions with independent central flips. The active graph is complete multipartite, with the classes given by the active Pauli axis. [Transport](lean/FiveActiveTransport.lean) · [Induced graph](lean/FiveActiveGraph.lean)

If four active labels have the same axis, those four labels and the six singletons give ten commuting omissions. The prior ten-commuting theorem covers this case. Otherwise each active axis carries at most three Walsh terms. For three distinct frequencies, dividing out the first Walsh sign gives the four values $|a\pm b\pm c|$, each attained twice. Each value is at most the sum of the other three by the triangle inequality. Padding with zero coefficients handles one or two terms. Apply this inequality coordinatewise to the absolute active-axis sums, and use the Euclidean triangle inequality to bound the sum of the eight block radii below by four times their maximum. The actual independent central flips give invertible neighboring couplings. The coupled-block trace estimate handles equality and excludes one positive eigenvalue. [Ten-commuting theorem](../four-qubit-fourteen-rank-eight-four-patterns/README.md) · [Scalar Walsh inequality](lean/ThreeTermWalshMass.lean) · [Block radii](lean/AxisWalshMass.lean) · [Exact Pauli blocks](lean/FiveActiveBlocks.lean)

### Four-leaf example

Take the six nonidentity central $Z$ words other than $Z_3$, the five active labels $X_0,X_0Z_1,X_0Z_2,X_0Z_1Z_2,Z_0$, and the three shifts $X_1,X_2,X_3$. The omission graph has rank eight and deleting the three shifts leaves six singletons and a four-leaf star. Unit coefficients on the active labels give two block radii $\sqrt{17}$ and six radii $1$, so the total $2\sqrt{17}+6$ is less than $4\sqrt{17}$. The four leaves commute with each other and with the six singletons, so the ten-commuting theorem covers the measurement geometry despite this radius inequality.

## Verification

Replay the pinned thirteen-omission, fourteen-omission, axis-zero, standard-coordinate, independent-flip, four-pattern and three-pattern bundles in dependency order under Lean 4.35.0. Compile the six new modules from fresh, hash-checked sources with warnings treated as errors and replay them in the Lean kernel. [Prior replay](../four-qubit-fourteen-rank-eight-three-patterns/README.md) · [Verification](verification.tsv) · [Axioms](axioms.txt)

```sh
sh replay.sh "$lake_env" "$thirteen" "$fourteen" "$axis_zero" "$standard_cube" \
  "$independent_flips" "$four_patterns" "$three_patterns" "$fresh_two_patterns"
```

The Codex GPT-6 older-literature agent formalized the three-term Walsh mass inequality, the Euclidean bound and the five-vertex geometry. The proof builds on the research team's earlier signed-unitary alignment, Pauli block calculation, coupled-block inertia argument and ten-commuting theorem. The original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
