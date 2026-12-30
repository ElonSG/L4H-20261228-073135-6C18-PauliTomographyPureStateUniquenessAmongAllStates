# Four patterns at fourteen Pauli omissions and commutation rank eight

Consider a four-qubit measurement family that has exactly fourteen omitted Pauli labels, with an omitted commutation matrix of rank eight over $\mathbb F_2$. Lean proves that if ten omitted labels commute pairwise, then uniqueness among pure states implies uniqueness among all states for the original measurement family. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Ten-commuting theorem](lean/FourteenRankEightCommutingClass.lean)

Ten distinct binary labels span a space of dimension at least four, since a binary space of dimension three has only eight elements. Pairwise commutation makes the span isotropic, so it has dimension at most four in the eight-dimensional symplectic space. The existing symplectic alignment sends that span onto the diagonal labels by an actual signed unitary permutation. Rank eight means the whole omitted span has dimension eight. After alignment the remaining four labels project to a basis of the four-dimensional flip space, and the independent-flip cube theorem applies. The signed transport preserves the measurement kernel and the positive eigenvalue count of its matrices. [Independent-flip cube theorem](../four-qubit-fourteen-independent-flips/README.md) · [Earlier symplectic alignment](../four-qubit-rank-eight/lean/RankEightAlign.lean)

For example, take the ten diagonals with bit masks $1$ through $10$ and the four single-coordinate $X$ labels, with bit $i$ referring to qubit $i$. The diagonals include the four single-coordinate $Z$ labels with masks $1,2,4,8$. Those eight $Z$ and $X$ labels have a commutation submatrix with zero diagonal blocks and identity off-diagonal blocks. Its rank is eight, which is also the ambient rank bound. This gives an instance of the theorem's omission and rank hypotheses.

The earlier Tutte reduction supplied five possible rows for a putative separation. Each row records the number of deleted vertices, singleton components, nonsingleton components and odd nonsingleton components, respectively. Ten singleton components supply ten pairwise commuting omitted labels. Lean removes the row $(4,10,0,0)$ and retains the following list of necessary alternatives.

| Deleted vertices | Singleton components | Nonsingleton components | Odd nonsingleton components |
|---:|---:|---:|---:|
| 3 | 6 | 1 | 1 |
| 3 | 7 | 1 | 0 |
| 4 | 7 | 1 | 1 |
| 5 | 9 | 0 | 0 |

The list is a necessary condition for a separation with commutation rank eight and fourteen omissions. This result leaves the four listed alternatives and other commutation ranks untreated. [Four-pattern theorem](lean/FourteenRankEightFourPatterns.lean) · [Earlier five-pattern reduction](../four-qubit-fourteen-omissions/lean/FourteenFrozenBoundary.lean)

## Verification

Use the pinned Lean 4.35.0 environment and replay the earlier bundles through the independent-flip cube in order. Both modules are compiled from fresh, hash-checked sources with warnings treated as errors, then replayed in the Lean kernel. [Dependency replay](../four-qubit-fourteen-independent-flips/README.md) · [Verification](verification.tsv) · [Axiom report](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" \
  "$replayed_axis_zero" "$replayed_standard_cube" "$replayed_independent_flips" "$fresh_four_patterns"
```

The Codex GPT-6 older-literature agent formalized the dimension-four argument for the commuting omissions, the transport to the independent-flip cube and the four-pattern reduction. The argument uses the research team's previous symplectic alignment, signed measurement-kernel transport, graph matching and cube results. The new original contributions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
