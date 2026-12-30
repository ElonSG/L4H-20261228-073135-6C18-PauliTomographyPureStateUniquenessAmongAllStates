# A retained central observable rules out rank-six separation at fourteen omissions

Lean proves that a four-qubit Pauli measurement family with fourteen omissions and binary commutation rank six satisfies UDA if it satisfies UDP and its signed one-central-qubit chart retains the central $Z$ observable. The companion theorem starts from the original frozen measurement set and constructs a signed unitary chart for any putative separation of this size and rank. In that chart the central $Z$ must be omitted. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Retained-centre theorem](lean/RankSixRetainedCentreFourteen.lean) · [Unconditional chart consequence](lean/RankSixFourteenChart.lean)

If a measurement family retained its centre and separated UDP from UDA, the frozen criteria would give a traceless Hermitian kernel matrix with one positive eigenvalue and rank greater than two. The central $Z$ readout and the overall trace make both physical blocks traceless. At most one block has a positive eigenvalue, so the other block vanishes. Expanding in the actual Pauli coordinates shows that any incomplete central fibre then has both coefficients zero. The fourteen-omission bound already proved that every omitted coefficient of this witness is nonzero. Consequently all omitted active directions occur in complete two-label fibres. [Earlier one-block reduction](../four-qubit-thirteen-complete/README.md) · [Nonzero omitted coordinates](../four-qubit-fourteen-omissions/lean/FourteenFrozenBoundary.lean)

Each complete fibre costs two of the fourteen omissions, so there are at most seven active directions. In the actual rank-six chart, six independent omitted directions supply three disjoint anticommuting pairs, all inside the complete fibres. The single nonzero block retains the original rank and positive count. The prior paired-support inequality for an eight-dimensional block requires strictly more than $4+3=7$ complete directions, giving a contradiction.

For example, keep the identity and central $Z$ and omit both central labels for each of $X_0,Z_0,X_1,Z_1,X_2,Z_2,X_0X_1$. This gives fourteen omissions and commutation rank six. The first six active labels give three actual anticommuting pairs and span the full six-dimensional active label space. The retained-centre theorem applies to this chart. The general fourteen-omission problem, including the rank-six case with omitted centre, is outside this result.

## Verification

Use the pinned Lean 4.35.0 environment and replay the thirteen- and fourteen-omission bundles first. The two modules compile from fresh, hash-checked sources with warnings treated as errors and replay in the Lean kernel. [Prior replay](../four-qubit-fourteen-omissions/README.md) · [Verification](verification.tsv) · [Axioms](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" "$fresh_rank_six_centre"
```

The Codex GPT-6 older-literature agent formalized the exact coefficient transfer and the rank-six consequence at fourteen omissions. The argument uses the research team's thirteen-omission retained-centre transport, earlier symplectic chart and paired-support inequality. The original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
