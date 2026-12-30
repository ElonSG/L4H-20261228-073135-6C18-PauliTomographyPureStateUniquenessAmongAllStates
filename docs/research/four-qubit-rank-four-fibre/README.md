# A unique complete nonidentity fibre at rank four and thirteen omissions

At exactly thirteen omissions, every hypothetical four-qubit Pauli family
that distinguishes all pairs of pure states but fails uniqueness among
all density matrices, with omitted commutation rank four, admits a signed
Clifford alignment to two active and two central physical qubits. In that
chart there is exactly one complete nonidentity active fibre. A fibre
is complete when each of its four central Walsh frequencies is omitted.
No linear assignment can choose a measured frequency at every incomplete
nonzero active fibre of that chart.

The terminal Lean declaration is
`PauliTomography.four_qubit_thirteen_rank_four_unique_complete_fibre`.
This is a restriction on the rank-four branch. The possibility of a
rank-four separation with four anticommuting matching edges and the
rank-six branch with omitted centre remain open here. [Frozen target](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/blob/95bbc2ba0699c5cb7912a9afec0f64d640ba03bd/lean/targets/proposition/Target.lean)

## Argument

The earlier incomplete-fibre obstruction forces existence of a complete
nonzero active fibre. Suppose two distinct complete active directions
are present. If they commute, the earlier two-fibre construction gives an
explicit rank-two measurement-kernel witness, contradicting UDP.

If they anticommute, their span in the four-dimensional binary active
space is a nondegenerate plane. Orthogonal projection onto its symplectic
complement is a linear map. A finite kernel computation verifies that
this complement contains an anticommuting pair for each anticommuting
active pair. Since the projections of all omitted directions span the
full active space before projection, some two omitted labels have
anticommuting projections on the symplectic complement. These two
projected vectors are nonzero and distinct, so neither label lies in
either complete fibre and the labels are distinct from each other.

Each complete fibre has four labels, and every one of the four labels in
the first anticommutes with every one of the four in the second. Match
corresponding central frequencies to form four disjoint pairs. If the two
other labels anticommute, they form a fifth pair. If they commute, expand
their pairing using the orthogonal plane projection. Their components
in the first nondegenerate plane must anticommute. Thus one other label
can be paired to one direction of the complete pair, and the other can
be paired to the other direction. Choose the two endpoints from a single
designated original pair. Replacing that pair by these two cross pairs
leaves the three other original pairs intact.

In either event five disjoint anticommuting pairs contradict the
established support bound at thirteen omissions. Hence the complete
nonidentity fibre is unique. The existing compatible-fibre spectral
obstruction excludes any linear choice of missing frequencies at all
the incomplete active directions.

## Replay

Reconstruct the earlier lower-bound package and its ten-module
supplement with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.
Pass their checked outputs and a fresh directory.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_boundary" "$checked_supplement" "$fresh_work_directory"
```

The script checks the frozen target and source manifest and compiles
the module with `--trust=0 -j1 -DwarningAsError=true` before applying
`leanchecker -v`. [Thirteen-omission lower bound](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/04a429390db594549b1081e7bed90e9884ab7bd6/docs/research/four-qubit-thirteen-omissions) · [Boundary supplement](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/4f13aff803cb20acfff5348735bc70c21a9765fa/docs/research/four-qubit-exactly-thirteen)

Li, Sun and Zeng posed the underlying universal question and established
the spectral criteria. A Codex GPT-6 research agent developed the
complementary-plane argument and formalized the matching and fibre
restrictions. The original additions are available under CC BY 4.0.
[Li, Sun and Zeng, fixed edition](https://arxiv.org/pdf/2610.12320v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
