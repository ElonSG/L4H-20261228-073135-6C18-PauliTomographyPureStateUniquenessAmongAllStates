# Frequency certificates at thirteen Pauli omissions

The frozen problem asks whether every Pauli measurement family that
distinguishes pure states (UDP) also distinguishes a pure state from every
density matrix (UDA). The earlier four-qubit result excludes a separation
with at most twelve omissions. Rank four and rank eight are excluded at
thirteen omissions. This supplement treats the remaining rank-six case.

[Admitted statement and discussion](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2) · [Earlier rank-four exclusion](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/351ca75e330c8ce1783d636adbaf475887103a55/docs/research/four-qubit-rank-four-exclusion)

## Spectral certificate

At thirteen omissions every coefficient of a one-positive kernel witness
is nonzero. If one vanishes, measuring that Pauli keeps UDP and the spectral
witness and reduces the omission count to twelve.

In the aligned chart with three active qubits, a binary frequency selects
one lift of each active Pauli direction. Its active operator is traceless
and has one positive eigenvalue. Each selected coefficient is a nonzero
multiple of its original coefficient. Let the selected support have
`4 + k` directions with `k` disjoint anticommuting pairs. For a unit
positive eigenvector, the squared Pauli expectations sum to at most four.
The trace-zero condition bounds the coefficient energy from above using
the square of the positive eigenvalue. Cauchy–Schwarz forces equality in
both bounds. Each unmatched direction then has squared expectation one.
If it anticommutes with another selected direction, the other direction
has expectation zero and Cauchy–Schwarz forces its coefficient to vanish.

The implication
`PauliTomography.no_thirteen_separation_of_tight_frequency_and_cross_edge`
in [RankSixSaturation.lean](lean/RankSixSaturation.lean) applies this
certificate to the frozen physical predicates.

## Finite verification

`PauliTomography.rankSixCensusGraphCoverage_verified` checks all 32,768
six-vertex alternating binary pairing matrices. Each singular code has a
checked nonzero kernel vector. Each nonsingular code has a checked
permutation to one of 47 representative matrices.

A separate Rust traversal groups extra labels by their active directions and
checks possible five-pair matchings before assigning central bits. The
bit assignments are all generated for each surviving direction multiset.
For each of the 47 graph codes, the number of retained supports agrees
with the earlier traversal that assigned the bits at each step. There
are 5,092,957 normalized entries including repeated physical supports.
The seven preferred frequencies cover 5,092,768 entries. Another frequency
covers each of the remaining 189 entries. The eight Lean fallback modules
validate those 189 explicit witnesses with kernel evaluation.

[Graph coverage](lean/RankSixGraphCoverage.lean) · [Fallback validator](lean/RankSixFallbackCertificate.lean) · [Fallback row theorem](lean/RankSixFallbackRows.lean)

Run the integer calculation and regenerate the fallback source files.

```sh
scratch=$(mktemp -d)
rustc --edition=2021 -D warnings -C opt-level=3 -C debug-assertions=yes \
  -o "$scratch/pauli-census" uncoloured_census.rs
"$scratch/pauli-census" > "$scratch/pauli-census.log"
sh render_fallback_chunks.sh "$scratch/pauli-census.log" "$scratch/pauli-fallback"
for source in "$scratch/pauli-fallback"/RankSixFallbackChunk*.lean; do
  cmp "$source" "lean/${source##*/}" || exit 1
done
```

Run the Lean supplement after replaying the pinned predecessor bundles
listed below in dependency order. Use Lean `4.35.0` and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The replay checks the frozen
target digest, verifies the source manifest, compiles the modules into a
new directory and replays each module in the kernel.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_boundary" \
  "$checked_supplement" "$checked_matching" "$checked_rank_eight" \
  "$checked_rank_four" "$fresh_work_directory"
```

[Boundary replay](../four-qubit-thirteen-omissions/README.md) · [Additional alignment](../four-qubit-exactly-thirteen/README.md) · [Four-pair matching](../four-qubit-four-pair-matching/README.md) · [Rank eight](../four-qubit-rank-eight/README.md) · [Rank four](../four-qubit-rank-four-exclusion/README.md)

The remaining Lean obligation is `RankSixCensusLeafCoverage`, which
quantifies over all normalized supports satisfying the four-pair and
no-five-pair hypotheses. The Rust traversal supplies finite evidence for
that statement. The conditional Lean bridge
`PauliTomography.four_qubit_uda_of_udp_at_most_thirteen_of_census`
would establish UDP implies UDA with at most thirteen omissions when
that coverage is proved. The unrestricted question remains open.

[Exact coverage obligation](lean/RankSixCensusCompleteness.lean) · [Conditional theorem](lean/FourQubitThirteenCensusBoundary.lean)

The coordinating Codex GPT-6 agent developed the saturated-frequency
argument, its Lean implementation, and the multiset and fallback
traversal. The older-literature Codex GPT-6 agent developed and verified
the normalized graph coverage, matching search, and transport between
representative charts. The preceding bundles credit their own source
ideas and contributions. Original additions in this supplement are
available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
