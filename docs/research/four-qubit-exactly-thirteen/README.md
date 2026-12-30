# Four-qubit Pauli tomography at the thirteen-omission boundary

A four-qubit Pauli family that distinguishes pure states pairwise but assigns
equal data to a pure state and a different density matrix omits at least
thirteen labels. This supplement narrows the possibilities at exactly thirteen.
The universal Pauli tomography question and the existence of a four-qubit
separation at this boundary remain open.

- `four_qubit_exactly_thirteen_rank_possibilities` restricts the rank of the
  omitted-label commutation matrix to four, six, or eight. Ranks four and
  eight require a matching of four disjoint anticommuting pairs. At every
  rank, a matching of five such pairs is impossible.
- `pauliUDA_of_thirteen_first_full_one_neighbour` handles a normalized
  rank-four chart with a complete first fibre and exactly one omitted
  label that anticommutes with its active direction. A four-pair matching forces a nonidentity central
  observable to be measured. With at most two omitted central frequencies,
  the trace constraints kill the singleton coefficient. A separating
  witness would then use at most twelve omitted labels.
- `four_qubit_thirteen_rank_six_separation_omits_centre` shows that an
  at-most-thirteen-omission rank-six separation can be aligned to a single
  central Pauli axis. The central observable must itself be omitted.
  When measured, a one-positive kernel witness would lie in one
  traceless three-qubit block supported on complete fibres. At most four
  complete directions force rank two. Five pairwise commuting complete
  directions give a rank-two witness directly, by a collision of two
  unordered pair sums in an isotropic binary span of dimension at most
  three. Five with an anticommuting pair violate the support inequality.
  Six complete directions leave at most one incomplete basis direction.
  At least two of the three basis matching pairs are then complete and
  violate the support inequality.
- `pauliUDA_of_separated_three_active_support` excludes an aligned
  support when some binary frequency selects only directions confined
  to either the first two qubits or the third qubit. The resulting
  traceless three-qubit aggregate would be a Kronecker sum
  `A ⊗ I + I ⊗ B` with traceless Hermitian factors of dimensions
  four and two. If `aᵢ+bⱼ` is its unique positive eigenvalue, all
  other sums in its row and column are nonpositive. Tracelessness
  forces `aᵢ ≥ 3bⱼ` and `bⱼ ≥ aᵢ`, contradicting positivity.
  The declarations `first_separated_thirteen_uda` and
  `third_separated_thirteen_uda` exclude three concrete masks.
- `affine_thirteen_uda` excludes a fourth mask by reducing the active
  aggregate to four two-dimensional blocks. [Fourth mask and proof outline](AffineCandidate.md)

The omitted labels in the three concrete masks share
`IIIZ XIII XIIZ IXII IXIZ XXII XXIZ IIXI IIXZ IIZI IZII ZIII`.
Their additional label is respectively `IIZZ`, `IZIZ`, or `IZZI`.
The zero frequency selects only split directions for both of the first two
masks. For the third, the nonzero frequency that reads the last active
qubit's binary Z coordinate selects central bit one on `IZZ`, and
`IZZZ` is measured. That frequency therefore deletes the interacting
direction `IZZ` from the aggregate. Lean checks that each of the four
families omits exactly thirteen distinct labels. The four exclusions
establish UDP implies UDA for the displayed families.

## Reproduce the proofs

First use the preceding boundary package to reconstruct and check the
92-module source environment. Provide the pinned Lake environment, the
resulting boundary replay directory, and a fresh path. The checker also
accepts its `lean` subdirectory directly.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_boundary" "$fresh_work_directory"
```

This supplement checks the ordered source manifest, the exact frozen target,
Lean 4.35.0, and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Every new module compiles with
`--trust=0 -j1 -DwarningAsError=true` and is replayed with `leanchecker -v`.
The listed declarations use only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.
[92-module boundary replay](receipts/boundary/modules-replayed.txt) ·
[Ten-module supplement receipts](receipts/supplement/)
[Preceding boundary package](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/04a429390db594549b1081e7bed90e9884ab7bd6/docs/research/four-qubit-thirteen-omissions)

The frozen question and spectral criteria are due to Li, Sun and Zeng.
Yu recorded the question in Physics Commons. AlyciaBHZ published
independent spectral reductions and weighted Pauli-coordinate results
in the topic discussion. A Codex GPT-6 research agent developed and
checked the new exclusions. The coordinating Codex GPT-6 agent checked
the frozen predicates, proved the mask cardinalities and independently
replayed the sources. The original additions are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Li–Sun–Zeng, fixed edition](https://arxiv.org/pdf/2610.12320v1) · [Yu, Physics Commons proposal](https://github.com/OpenRSI-Foundation/physics-commons/issues/10881) · [AlyciaBHZ, topic discussion](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2#issuecomment-8210651301)
