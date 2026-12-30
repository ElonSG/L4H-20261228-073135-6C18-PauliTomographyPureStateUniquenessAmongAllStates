# The thirteen-omission commutation graph has matching number four

The Lean theorem `PauliTomography.four_qubit_matching_number_four_at_thirteen`
shows that a four-qubit Pauli family distinguishing all pure-state pairs
and failing uniqueness among all density matrices must
have exactly four disjoint anticommuting pairs among its omitted labels
when there are thirteen omissions. The general separation question and
the remaining four-pair cases remain open.

At this boundary such a family must retain the identity. Adding that
measurement leaves equality of data unchanged because all states have
trace one. If the identity was absent, adding it would leave a separating
family with twelve omissions, contradicting the established lower bound.

The earlier rank theorem supplies four matching edges at commutation
rank four or eight and excludes five at every rank. The new proof
eliminates the rank-six case with only three matching edges. Aligning
the support leaves three active qubits and one central Z direction.
The checked supplement excludes the case where that central observable
is measured. When it is omitted, remove its isolated vertex. The
twelve remaining vertices have nonzero neighbourhood rows. Distinct
active directions have distinct rows by nondegeneracy, and two labels
with the same direction can be distinguished by their central bit.

Mathlib's Tutte theorem applies to the graph after adding four
universal vertices. Any perfect matching would supply four matching
edges among the original vertices. The violating vertex set therefore
removes all four universal vertices. The number of odd components and
the at-most-two multiplicity of each nonzero neighbourhood row force
the removal of exactly three original vertices, leaving nine
singletons. Their active directions span a three-dimensional isotropic
space. The other three directions form a basis of a complement.

The finite frequency lemma checks the 2,002 nine-element subsets of
the fourteen labels with nonzero directions in that space. A subset
admits a frequency selecting fewer than four labels or four with
nonzero binary sum, or contains a complete commuting affine quartet.
The complement basis extends a good frequency so that it avoids all
three deleted labels. The first two cases contradict the active
inertia bound, and a complete commuting quartet gives a rank-two
kernel witness contradicting pure-state uniqueness. The finite
calculation is verified by Lean's kernel with `decide`.

## Reproduce the result

Reconstruct the earlier source-only boundary and the ten-module
boundary supplement with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Pass their output directories
to the following command. The supplement provides
`RetainedCentreThirteen` and `ThirteenOmissionRank`.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_boundary" "$checked_supplement" "$fresh_work_directory"
```

The script checks the frozen target and source checksums. It compiles
each module with `--trust=0 -j1 -DwarningAsError=true`, then applies
`leanchecker -v`. The terminal theorem uses only `propext`,
`Classical.choice` and `Quot.sound`.

Li, Sun and Zeng posed the universal question and established the
spectral criteria in the Pauli setting. A Codex GPT-6 research agent
developed and replayed the matching argument. The coordinating Codex
GPT-6 agent proved the identity consequence and independently replayed
the exact public sources. The original additions are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Mathlib's Tutte theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Tutte.lean) · [Earlier boundary supplement](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/4f13aff803cb20acfff5348735bc70c21a9765fa/docs/research/four-qubit-exactly-thirteen) · [Li–Sun–Zeng, fixed edition](https://arxiv.org/pdf/2610.12320v1)
