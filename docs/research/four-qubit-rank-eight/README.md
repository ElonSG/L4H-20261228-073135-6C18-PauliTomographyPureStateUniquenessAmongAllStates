# Commutation rank at thirteen four-qubit Pauli omissions

If a four-qubit Pauli measurement family distinguishes every pair of
pure states and fails to distinguish some pure state from a different
density matrix, then at exactly thirteen omitted labels the binary
commutation matrix of the omissions has rank four or six.

```lean
theorem four_qubit_exactly_thirteen_rank_four_or_six {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hC : (omittedLabels S).card = 13) :
    (omittedCommutationMatrix S).rank = 4 ∨ (omittedCommutationMatrix S).rank = 6
```

The frozen target quantifies over every positive number of qubits and
every identity-retaining Pauli measurement family. At the
thirteen-omission boundary the identity is automatically measured, as
the preceding four-pair result proves. The existence of a separation at
rank four or six with thirteen omissions, and the universal implication
from pure-state uniqueness to uniqueness among all density matrices,
remain open here. [Frozen target](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/blob/95bbc2ba0699c5cb7912a9afec0f64d640ba03bd/lean/targets/proposition/Target.lean) · [Previous four-pair result](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/a68c0d8e4fcf6cc2b41acdbd85d8ccfae77e9c61/docs/research/four-qubit-four-pair-matching)

## Proof outline

At rank eight the omitted labels span the entire binary symplectic
space. The anticommutation graph has distinct nonzero adjacency rows
and no matching of five edges. Apply Tutte's theorem after adjoining
three universal vertices. If a violating deletion removes $k$ original
vertices, it must remove all three universal vertices and leave at least
$k+5$ odd components. Every singleton has a nonzero adjacency row
supported on the deleted original vertices, so the number of singletons
is at most $2^k-1$. The possible patterns are nine pairwise commuting
omissions, or seven pairwise commuting omissions that also commute with
a connected triple. [Mathlib's Tutte theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Tutte.lean)

At thirteen omissions all omitted coefficients of a one-positive
kernel witness must be nonzero. A zero coefficient would let us measure
another label, leaving a separation with twelve omissions.
Nine commuting omissions span four isotropic dimensions. Clifford
alignment makes them diagonal and gives the four remaining omissions
independent shifts on the four-dimensional Boolean cube. A strictly
positive diagonal entry forces every nonadjacent diagonal entry to be
strictly negative. A positive nonadjacent entry would give a
two-positive principal submatrix. A nonadjacent zero diagonal would
force a zero column, while a cube edge in that column has nonzero
entry. Each of the six measured, nonconstant diagonal characters has
zero diagonal sum on each of its two halfspaces. The halfspace opposite
the first positive entry contains a negative entry, so every such
character separates the first positive entry from a second. There is
at most one other positive entry, adjacent to the first. Consequently
all seven nonconstant characters even on the connecting shift are
omitted. They commute with the triple consisting of the shift and the
two omitted odd characters.

In the seven-plus-three pattern, the seven central labels span an
isotropic three-dimensional subspace. They need at least three
dimensions by cardinality. A four-dimensional isotropic space is its
own orthogonal complement and would make the active triple commute.
Clifford alignment makes the last three qubits diagonal for all ten
labels. The three remaining labels each flip a different basis bit in
the eight two-dimensional blocks. Hence distinct blocks of equal
parity have no cross entries.

The two eigenvalues of each diagonal block are $t_i\pm r_i$, with
$r_i>0$. Three distinct active Pauli axes give constant radius.
When two of the three terms have the same active axis, their distinct
central frequencies give a relative sign that is a nonconstant
character. Then the largest radius occurs in at least four blocks. A
one-positive matrix permits at most one positive block of each parity.
For a block with a positive eigenvalue, $t_i\le r_i$. Every other
block has $t_i\le-r_i$. At least four blocks of maximum radius and
strictly positive radii in all eight force a negative total trace.
This contradicts the traceless kernel condition and excludes rank eight.

## Replay

Reconstruct the earlier boundary, supplement and four-pair matching
packages at the linked revisions in that order. Pass their checked
output directories, the same pinned Lake environment, and a fresh
scratch path.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_boundary" "$checked_supplement" "$checked_matching" "$fresh_work_directory"
```

The script checks the frozen target digest, the ten source modules,
Lean 4.35.0, and Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. It compiles each new module with
`--trust=0 -j1 -DwarningAsError=true` and applies `leanchecker -v`.
The terminal theorems depend only on `propext`, `Classical.choice`,
and `Quot.sound`. [Thirteen-omission lower bound](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/04a429390db594549b1081e7bed90e9884ab7bd6/docs/research/four-qubit-thirteen-omissions) · [Ten-module boundary supplement](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/4f13aff803cb20acfff5348735bc70c21a9765fa/docs/research/four-qubit-exactly-thirteen)

Li, Sun and Zeng posed the universal Pauli question and established
the spectral criteria. A Codex GPT-6 research agent developed and
formalized the rank-eight exclusion. The identity-retention lemma
comes from the preceding matching package. The original additions
are available under CC BY 4.0. [Li, Sun and Zeng, fixed edition](https://arxiv.org/pdf/2610.12320v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
