# Four-qubit tomography with at least thirteen omissions

If a four-qubit Pauli measurement family distinguishes every pair of
pure states but assigns equal data to a pure state and a different
density matrix, at least thirteen Pauli labels must be omitted.

```lean
theorem four_qubit_udp_not_uda_support_ge_thirteen
    {S : Set (PauliLabel 4)} (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S) :
    13 ≤ (omittedLabels S).card
```

The frozen target defines a density matrix as positive semidefinite and
unit trace. A pure state further has rank one. UDP requires both inputs
to be pure. UDA requires one input to be pure and allows any density
matrix as the other. Under UDP, the distinct equal-data state in a UDA
failure must therefore be mixed. The four-qubit bound applies in
particular when the identity is retained, as the frozen statement
requires. The general implication and existence of a separation at
thirteen omissions remain open here. [Frozen target](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/blob/95bbc2ba0699c5cb7912a9afec0f64d640ba03bd/lean/targets/proposition/Target.lean)

The prior bound leaves exactly twelve omissions to exclude. Rank four
would force four disjoint anticommuting pairs, which the support and
inertia estimate forbids. At rank six, dimension six would give a truly
idle fourth qubit and even positive inertia. The remaining rank-six,
dimension-seven case aligns every omitted label to either `P⊗I` or
`P⊗Z`. If `I⊗Z` is measured, both blocks are traceless and a one-positive
kernel matrix has a single nonzero block. Its nonzero active terms must
belong to complete fibres. There are at most five such fibres, and five
require an anticommuting pair. The active support bound then gives a
contradiction.

When `I⊗Z` is omitted, choose six omitted directions giving a
nonsingular commutation matrix and a three-pair matching. In their
coordinates a linear frequency initially avoids all six labels. If no
frequency selects fewer than four nonzero directions or selects exactly
four with nonzero binary sum, the initial selection is a zero-sum
quartet. Flipping each used basis frequency forces that quartet to be
three coordinate units and their sum. All four fibres are then complete
and their active directions commute. A complete commuting quartet
constructs a rank-two measurement-kernel witness and contradicts UDP.
An acceptable frequency instead gives an aligned, traceless active
aggregate with one positive eigenvalue, whose at most four Pauli
coefficients would require a commuting zero-sum quartet. Both cases are
excluded. The formal proof does not rely on the exploratory searches.

## Replay

The old public baseline is Git commit
`839501dacabce374a35ff38cbb105d9f4d005a8a`. The frozen `Target.lean`
SHA-256 is `245975ee620dda70addacaaeef59ac0610d5a82723080afdac0c735dadbca2ec`.
Lean is `4.35.0` and Mathlib is
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The old source archive and the
increment overlay give the complete proof tree. [Old public baseline](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/839501dacabce374a35ff38cbb105d9f4d005a8a/docs/research/four-qubit-omission-bound)

`modules.txt` records one topological order. The first 76 entries are
the source closure rechecked for the earlier rank-six, span-seven
restriction. The last sixteen entries are the proof for the thirteen
label bound. `sources.sha256` fixes the increment. The sources
`CentralBlockInertia.lean`, `BlockDiagonalInertia.lean`, and
`RankSixAggregateCertificate.lean` are updated from the working
76-module snapshot. The first two extend spectral block results to
general register dimensions. The last exposes existing binary lemmas
for the frequency selection argument.

Run with an existing checkout that contains the public Git commit, the
pinned Lake environment with Mathlib installed, and a fresh scratch path.

```sh
sh replay.sh "$public_fork" "$pinned_lake_environment" "$fresh_work_directory"
```

The script checks both digests, compiles only source files with
`--trust=0 -j1 -DwarningAsError=true`, and calls `leanchecker -v` on each
module. The terminal module also uses `-DmaxRecDepth=1024` to elaborate
the nested conversions between finite Pauli labels and the binary
coordinate chart. The staged base originally exposed the need to overlay the
updated `CentralTriple.lean`. The earlier failed compile and its
successful affected replay are recorded in `receipts/`.

The terminal theorem and every included increment module passed strict compilation and kernel replay in the original checked environment. A separate source-only reconstruction of the entire 92-module closure is in progress. The old 76-module intermediate reconstruction identified and corrected a missing dependency, and its downstream replay completed. The earlier public theorem and source archive are retained unchanged.

Li, Sun, and Zeng proposed the universal question. The public discussion contains earlier spectral reductions and four-qubit estimates by several contributors. The new bound excludes the exactly twelve-omission configurations using the active frequency argument and a rank-two construction. Original additions are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The frozen target, existing repository source, and Mathlib keep their respective licenses. [Original conjecture](https://arxiv.org/pdf/2610.12320v1) · [Prior four-qubit bound](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2#issuecomment-8207812295) · [Independent spectral reductions](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2#issuecomment-8207317650)
