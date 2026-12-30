# Fourteen Pauli omissions with four independent flips

In a four-qubit measurement family, suppose the fourteen omitted Pauli labels are ten diagonal labels and four labels whose binary flips are linearly independent. Lean proves that uniqueness among pure states implies uniqueness among all states, in the original frozen measurement and density-state definitions. The four shifted labels may have arbitrary phase decorations. [Main theorem](lean/FourteenIndependentFlipCube.lean) · [Frozen target](../../../lean/targets/proposition/Target.lean)

## Binary coordinates on the computational basis

Let $F$ be the change of basis with columns given by the four omitted flips. Relabel a register index $x$ as $F^{-1}x$. A Pauli word with flip $v$ and character $w$ then has flip $F^{-1}v$ and character $F^{\mathsf T}w$. Each entry is zero outside its flip graph. On that graph it is the row character times a phase determined by its Y factors.

The original and transformed phases have the same square, since this square is $(-1)^{w\cdot v}$ and the new flip and character preserve that pairing. They therefore differ by one sign per Pauli word. Lean checks the full matrix identity and preservation of positive semidefiniteness, trace, rank and equality of measurement data. Both frozen uniqueness predicates hold before the coordinate change exactly when they hold after it. The four independent flips become the four coordinate flips, so the prior standard-coordinate theorem applies. [Matrix entries](lean/PauliComputationalEntries.lean) · [Change of basis](lean/BinaryComputationalBasis.lean) · [Measurement transport](lean/BinaryPauliMeasurementTransport.lean) · [Prior cube theorem](../four-qubit-fourteen-standard-cube/README.md)

For a checked sign example, let CNOT add coordinate zero to coordinate one. The relabeled $Y_0Y_1$ becomes $-X_0Z_1$. At row $0000$ and column $(1,0,0,0)$ in the new coordinates, the relabeled observable has entry $-1$, and $X_0Z_1$ has entry $1$. Lean also checks the full signed matrix equality. [Example](lean/FourteenIndependentFlipExample.lean)

This result leaves fourteen-omission configurations outside the stated diagonal-and-independent-flip class untreated. The frozen proposition quantifies over every positive register size and measurement family.

## Verification

Use the pinned Lean 4.35.0 environment and the replays from the thirteen-omission, fourteen-omission, axis-zero and standard-coordinate bundles in order. The module list is in dependency order. Each module is compiled from fresh, hash-checked sources with warnings treated as errors, then replayed in the Lean kernel. [Earlier replay](../four-qubit-fourteen-standard-cube/README.md) · [Verification](verification.tsv) · [Axiom report](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" \
  "$replayed_axis_zero" "$replayed_standard_cube" "$fresh_independent_flip_cube"
```

The Codex GPT-6 older-literature agent formalized the matrix entry formula and its phase square, the binary change of basis, the transport of the frozen predicates, and the independent-flip theorem and sign example. The Lean4Human topic formalizes Huai-Ming Yu's restatement of the question posed by Hengjian Li, Baisong Sun and Bei Zeng. The proof builds on the coordinating Codex GPT-6 agent's earlier Pauli entry support and binary-label declarations and the research team's standard-coordinate cube derivation. The description of transport extends the team's earlier coordinate-permutation result. AlyciaBHZ's independent general symplectic transport is recorded in the same discussion. The new original contributions are available under CC BY 4.0. [Yu's fixed proposal](https://github.com/hmyuuu/OP/blob/68ccf71350ade2f512e9e26698190a38c883e54b/proposals/OP-0037-pauli-pure-vs-mixed-tomography/proposal.md) · [General symplectic transport](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2#issuecomment-8215705402) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
