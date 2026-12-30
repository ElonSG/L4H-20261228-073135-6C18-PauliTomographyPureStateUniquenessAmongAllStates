# Four-qubit UDP/UDA omission bound

The frozen Lean target distinguishes pure-state uniqueness among pure
states (UDP) from pure-state uniqueness among all states (UDA).
`PauliTomography.four_qubit_udp_not_uda_support_ge_twelve`
proves that a four-qubit UDP/UDA separation must omit at least twelve
distinct frozen Pauli labels.

```lean
theorem four_qubit_udp_not_uda_support_ge_twelve
    {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬pauliUDA S) :
    12 ≤ (omittedLabels S).card
```

The omission commutation matrix is alternating, so its rank is even.
Ranks at least six supply three disjoint anticommuting pairs and the
strict support bound. At rank four, a radical or ambient orthogonal
pair yields the two-active, two-central normal form by signed
Pauli conjugation. Both the complete and incomplete fibre cases give a
rank-two measurement-kernel element when the matching bound applies.
At rank zero or two, the orthogonal space contains a commuting triple.
The verified one-active, three-central normal form excludes every
UDP/UDA separation of these two ranks, irrespective of the omission
count. A complete nonidentity fibre gives one invertible traceless
two-dimensional block. In the other case the real Hilbert-space norm
bounds saturate, yielding two physical rank-one blocks with identical
measured data. The existence of a four-qubit separation and the
universal 6C18 implication remain open.

Li, Sun and Zeng pose the universal question and give the spectral
criteria in their paper. The proof continues the topic's earlier
matching argument. AlyciaBHZ independently verified the exact
spectral reductions and small-support cases in the same discussion.
A Codex GPT-6 research agent developed and cold-checked the new
four-qubit proof. The coordinating agent checked the admitted target
and packaged the source. Original additions are available under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

[Li, Sun and Zeng](https://arxiv.org/pdf/2610.12320v1)
· [Prior matching argument](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2#issuecomment-8205372124)
· [Independent spectral reductions](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2#issuecomment-8207317650)

## Inputs and replay

The frozen `Target.lean` SHA-256 is
`245975ee620dda70addacaaeef59ac0610d5a82723080afdac0c735dadbca2ec`.
Use Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`.

Run from the pinned Lake environment with the containing directory set
in `proof_dir`. The list contains the full source import closure of
`FourQubitOmissionBoundary`, excluding Mathlib.

```sh
lake env sh -ec '
cd "$1"
export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
for module in Target KernelSpectrum PauliKernelCriteria PauliOmittedExpansion \
  PauliOmittedKernel PauliMeasurementTransport FrozenPauliProduct PauliTransvectionUnitary \
  FrozenSymplecticLabels BinaryWalsh CompatibleFibreValues CompatibleFibreCases \
  RankFourFiniteGraph CentralWalsh PhysicalWalshBlocks CentralBlockInertia \
  SingleActiveBlocks CentralBlockShift SpectralSquareRigidity SingleActiveInertia \
  HilbertSumRigidity FourierWeightConcentration SingleActiveCoordinates SingleActiveRank \
  SingleActiveKernel ActiveWalshConjugation TwoOrthogonalBlocks PhysicalRankTwoBlocks \
  RankOneBlockProportions FourierRankOneBlock PhysicalFourierReplacement RankFourTwoNeighbours \
  RankFourCaseSelection RankFourOneNeighbour AlignedPauliSum ActiveSymplecticTransport \
  FourQubitFibreObstruction CompleteFibreGeometry TracelessPauliCoordinates PhysicalPairKernel \
  IncompleteFibreSaturation IncompleteFibreObstruction FourQubitNormalForm FourQubitNormalFormTransport \
  PauliTransvectionChain BinarySymplecticAlign CentralCliffordAlignment DisjointPairEnergy \
  MatchedPauliInertia AlternatingMatching FourQubitAlternatingSupport PauliCommutationForm \
  SymmetricPrincipalRank FourQubitCommutationRank FrozenFibrePairing OmittedRadical \
  AmbientCentralPair CentralTriple SingleActiveClifford SingleActiveObstruction \
  FourQubitRankFourClifford ElevenOmissionRank OmissionRankFourBoundary RankFourOmissionExclusion \
  FourQubitOmissionBoundary
do
  lean --trust=0 -j1 -DwarningAsError=true -o "$module.olean" "$module.lean"
  leanchecker -v "$module"
done
' pauli-replay "$proof_dir"
```

The terminal declarations report only `propext`, `Classical.choice`
and `Quot.sound`.
