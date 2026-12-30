# At thirteen omissions only commutation rank six remains

Any four-qubit Pauli measurement family with exactly thirteen omitted
labels and omitted commutation rank four has uniqueness among all
density matrices whenever it distinguishes every pair of pure states.
Combined with the rank-eight exclusion, any separation at this boundary
must have omitted commutation rank six.

```lean
theorem four_qubit_uda_of_udp_thirteen_rank_four {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hcard : (omittedLabels S).card = 13)
    (hRank : (omittedCommutationMatrix S).rank = 4) : pauliUDA S

theorem four_qubit_exactly_thirteen_rank_six {S : Set (PauliLabel 4)}
    (hUDP : pauliUDP S) (hbad : ¬ pauliUDA S)
    (hcard : (omittedLabels S).card = 13) :
    (omittedCommutationMatrix S).rank = 6
```

The frozen target asks for the implication on every positive number of
qubits and every identity-retaining measurement family. At thirteen
four-qubit omissions a possible separation now lies in the rank-six,
omitted-central-axis case and must have four disjoint anticommuting
pairs. Whether such a separation exists remains open here. [Frozen target](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/blob/95bbc2ba0699c5cb7912a9afec0f64d640ba03bd/lean/targets/proposition/Target.lean) · [Four-pair matching theorem](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/a68c0d8e4fcf6cc2b41acdbd85d8ccfae77e9c61/docs/research/four-qubit-four-pair-matching)

## Rank-four proof

A signed Clifford alignment puts the support in a chart with two
active and two central qubits. A central frequency is a binary label
for an I/Z string on the central qubits. Each active direction has four
possible frequencies, its fibre. Rank four implies the omitted active
directions span the four-dimensional active binary space.

A putative separation has exactly one complete nonidentity fibre.
The incomplete-fibre obstruction forces at least one. If two complete
directions commute, they supply a rank-two kernel witness against UDP.
If they anticommute, project the omitted active directions onto their
symplectic complement. The projections span that complement, so
two of the omitted labels have anticommuting projections there.
The two complete fibres give four pairs. If the other two labels
anticommute, they supply the fifth. If they commute, their components
in the complete-fibre plane anticommute. Use the two endpoints of one
designated complete-fibre pair to match them separately and leave
three complete-fibre pairs intact. Five disjoint anticommuting pairs
are impossible at thirteen omissions.

The identity is measured. If at most one nonidentity pure-central
label is omitted, the four block traces are proportional to one
Walsh character. A nonzero coefficient would make two traces
positive. A one-positive witness must therefore have all four
traces zero. Only one of these traceless blocks can be nonzero.
Walsh inversion forces that block's coordinates at every incomplete
nonidentity fibre to vanish. Only a multiple of the complete active
Pauli could remain, which would have two positive eigenvalues.

If exactly two nonidentity pure-central labels are omitted, the
singleton-fibre obstruction rules out every singleton active fibre.
Thirteen total omissions minus the two purely central omissions and
four complete-fibre omissions leave seven labels. Each remaining
nonempty active fibre contains at least two, so the complete direction
and the at most three other directions form a spanning basis. A
linear map can choose a measured frequency independently on this basis,
contradicting the compatible-fibre obstruction.

The final case omits all three nonidentity pure-central labels. Choose
an active basis from the support containing the complete direction.
Set one omitted frequency at each other basis direction to zero by
subtracting a linear map on the active space. The three purely central
labels, the four complete-fibre labels and these three basis labels
consume ten omissions. It suffices to choose the three constrained
basis values among the three nonzero central frequencies and avoid the
remaining three omissions.

Among the 27 assignments of those three values, a constraint whose
evaluation is independent of the unrestricted complete-fibre
coordinate excludes at most nine. A finite Lean check classifies
constraints that exclude exactly nine. They set either one coordinate
to a specified nonzero value or the sum of two coordinates to zero.
Any two such constraints with different binary directions have a
common excluded assignment. A cover of all 27 assignments would
therefore require three full-size constraints on the same direction.
Three distinct such constraints must cover all nonzero values at a
single basis direction, which would make another fibre complete.
For each remaining constraint that depends on the unrestricted
coordinate, at most one of its four values is forbidden. There are
at most three constraints in total, so a compatible choice exists.
The compatible-fibre obstruction then rules out the last rank-four case.

The separate `RankFourFibreBarrier` module records a concrete
thirteen-omission mask with rank four, a unique complete fibre, four
matching edges and no compatible choice. Its rows of omitted central
frequencies are the three nonzero frequencies at each of the active
directions $e_0$ and $e_1$, the zero frequency at $e_0+e_1$, all four
frequencies at $e_2$, the zero frequency at $e_3$, and one nonzero
frequency at active direction zero. For this chart the one-centre
case applies. The existing singleton obstruction also verifies
UDP implies UDA for the concrete mask.

## Replay

Use Lean 4.35.0 with Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. Reconstruct and check the
earlier lower-bound, boundary supplement, four-pair matching and
rank-eight packages in that order. Pass their output directories
and a fresh output path.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_boundary" "$checked_supplement" "$checked_matching" "$checked_rank_eight" "$fresh_work_directory"
```

The script verifies the frozen target and source manifest. Each new
module is compiled with `--trust=0 -j1 -DwarningAsError=true` and replayed
with `leanchecker -v`. The terminal theorems use only `propext`,
`Classical.choice` and `Quot.sound`. [Thirteen-omission lower bound](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/04a429390db594549b1081e7bed90e9884ab7bd6/docs/research/four-qubit-thirteen-omissions) · [Boundary supplement](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/4f13aff803cb20acfff5348735bc70c21a9765fa/docs/research/four-qubit-exactly-thirteen)

Li, Sun and Zeng posed the universal question and established the
spectral criteria. A Codex GPT-6 research agent developed and
formalized the rank-four exclusion and the finite barrier. The
original contributions are available under CC BY 4.0.
[Li, Sun and Zeng, fixed edition](https://arxiv.org/pdf/2610.12320v1) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
