# A fourth thirteen-omission Pauli mask

The Lean theorem `PauliTomography.affine_thirteen_uda` proves that the
family omitting the following observables is UDA if it is UDP.

```text
IIIZ XIII XIIZ ZIII ZIIZ IXII IXIZ XXII XXIZ IZII XIXI XIXZ ZIZI
```

The list comes from the rank-six, four-matching screen on the four-qubit
omission boundary. Use signed Pauli quarter-turns to send the X axes of
the second and third qubits to Z. The binary frequency given by the
sum of the X coordinates on those two qubits discards the two
singleton active directions in the rotated list. The five complete
directions in the resulting active aggregate are
`XII ZII IZI XZI XIZ`. A separating witness would make the aggregate
traceless with exactly one positive eigenvalue.

In the basis indexed by the second and third qubit signs
`χ, ψ ∈ {-1,1}`, the aggregate has four two-dimensional
blocks of the form `χ c I + (a + χ d + ψ e) X + b Z`.
If `c` is nonzero, the two blocks of positive trace each have a
positive eigenvalue. If `c` vanishes, three traceless blocks have
no positive eigenvalues and must vanish. Their three X coordinates
force the fourth X coordinate to vanish as well, and their Z
coordinates force `b` to vanish. Both cases rule out the proposed
one-positive aggregate.

Run the earlier boundary replay with Lean 4.35.0 and Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`. This supplement accepts that
output and reconstructs the proof modules from source.

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_boundary" "$fresh_work_directory"
```

The verification uses `--trust=0 -j1 -DwarningAsError=true` and
`leanchecker -v`. The terminal theorem uses only the standard Lean
axioms `propext`, `Classical.choice` and `Quot.sound`.
[Earlier proof package](https://github.com/ElonSG/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/tree/04a429390db594549b1081e7bed90e9884ab7bd6/docs/research/four-qubit-thirteen-omissions)
