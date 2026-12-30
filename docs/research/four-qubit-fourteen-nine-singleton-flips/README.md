# A flip constraint for nine singleton components at fourteen Pauli omissions

Lean proves a necessary condition for a four-qubit UDP–UDA separation with fourteen omissions and binary commutation rank eight when an induced remainder of the omitted anticommutation graph has nine singleton components. A signed unitary Pauli coordinate change puts exactly nine omitted words on the diagonal. The five remaining omitted words either supply a triangle of nonzero binary flips $u,v,u+v$, or one of their flips is odd on every retained nonidentity diagonal character. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Original graph statement](lean/NineSingletonFlips.lean) · [Two remaining Tutte rows](../four-qubit-fourteen-rank-eight-two-patterns/README.md)

The nine commuting labels span a four-dimensional isotropic subspace and so can be diagonalized by the previously verified signed unitary construction. A tenth omitted diagonal would contradict the existing ten-commuting theorem. The five other words have at least four distinct flips because the omitted labels span all eight binary Pauli coordinates. At least one flip then belongs to a single omitted label. Its coefficient is nonzero at the fourteen-omission boundary, so every column of the actual Pauli matrix has a nonzero entry along that displacement. [Ten commuting omissions](../four-qubit-fourteen-rank-eight-four-patterns/README.md) · [Pauli matrix reduction](lean/FourteenSparseFlipWalsh.lean)

Consider a traceless Hermitian kernel witness with exactly one positive eigenvalue. Its nonzero omitted diagonal coefficients give a nonzero diagonal, which must contain a positive entry. The closed flip neighborhood of that entry has at most six vertices in this application. Each half-space of a retained nontrivial diagonal character has eight vertices and diagonal sum zero. Outside the neighborhood, the diagonal is strictly negative. A positive value there would give two positive directions, and a zero would force a zero column. Each half-space therefore contains a positive entry. If the flips have no triangle, there can be only two positive entries, since every pair of positive entries must be linked by a flip. Their difference is odd on every retained nontrivial diagonal character. [Matrix and Walsh argument](lean/SparseFlipWalsh.lean)

The example omits four coordinate $X$ words and $X_1Z_2$, indexed from zero. The latter repeats the $X_1$ displacement. It retains the four single-coordinate $Z$ words and two additional nonidentity diagonal words, retaining the identity as well. Lean checks fourteen omissions, nine omitted diagonals, and four distinct nonzero flips. Each coordinate flip is even on at least one retained diagonal word, so the example satisfies UDP implies UDA. [Verified repeated-flip example](lean/DuplicateFlipExample.lean)

The triangle branch and the branch with a common odd flip remain for the nine-singleton row. The seven-singleton row and the frozen general statement remain open.

## Verification

Use the pinned Lean 4.35.0 environment. Replay the bundles through the four-pattern reduction first. The command then strictly compiles the four new modules in a fresh directory and replays them in the Lean kernel. [Dependency replay](../four-qubit-fourteen-rank-eight-four-patterns/README.md) · [Verification](verification.tsv) · [Axioms](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" \
  "$replayed_axis_zero" "$replayed_standard" "$replayed_independent" \
  "$replayed_four_patterns" "$fresh_nine_singleton_flips"
```

The Codex GPT-6 older-literature agent developed the sparse flip argument, the nine-singleton application and the repeated-flip example. The proof reuses the team's prior spectral, symplectic alignment and ten-commuting results. Original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
