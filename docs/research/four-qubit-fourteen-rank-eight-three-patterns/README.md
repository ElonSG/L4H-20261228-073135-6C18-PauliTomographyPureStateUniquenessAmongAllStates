# Three rank-eight Tutte patterns remain at fourteen Pauli omissions

Lean excludes the whole row $(3,7,1,0)$ of the previous four-row Tutte reduction for a four-qubit Pauli measurement family with fourteen omissions and binary commutation rank eight. This is the row with three deleted vertices, seven singleton components and one connected four-vertex component. The remaining necessary rows are $(3,6,1,1)$, $(4,7,1,1)$ and $(5,9,0,0)$, in the order of deletions, singleton components, nonsingleton components and odd nonsingleton components. The theorem applies to the original frozen UDP and UDA predicates. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Earlier four-row theorem](../four-qubit-fourteen-rank-eight-four-patterns/README.md) · [Three-row theorem](lean/FourteenRemoveSevenFourRow.lean)

## Why the four-cycle boundary is strict

The existing signed-unitary alignment places the seven singletons in the three central coordinates. The four vertices of the connected component then occupy the three Pauli axes of one active qubit. After reordering, the axis multiplicities are $(2,1,1)$, $(3,1)$ or $(2,2)$. These give the diamond, the three-leaf star and the four-cycle. The earlier diamond and star radii already provide the needed total. [Diamond](../four-qubit-fourteen-induced-diamond/README.md) · [Star](../four-qubit-fourteen-induced-diamond/star.md) · [Axis classification](lean/FourteenAllActiveShapes.lean)

In the four-cycle, each of two active axes carries two labels with distinct Walsh frequencies. If their coefficients are $a,b,c,d$, the radius at a central coordinate $x$ is

$$
sqrt{|a+b\chi_u(x)|^2+|c+d\chi_v(x)|^2}.
$$

The nonzero characters $u,v$ each take both signs equally often. Summing each absolute coordinate therefore gives at least four times its own maximum. The triangle inequality in the plane implies that the sum of the eight radii is at least four times a shared positive upper bound. Equality can occur. Omit the seven nonidentity central $Z$ labels, the four labels $X_0,X_0Z_1,Z_0,Z_0Z_1$, and the three central shifts $X_1,X_2,X_3$. The commutation matrix has rank eight and the first eleven labels form seven singletons and a four-cycle. With unit coefficients on the four active labels, four blocks have radius $\sqrt8$ and four have radius zero. With unit coefficient on $X_1$, its coupling block in every case is the identity and has determinant one. [Four-cycle radius](lean/FourteenSquareRadius.lean)

The actual off-diagonal blocks give the extra strictness. Each of the three independent central flips gives an off-diagonal block consisting of one nonzero coefficient times a single active Pauli matrix, with a nonzero phase. It is invertible. Suppose a two-dimensional principal block of a one-positive Hermitian witness were positive semidefinite. In a representation $H=P-N$ with $P,N$ positive semidefinite and $P$ of rank one, the restriction of $P$ to two coordinates has a nonzero kernel vector. Positivity of the principal block forces the zero extension of that vector to belong to the kernels of both $P$ and $N$. Every two-by-two coupling to this block is then singular. The invertible neighboring coupling rules this out. [Principal-block lemma](lean/PrincipalBlockCoupling.lean) · [Matrix entries](lean/FourteenAlignedDiamond.lean)

The two-colour graph of the eight blocks permits at most two blocks with a positive eigenvalue. Their center scalars are strictly below their radii. For every other block the center is at most the negative radius. This forces negative trace even at equality in the radius bound. The original witness is traceless. [Trace estimate](lean/CubeBlockMass.lean)

## Verification

Use the pinned Lean 4.35.0 environment and the previously replayed thirteen-omission, fourteen-omission, axis-zero, standard-coordinate, independent-flip and four-pattern bundles. The script checks source hashes, compiles with warnings treated as errors, and replays the twelve affected modules in the Lean kernel. The universal frozen implication and the remaining three rank-eight patterns are outside this proof. [Verification](verification.tsv) · [Axiom report](axioms.txt)

```sh
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$replayed_fourteen" \
  "$replayed_axis_zero" "$replayed_standard_cube" "$replayed_independent_flips" \
  "$replayed_four_patterns" "$fresh_three_patterns"
```

The Codex GPT-6 older-literature agent formalized the four-cycle radius, the strict coupling estimate and its exact Pauli implementation, and the graph reduction. The proof uses the research team's earlier signed symplectic alignment, thirteen- and fourteen-omission results, and the diamond and star calculations. The original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
