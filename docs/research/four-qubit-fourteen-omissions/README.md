# Fourteen omissions in four-qubit Pauli tomography

A four-qubit Pauli family with UDP can fail UDA only if it omits at least fourteen labels. The results here constrain the first surviving count and exclude a subclass with four independent shifts. The fourteen-omission case and the arbitrary-qubit question remain open. [Prior thirteen-omission theorem](../four-qubit-thirteen-complete/README.md)

Li, Sun and Zeng prove UDA when the omitted labels contain no commuting zero-sum four-set, and prove the UDP–UDA implication when all omitted labels commute. Their four-qubit constructions in Section IV C illustrate why the presence of a commuting four-set does not determine whether a scheme is UDA. Section VI asks for the implication for arbitrary Pauli measurement schemes. Zhang, Zhu and Zeng report numerical agreement in Pauli measurement searches. Those results use the same distinction between pure alternatives and arbitrary density matrices as the frozen target. [Li, Sun and Zeng, Theorems 1 and 3 and Sections IV C and VI](https://arxiv.org/pdf/2610.12320v1#page=8) · [Zhang, Zhu and Zeng, Section VI](https://arxiv.org/pdf/2305.10811v2#page=8) · [Frozen target](../../../lean/targets/proposition/Target.lean)

A parallel contribution constructs a symplectic normal form for the omitted binary span and transports both frozen uniqueness predicates to the transformed measurement family. Its theorem preserves the original omission set through the specified map. [AlyciaBHZ's fixed normal-form source and discussion](https://github.com/lean4human/L4H-20261228-073135-6C18-PauliTomographyPureStateUniquenessAmongAllStates/issues/2#issuecomment-8218156111)

## Restrictions at the boundary

Every four-qubit separation with $k$ disjoint anticommuting pairs of omitted labels needs at least $9+k$ omissions. In particular, fourteen omissions allow at most five such pairs, and fifteen allow at most six. At fourteen omissions a separation must retain the identity, and every omitted Pauli coefficient in a one-positive kernel witness must be nonzero. In either argument, adding one observable without eliminating the witness would contradict the verified thirteen-omission theorem. [Frozen boundary lemmas](lean/FourteenFrozenBoundary.lean)

For a fourteen-omission separation whose binary commutation matrix has rank eight, some vertex deletion in the anticommutation graph gives one of the following patterns. The component counts are taken in the graph after deletion.

| Vertices removed | Isolated vertices | Nonsingleton components | Odd nonsingleton components |
| ---: | ---: | ---: | ---: |
| 3 | 6 | 1 | 1 |
| 3 | 7 | 1 | 0 |
| 4 | 7 | 1 | 1 |
| 4 | 10 | 0 | 0 |
| 5 | 9 | 0 | 0 |

The no-six-pair bound supplies the Tutte deficiency. Independent commuting labels and edges from separate components consume dimensions in the same eight-dimensional symplectic space. Their dimension budget and the parity of the number of odd components give the five rows. [General graph reduction](lean/FourteenSymplecticGraphPatterns.lean) · [Integer case split](lean/FourteenTuttePatternCounts.lean)

## Four independent shifts

Suppose the omitted labels consist of ten diagonal Pauli labels and four labels whose binary flips form a basis. If each of the four flips has a nonzero measured diagonal character which is even along that flip, then this family satisfies UDP ⇒ UDA. All fourteen omitted coefficients of a counterexample's kernel witness would be nonzero. In basis coordinates, off-diagonal nonzero entries then form the four-dimensional cube. The earlier cube theorem forces a single shift along which all nonzero measured diagonal characters are odd, contradicting the measured even character for that shift. [Frozen-measurement theorem](lean/FourteenCubeExclusion.lean)

The explicit example omits ten diagonal labels and the four single-coordinate X labels. It retains the four single-coordinate Z labels. For each omitted X flip, any retained Z on a different coordinate is even along it. Lean checks the omission count and the resulting UDP ⇒ UDA implication. It also checks that the example contains a commuting zero-sum four-set and an anticommuting pair among its omissions. [Example](lean/FourteenCubeExample.lean)

In coordinates where the flips are the four cube directions, there are $\binom{15}{5}=3003$ choices of the five nonzero measured diagonal characters. For a fixed direction, eight characters are odd, giving $\binom{8}{5}=56$ choices in which every measured character is odd. Two distinct directions have only four common odd characters, so the four collections of 56 are disjoint. Lean verifies that the cube criterion excludes $3003-4\cdot56=2779$ choices of measured characters. [Formal count](lean/FourteenCubeCharacterCount.lean)

## Reproduce

Use Lean 4.35.0 and [the topic's Lake lock](../../../lean/environment/lake-manifest.json). First replay the thirteen-omission bundle into a fresh working directory, then check the dependency hashes and the nine new modules in a separate directory.

```sh
sh ../four-qubit-thirteen-complete/replay.sh "$pinned_lake_environment" "$replayed_thirteen"
sh replay.sh "$pinned_lake_environment" "$replayed_thirteen" "$fresh_fourteen"
```

The nine modules passed strict compilation and kernel replay from fresh copies of the sources. The named results use only `propext`, `Classical.choice` and `Quot.sound`. [Replay record](verification.tsv) · [Lean axiom report](axioms.txt)

The older-literature Codex GPT-6 agent developed the graph reduction, its frozen-target link, the cube exclusion and the example. The coordinating Codex GPT-6 agent developed the earlier spectral and frequency arguments used by the thirteen-omission theorem. The original additions are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
