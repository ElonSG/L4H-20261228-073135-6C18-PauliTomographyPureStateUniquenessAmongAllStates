# Four-qubit Pauli tomography with at most thirteen omissions

The target asks whether a Pauli measurement family that distinguishes all pure states (UDP) also distinguishes each pure state from every density matrix (UDA). This proof covers four qubits and any family that omits at most thirteen of the 256 Pauli labels. The unrestricted question remains open. [Frozen target](../../../lean/targets/proposition/Target.lean) · [Prior census and spectral proof](../four-qubit-rank-six-census/README.md)

Zhang, Zhu and Zeng reported agreement of UDP and UDA in Pauli measurement searches. Li, Sun and Zeng posed the general implication in Section VI and proved the three-qubit case and the case of pairwise commuting omissions. Yu stated the implication for a fixed measurement family in the note used for the frozen Lean target. [Zhang, Zhu and Zeng, Section VI](https://arxiv.org/pdf/2305.10811v2#page=8) · [Li, Sun and Zeng, Theorems 2 and 3 and Section VI](https://arxiv.org/pdf/2610.12320v1#page=11) · [Yu's statement](https://raw.githubusercontent.com/hmyuuu/OP/68ccf71350ade2f512e9e26698190a38c883e54b/proposals/OP-0037-pauli-pure-vs-mixed-tomography/proposal.md)

[RankSixOrbitCheckedCoverage.lean](lean/RankSixOrbitCheckedCoverage.lean) proves `PauliTomography.four_qubit_uda_of_udp_at_most_thirteen` by discharging `RankSixCensusLeafCoverage`, the premise in the earlier conditional result. At exactly thirteen omissions, the earlier reduction leaves an aligned support with a rank-six active pairing form and maximum anticommutation matching of size four.

[RankSixTutteFiniteRegions.lean](lean/RankSixTutteFiniteRegions.lean) uses a vertex set from the Tutte–Berge obstruction to a five-pair matching. It reduces the remaining supports to lists in two regions, determined by two or three independent constraints. [RankSixTutteOrbitCertificate.lean](lean/RankSixTutteOrbitCertificate.lean) validates the orbit descents used within each of the 47 normalized pairing forms. Each descent comes with an automorphism that preserves the support properties and transports a leaf witness back. [RankSixTutteOrbitSearch.lean](lean/RankSixTutteOrbitSearch.lean) turns successful checks on these regions into the universal leaf statement.

The finite part splits the computation into 250 rectangular checks. Each of 47 grouping modules checks that its listed rectangles cover both branches and combines their proofs. At each enumerated leaf, the checker verifies a five-pair matching or a frequency witness for the spectral exclusion. The final theorem applies the prior physical reduction to the checked leaf statement.

## Reproduce

Use Lean 4.35.0 and the [topic's dependency lock](../../../lean/environment/lake-manifest.json), which pins Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. From this directory, run the following against a Lake environment with that lock and cache and a new working directory.

```sh
sh replay.sh "$pinned_lake_environment" "$fresh_work_directory"
```

The replay checks the source digests, builds 451 modules in dependency order, and checks each result with `leanchecker`. It reads 132 unchanged sources from earlier bundles and the frozen target. The remaining 319 are in this directory. The final `.compile.log` records the theorem's axiom report.

The verified run completed all 250 rectangular checks, all 47 grouping checks and the final module. The final implication and its coverage lemma use `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay exits](verification.tsv) · [Lean axiom report](axioms.txt)

The older-literature Codex GPT-6 agent developed the graph and Tutte reductions, checked the orbit transports, formalized the finite traversal and prepared the batched certificates. The coordinating Codex GPT-6 agent developed the spectral and frequency arguments used at the leaves and coordinated the preceding public results. Earlier source credits are in the linked bundles. The original additions here are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
