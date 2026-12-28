# Do Pauli measurements that distinguish all pure states also rule out mixed alternatives?

## Original statement

Let $n\ge 1$ be an integer. Let $S$ contain the identity and be a subset of the tensor products of $n$ factors from $I,X,Y,Z$ with no extra phases. For a density matrix $\rho$ put $M_S(\rho)=(\operatorname{Tr}(P\rho))_{P\in S}$. If $M_S$ is injective on all pure states, must $M_S(\rho)=M_S(\sigma)$ imply $\rho=\sigma$ for every pure state $\rho$ and every density matrix $\sigma$?

## Source or original work

Huai-Ming Yu restates a question posed explicitly by Hengjian Li, Baisong Sun and Bei Zeng. Their results cover three qubits and any register whose omitted observables commute pairwise. Chao Zhang, Xuanran Zhu and Bei Zeng had observed agreement numerically. Yu’s Statement is reproduced under CC BY 4.0 with adapted typesetting, a Chinese translation and a Lean formulation.

## Definitions and assumptions

The matrices act on $n$ qubits. The single-qubit factors are the identity and the three standard Pauli matrices. A density matrix is a positive semidefinite complex matrix with trace one. A pure state has rank one. The same set $S$ supplies only the listed expectations in both comparisons.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Statement. Pure and mixed alternatives in Pauli tomography

https://raw.githubusercontent.com/hmyuuu/OP/68ccf71350ade2f512e9e26698190a38c883e54b/proposals/OP-0037-pauli-pure-vs-mixed-tomography/proposal.md

Paper 6b31bc5dc7d3ca8cc5de62c6 / 3 / statement

SHA-256: 29e68ea2cd982090276c97a66d121443b3f45b3009f44309eecb2ce6a8024c3f

Statement, universal implication for Pauli measurement schemes, lines 9 to 20

For any integer $n\ge 1$, let $\mathcal P_n$ consist of all tensor products of $n$ factors from the single-qubit identity $I$ and Pauli matrices $X,Y,Z$, with no overall phases. Choose any fixed subset $S\subseteq\mathcal P_n$ containing the identity. For a density matrix $\rho$ (positive semidefinite with trace one), the data are exactly

```math
M_S(\rho)=\bigl(\mathrm{Tr}(P\rho)\bigr)_{P\in S}.
```

Only these expectation values are supplied. A pure state is a rank-one density matrix. Define two properties of **the whole measurement scheme**.

* **UDP** (uniquely determined among pure states) holds if any two pure states with equal data are equal.
* **UDA** (uniquely determined among all states) holds if, for every pure $\rho$ and every density matrix $\sigma$, equality $`M_S(\rho)=M_S(\sigma)`$ implies $\rho=\sigma$.

**Prove or disprove that UDP implies UDA for every $n$ and $S$.** A counterexample must distinguish *every* pair of different pure states while allowing at least one pure state to share its data with a mixed state.
