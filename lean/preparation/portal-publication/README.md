# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do Pauli measurements that distinguish all pure states also rule out mixed alternatives?

## Original statement

    Let $n\ge 1$ be an integer. Let $S$ contain the identity and be a subset of the tensor products of $n$ factors from $I,X,Y,Z$ with no extra phases. For a density matrix $\rho$ put $M_S(\rho)=(\operatorname{Tr}(P\rho))_{P\in S}$. If $M_S$ is injective on all pure states, must $M_S(\rho)=M_S(\sigma)$ imply $\rho=\sigma$ for every pure state $\rho$ and every density matrix $\sigma$?

## Source or original work

    Huai-Ming Yu restates a question posed explicitly by Hengjian Li, Baisong Sun and Bei Zeng. Their results cover three qubits and any register whose omitted observables commute pairwise. Chao Zhang, Xuanran Zhu and Bei Zeng had observed agreement numerically. Yu’s Statement is reproduced under CC BY 4.0 with adapted typesetting, a Chinese translation and a Lean formulation.

## Definitions and assumptions

    The matrices act on $n$ qubits. The single-qubit factors are the identity and the three standard Pauli matrices. A density matrix is a positive semidefinite complex matrix with trace one. A pure state has rank one. The same set $S$ supplies only the listed expectations in both comparisons.
