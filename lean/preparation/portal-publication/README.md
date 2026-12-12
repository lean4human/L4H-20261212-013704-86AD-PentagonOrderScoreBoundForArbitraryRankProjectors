# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Arbitrary-rank KCBS pentagon bound for measurement-order scores

## Original statement

    Does the following inequality hold for every positive dimension and every pentagon of projections satisfying the assumptions?
    $$
    \lambda_{\max}\!\left(\sum_{i=1}^5 P_i\right)-2
    \ \le\
    \max_{1\le i\le 5} T(P_i,P_{i+2})\,T(P_{i+1},P_{i+3}).
    $$
    Here $\lambda_{\max}$ is the largest eigenvalue of the Hermitian sum. For each $i$, the product uses the two crossing chords from $i$ to $i+2$ and from $i+1$ to $i+3$.

## Source or original work

    Shengjun Wu, Measurement-order dependence bounds uncertainty, contextuality, steering, and Bell nonlocality, November 2026 preprint, version one. Section Six, subsection B, Conjecture Two, printed page fourteen.

## Definitions and assumptions

    Let $d\ge 1$ be an integer and let $P_1,\ldots,P_5$ be orthogonal projections on $\mathbb C^d$ of arbitrary ranks, with $P_iP_{i+1}=0$ for every $i$. Vertex indices are taken modulo five.
    
    For projections $P,Q$ on $\mathbb C^d$, consider the binary Lüders measurements with outcome projectors $E_1(R)=R$ and $E_0(R)=I-R$ for $R\in\{P,Q\}$. Let $\mathcal D_d$ be the set of positive semidefinite matrices on $\mathbb C^d$ with trace one. At the same input $\rho\in\mathcal D_d$, the records for measuring $P$ then $Q$ and $Q$ then $P$, indexed in both cases by the outcomes of $P$ and $Q$, are
    $$
    p^\rho_{PQ}(a,b)=\operatorname{Tr}(\rho E_a(P)E_b(Q)E_a(P)),\qquad
    p^\rho_{QP}(a,b)=\operatorname{Tr}(\rho E_b(Q)E_a(P)E_b(Q))
    \qquad(a,b\in\{0,1\}).
    $$
    The total-variation order score is
    $$
    T(P,Q)=\max_{\rho\in\mathcal D_d}\frac12\sum_{a,b\in\{0,1\}}
    \left|p^\rho_{PQ}(a,b)-p^\rho_{QP}(a,b)\right|.
    $$
    Each pair of projections has its own maximization over inputs.
