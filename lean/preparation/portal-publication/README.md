# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Boundary thresholds in the partition graph (Lyudogovskiy, Problem 6.3)

## Original statement

    For each positive integer $n$, let $G_n$ have all integer partitions of $n$ as vertices. Two distinct partitions are adjacent if one is obtained from the other by transferring one unit from one part to a different part (allowing a new part, omitting a zero remainder and reordering). Let $d(\lambda)$ be the largest cardinality of a clique of $G_n$ containing $\lambda$, minus one. Define the exact simplex layer and the layer threshold by
    $$L_r(n)=\{\lambda\vdash n:d(\lambda)=r\},\qquad \tau(r)=\min\{n\ge1:L_r(n)\ne\varnothing\}.$$
    The phase boundary $\partial_{r,r+1}(n)$ consists of the endpoints of all edges between $L_r(n)$ and $L_{r+1}(n)$. Problem 6.3 asks to determine
    $$\tau_{\partial}(r)=\min\{n\ge1:\partial_{r,r+1}(n)\ne\varnothing\},$$
    whenever the defining set is nonempty, and in particular whether $\tau_{\partial}(r)=\tau(r+1)$ for every $r\ge1$.
    
    Prove the complete answer: for every $r\ge1$ both minima are attained and
    $$\tau_{\partial}(r)=\tau(r+1)=1+\frac{(r+1)(r+2)}2.$$
    For $r=0$, show that the defining set for $\tau_{\partial}(0)$ is empty, so the boundary threshold is undefined under Definition 4.5.

## Source or original work

    Fedor B. Lyudogovskiy, Simplex Stratification and Phase Boundaries in the Partition Graph, arXiv:2603.23228v1 (24 March 2026). DOI: 10.48550/arXiv.2603.23228. §6, Problem 6.3 (Boundary thresholds), printed p. 12; identical equality question in §5.5, Problem 5.4, p. 10. Definitions 2.1–2.5 (p. 3), Proposition 4.3 and Definition 4.5 (p. 7).

## Definitions and assumptions

    $n$ ranges over positive integers and $r$ over nonnegative integers. Partitions have strictly positive parts, with their multiplicities retained. Every adjacency is a literal unit transfer between distinct part occurrences, with a virtual zero recipient allowed. Layers are exact local dimensions. A boundary threshold is defined only for a nonempty set of positive sizes.
