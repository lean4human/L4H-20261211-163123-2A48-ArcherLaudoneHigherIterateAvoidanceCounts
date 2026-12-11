# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Archer–Laudone’s higher-iterate counts for permutations avoiding 132

## Original statement

    For a permutation $\pi$ of $[n]=\{1,\ldots,n\}$, write each disjoint cycle starting with its largest entry and order the cycles by increasing largest entry. Erasing the parentheses gives the one-line notation of the fundamental bijection $\theta(\pi)$.
    
    Let $t_n^k(132)$ count the permutations $\pi$ for which every $\theta^i(\pi)$ with $0\le i\le k$ avoids the pattern $132$, where $\theta^0$ is the identity. Prove that for every integer $n\ge 3$ the following formulas hold.
    
    $$
    t_n^k(132)=
    \begin{cases}
    3n-4 & k=3,\\
    2n-1 & k=4,\\
    n+2 & k=5,\\
    5 & k\ge 6.
    \end{cases}
    $$

## Source or original work

    Kassie Archer and Robert P. Laudone, Pattern avoidance and the fundamental bijection, arXiv:2407.06338v1 (8 July 2024), DOI 10.48550/arXiv.2407.06338. Section 4, Conjecture 4.5, p. 15, the table following the displayed formula for the second iterate.

## Definitions and assumptions

    A permutation $w$ avoids $132$ when there are no positions $a<b<c$ with $w_a<w_c<w_b$. The positions may be nonconsecutive. The original table leaves the lower bound on $n$ implicit. For $n=1$ or $n=2$, every iterate avoids $132$ because the permutations have fewer than three entries, so $t_1^k(132)=1$ and $t_2^k(132)=2$ for every $k\ge 0$.
