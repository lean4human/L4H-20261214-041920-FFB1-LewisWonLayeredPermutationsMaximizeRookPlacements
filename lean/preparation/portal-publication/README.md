# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lewis and Won’s Conjecture on Layered Permutations Maximizing Rook Placements

## Original statement

    Is it true that for every positive integer $n$ there is a permutation $w\in S_n$ of the following form such that $C(v)\le C(w)$ for every $v\in S_n$?
    
    - For $n=1$, take the unique permutation as the degenerate case.
    - For $n\ge 2$, there is a positive integer $m$ with $2m\le n$ such that the permutation matrix of $w$ is block diagonal, with an anti-diagonal permutation matrix of size $m$ at each end and an identity matrix of size $n-2m$ in the middle. The middle block may be empty.
    
    The degenerate case follows the paragraph immediately before the conjecture, where the authors include size one among the first eight sizes with a maximizer of the stated form.

## Source or original work

    Joel Brewster Lewis and Robert Won, Non-attacking rook placements on crossword grids (2026), page seventeen, Conjecture Three dot Fourteen.

## Definitions and assumptions

    Let $S_n$ be the permutations of $\{1,\dots,n\}$. For $w\in S_n$, the black cells of $\operatorname{Grid}(w)$ are exactly the cells $(i,w(i))$. A complete non-attacking rook placement is a set of white cells that meets each maximal nonempty contiguous run of white cells in a row or column exactly once. Let $C(w)$ be the number of these placements.
