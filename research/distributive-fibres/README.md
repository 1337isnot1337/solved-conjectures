# Fibres of distributive lattices are large

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

How few elements of a lattice can meet all of its maximal antichains? Such a set of elements is called a *fibre*. In the lattice of all subsets of an $`n`$-element set, the sets comparable to one set of size $`\lfloor n/2\rfloor`$ form a fibre. It has only about the square root of all $`2^n`$ elements. Dwight Duffus and Bill Sands asked in 2001 whether a fibre of a finite distributive lattice can be much smaller than that.

For a distributive lattice $`D`$ let $`f(D)`$ be the smallest size of a fibre. In [*Minimum sized fibres in distributive lattices*](https://doi.org/10.1017/S144678870000238X) they proved $`f(D)\ge c\cdot2^{\sqrt{(\log_2|D|)/3}}`$ and called this "a far cry from what we believe to be true". They made these two conjectures, the second of which implies the first.

> **Conjecture 1.** There is a constant $`\rho>0`$ such that $`f(D)\ge|D|^\rho`$ for all distributive lattices $`D`$.
>
> **Conjecture 4.** There is a constant $`c>0`$ such that every distributive lattice $`D`$ contains $`|D|^c`$ pairwise disjoint maximal antichains.

**We prove both conjectures.** Up to constant factors, every fibre has at least $`|D|^{0.12}`$ elements, and there are always $`|D|^{0.02}`$ pairwise disjoint maximal antichains.

## Idea of the proof

1. A finite distributive lattice consists of the down-closed subsets of an ordered set $`P`$. They correspond to the antichains of $`P`$, so $`P`$ has exactly $`N=|D|`$ antichains.
2. Call an antichain of $`P`$ popular if many antichains of $`P`$ contain it. Simple counting shows that only few antichains are popular. So only few antichains $`S`$ can be split into two popular parts.
3. Take any other antichain $`S`$. Call a down-closed set $`x`$ large if the part of $`S`$ inside $`x`$ is not popular, and small otherwise. The border between small and large sets contains a maximal antichain $`A_S`$ of $`D`$.
4. If $`x`$ lies on this border, then $`x`$ determines an unpopular part of $`S`$. So each $`x`$ is on the border for only few antichains $`S`$. A fibre has to meet all the sets $`A_S`$, so it is large.

This works if $`N`$ is much larger than $`4^d`$, where $`d`$ is the largest size of an antichain of $`P`$. Otherwise a similar argument with the subsets of one antichain of size $`d`$ is enough.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/distributive-fibres/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/distributive-fibres/REVIEW.md).

**Scope.** The exponents are not best possible. It stays open whether $`f(D)\ge c\sqrt{|D|}`$ always holds. Conjectures 2 and 3 of the same paper, on monotonicity and on Boolean lattices as the extreme case, are also still open.

**Lean status.** Not formalized. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3558).
