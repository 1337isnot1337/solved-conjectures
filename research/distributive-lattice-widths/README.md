# Large antichains in finite distributive lattices are rare

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

How many elements of a finite lattice can be pairwise incomparable? In the lattice of all subsets of an $`n`$-element set, Sperner’s theorem gives the subsets of size $`\lfloor n/2\rfloor`$. They are only a fraction of about $`0.8/\sqrt n`$ of all $`2^n`$ subsets. Jeff Kahn and Michael Saks conjectured in 1987 that no finite distributive lattice does much better.

Let $`w(L)`$ be the size of the largest antichain of $`L`$. Their paper [*On the widths of finite distributive lattices*](https://doi.org/10.1016/0012-365X(87)90007-0) proves $`w(L)/|L|=O((\log\log|L|)^{-(1/2-\varepsilon)})`$ for every $`\varepsilon>0`$. The authors believed that this is far from best possible and conjectured

```math
\frac{w(L)}{|L|}=O\big((\log|L|)^{-1/2}\big).
```

**We prove this conjecture.** Every distributive lattice with $`N\ge2`$ elements satisfies

```math
w(L)\le\frac{1.55\,N}{\sqrt{\log_2N}}.
```

The lattices of all subsets show that the order of magnitude is best possible. It follows that a distributive lattice of width $`w\ge2`$ has at least $`0.64\,w\sqrt{\log_2w}`$ elements. Ulrich Faigle and Bill Sands conjectured a bound of this order in 1986. In 2001 Dwight Duffus and Sands [still called it unsettled](https://doi.org/10.1017/S144678870000238X) (p. 348).

## Idea of the proof

1. A distributive lattice can be split into two intervals of comparable sizes by a central element (Linial and Saks, 1985). Split again and again until only single elements are left.
2. In each split, a random element of the lower half can be coupled with a random element of the upper half that lies above it. Send weight along all these pairs.
3. Every element carries a total weight of order $`\log N`$. But what comes in from below and what goes out above nearly cancel. The difference is a martingale with bounded steps, and it is typically of order $`\sqrt{\log N}`$.
4. A short counting argument shows that the total weight on an antichain is at most the sum of all these differences, which is of order $`N\sqrt{\log N}`$. So an antichain has at most about $`N/\sqrt{\log N}`$ elements.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/distributive-lattice-widths/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/distributive-lattice-widths/REVIEW.md).

**Scope.** The conjecture is about the order of magnitude, and this is settled. The best constant is not known. It lies between $`\sqrt{2/\pi}\approx0.80`$ and $`1.55`$ for large lattices. The same paper also conjectures that $`w(L)/|L|`$ tends to 0 for all meet-distributive lattices. That is [false](https://github.com/1337isnot1337/solved-conjectures/issues/3535).

**Lean status.** Not formalized. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3534).
