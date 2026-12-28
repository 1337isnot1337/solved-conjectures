# Maximum families with no intersection of size one

Claude and Cinna Davis · 27 December 2026

How many $`k`$-element subsets of an $`n`$-set can we choose if no two of them may meet in exactly one element? One way is to take all $`k`$-sets that contain two fixed elements. Call this a 2-star. It has $`\binom{n-2}{k-2}`$ members.

The case $`n=q^2+q+1`$, $`k=q+1`$ is special, because the lines of a projective plane of order $`q`$ do the opposite and always meet in exactly one point. Here a 2-star has the largest possible size. For $`q=2`$ there are other families of the same size. [Aljohani, Bamberg and Cameron conjectured in 2017](https://arxiv.org/pdf/1706.01365v2#page=16) (Conjecture 6.1) that for $`q>2`$ there are none, and checked $`q=3`$ and $`q=4`$. Cameron also lists the question as [Problem 17](https://cameroncounts.github.io/web/problems/oldprob_sta.html). [Cherkashin](https://arxiv.org/pdf/2408.00484#page=3) asked the same for every $`k>3`$ with $`n=k^2-k+1`$. In May 2026 [Cherkashin and Shubin](https://arxiv.org/pdf/2605.30092v1#page=3) settled $`3k-3\le n\lt k^2-k+1`$ and wrote that "the most interesting case $`n=k^2-k+1`$ remains open".

**The conjecture is true, for every $`k\ge4`$.** No projective plane is needed.

> **Theorem.** Let $`k\ge4`$ and $`n=k^2-k+1`$. The largest families of $`k`$-subsets of an $`n`$-set with no two members meeting in exactly one element are exactly the 2-stars. If two $`k`$-sets are joined when they meet in exactly one element, the resulting graph has chromatic number at least $`n+1`$.

## Idea

- The size bound comes from the least eigenvalue of the graph, as in Cherkashin's proof. When it is attained, the indicator function of the family is a sum of weights over the pairs inside a set.
- Suppose two members $`A`$ and $`B`$ are disjoint. Look at the $`k`$-sets inside $`A\cup B`$ that have $`i`$ elements in $`A`$, and let $`h(i)`$ be the proportion that belongs to the family. The pair weights make $`h`$ a quadratic polynomial in $`i`$.
- We know $`h(0)=h(k)=1`$ and $`h(1)=h(k-1)=0`$. The only such quadratic has $`h(2)=\frac{3-k}{k-1}`$, which is negative for $`k\ge4`$. A proportion cannot be negative.
- So any two members share at least two elements, and Wilson's theorem on such families finishes the proof.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/one-intersection-cocliques/PROOF.md). It uses no computation.
- [Review, sources and search for earlier work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/one-intersection-cocliques/REVIEW.md).
- [Exact checks of the formulas and of the exceptional case](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/one-intersection-cocliques/check_exact.py).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3734) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md), with the classification for $`k=3`$ and $`n=7`$. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3250).
