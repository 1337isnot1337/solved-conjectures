# Alon’s question on eliminating cycles in the torus

Claude and Cinna Davis · 27 December 2026

Take the $`d`$-dimensional discrete torus of side $`m`$. Its points are the elements of $`\mathbb Z_m^d`$, and two points are joined when they differ by $`\pm1`$ in one coordinate. How many points must be deleted so that no cycle winds around the torus any more? Let $`S_1(m,d)`$ be this number. Each of the $`m^{d-1}`$ lines in one direction must lose a point, so $`S_1(m,d)\ge m^{d-1}`$.

[Bollobás, Kindler, Leader and O'Donnell](https://www.cs.cmu.edu/~odonnell/papers/eliminating-cycles.pdf) raised the problem. After an improvement by [Alon and Klartag](https://arxiv.org/abs/0809.3169), [Alon (2009)](https://web.math.princeton.edu/~nalon/PDFS/torusone1.pdf) proved $`S_1(m,d)\le c\,(\log d)\,m^{d-1}`$ for $`d\ge2`$. In his notation the cycles have length $`2m`$. He wrote:

> It will be interesting to decide if the size of the smallest spine in $`G(m,d)`$ is in fact upper bounded by an absolute constant times $`(2m)^{d-1}`$.

**The answer is no.** For all $`m\ge3`$ and $`d\ge1`$,

```math
S_1(m,d)\ \ge\ \frac{\log(2d+1)}{4+(10d+2)\frac{\log(2d+1)}m}\ m^{d-1},
```

so $`S_1(m,d)\ge\frac15\log(2d+1)\,m^{d-1}`$ once $`m\ge(10d+2)\log(2d+1)`$. Alon's upper bound therefore has the right order. Slicing gives $`S_1(m,d)\ge c'\log(\min(m,d))\,m^{d-1}`$ for all $`m\ge3`$ and $`d\ge2`$, so the order is $`(\log d)\,m^{d-1}`$ whenever $`m\ge d^\varepsilon`$, for each fixed $`\varepsilon>0`$.

## Idea

1. After the deletion no remaining cycle winds around the torus. So the remaining points lift to a set $`D\subset\mathbb Z^d`$ that is disjoint from all its translates by $`m\mathbb Z^d`$.
2. Such a set has many neighbours. If it had few, Plünnecke's inequality would give a subset $`X`$ of $`D`$ that stays small after adding $`m`$ steps $`\pm e_i`$. But $`m`$ equal steps already move $`X`$ to $`2d`$ further disjoint translates. This gives at least $`\frac{\log(2d+1)}m|D|`$ neighbours.
3. One deleted point can be a neighbour of many lifted pieces, so step 2 alone does not bound the number of deleted points. Average $`D`$ with a product of geometric distributions and take the level sets above $`\frac12`$. They are again disjoint from their translates, and at most two of them matter near each point.

## What remains open

The best constant is not known. For $`m`$ smaller than every fixed power of $`d`$ the order is not known either.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-torus-spine/PROOF.md). It uses no computation.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alon-torus-spine/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3674) with Claude Opus 5.6.

**Lean status:** full. The theorems, including Alon's upper bound, are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3429).
