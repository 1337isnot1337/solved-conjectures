# The disc algebra up to homeomorphisms of the circle

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`A`$ be the disc algebra, regarded as a set of functions on the unit circle $`\mathbb T`$. Let $`\widetilde A`$ be the set of all functions $`f\circ\varphi`$ with $`f\in A`$ and $`\varphi`$ a sense-preserving homeomorphism of $`\mathbb T`$.

H. S. Shapiro asked for a good characterisation of $`\widetilde A`$. He also asked whether a function in $`\widetilde A`$ can coincide with

```math
L(e^{i\theta})=\sum_{n=1}^\infty 2^{-n}e^{-i2^n\theta}
```

on a set of positive measure, and conjectured that it cannot. This is [Problem 8.12](https://arxiv.org/pdf/1809.07200v2#page=193) in *Research Problems in Function Theory* by Hayman and Lingham, and the 2018 edition reports no progress.

**Theorem 1.** It can. For every continuous function $`h`$ on $`\mathbb T`$ and every $`\varepsilon>0`$ some function in $`\widetilde A`$ equals $`h`$ on a closed set of measure larger than $`2\pi-\varepsilon`$. For $`h=L`$ the set cannot have full measure.

**Theorem 2.** A continuous function $`g`$ on $`\mathbb T`$ that is not constant belongs to $`\widetilde A`$ if and only if

* $`g`$ is not constant on any arc of positive length, and
* $`g`$ has a continuous extension to the closed disc whose restriction to the open disc is open, light and sense-preserving. Light means that the set where it takes a given value contains no connected set with more than one point.

## The proof

* **Theorem 1** is short. A homeomorphism of the circle can map a closed set of almost full measure onto a closed set of measure 0. By the Rudin–Carleson theorem every continuous function on a closed set of measure 0 is the restriction of a function in $`A`$.
* **Full measure is impossible for $`L`$**, because the curve $`L`$ has a negative winding number about some point, and curves in $`\widetilde A`$ do not.
* **Theorem 2** uses Stoïlow's theorem. It writes the extension as a bounded analytic function composed with a homeomorphism $`h`$ of the open disc. The main step is to show that $`h`$ extends to a homeomorphism of the closed disc. If it did not, the analytic function would be constant or $`g`$ would be constant on an arc.

Theorem 1 uses homeomorphisms that do not preserve sets of measure 0, which the problem allows. The variant that excludes them is not treated.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3741) with Claude Opus 5.6.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/disc-algebra-homeomorphisms/PROOF.md) is complete and uses no computation.

**Lean status:** partial. [Lean proves](FORMALIZATION.md) Theorem 1, the statements on $`L`$ and the necessity part of Theorem 2. The sufficiency part assumes Stoïlow's published factorisation theorem. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/disc-algebra-homeomorphisms/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3424).
