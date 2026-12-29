# No rule for overlapping convex bodies beats aligning their centroids

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**Earlier results, checked 29 December 2026.** Before this draft, Zixuan He gave the threshold in [Question 19](https://worldresearchstate.com/research/papers/WRS-P003498/v/1/paper.pdf#page=2), the core and its equality criterion in [Remark 17](https://worldresearchstate.com/research/papers/WRS-P003500/v/1/paper.pdf#page=2) and the sharp constant in [Question 22](https://worldresearchstate.com/research/papers/WRS-P005084/v/1/paper.pdf#page=2). See the [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/centroid-alignment-of-convex-bodies/SOURCES.md#earlier-announcements) for the dated announcements, full papers and differences in scope. We claim no priority for these results.

**Suppose that you want to shift several convex bodies so that they overlap as much as possible, and that you may only use a fixed centre point of each body. Then no choice of the centre point has a better guarantee than the centroid. We prove this and answer the other questions that [David Victor Feldman](https://arxiv.org/pdf/2608.04516v1.pdf#page=10) left open in his 2026 paper on this problem.**

Feldman proved that aligning the centroids in $`\mathbb R^n`$ always gives more than

```math
\kappa=\Bigl(\frac2{n+1}\Bigr)^n
```

of the largest possible common volume, and that $`\kappa`$ cannot be improved. For two bodies in the plane this is the constant $`\frac49`$ conjectured by de Berg, Devillers, van Kreveld, Schwarzkopf and Teillaud in the 1990s. His paper ends with four questions, and one more is stated in a remark.

## The answers

| Question | Answer |
| --- | --- |
| [19](https://arxiv.org/pdf/2608.04516v1.pdf#page=10): do two bodies suffice to come close to the worst case $`\kappa`$ in every dimension, as they do in the plane? | No. Families of $`m`$ bodies come close to $`\kappa`$ exactly when $`m\ge n`$. [Earlier paper](https://worldresearchstate.com/research/papers/WRS-P003498/v/1/paper.pdf#page=2). |
| [20](https://arxiv.org/pdf/2608.04516v1.pdf#page=10): which centre point has the best guarantee? Is any guarantee better than $`\kappa`$? | None is better than $`\kappa`$, so the centroid is a best choice. The Steiner point, which Feldman suggests as a test case, guarantees at most $`2^{1-n(n+1)/2}\lt\kappa`$. |
| [21](https://arxiv.org/pdf/2608.04516v1.pdf#page=10): must a nearly worst family look like Feldman's example? | Yes. The best intersection is nearly symmetric, and in almost all directions some body is nearly a cone that the intersection almost spans. The errors are bounded by powers of the distance to the worst case. |
| [22](https://arxiv.org/pdf/2608.04516v1.pdf#page=10): what is the sharp constant for $`m`$ log-concave functions, when the integral of the product replaces the volume? | It is $`e^{-n(m-1)}`$. So there is no positive constant that works for every number of functions. [Earlier paper](https://worldresearchstate.com/research/papers/WRS-P005084/v/1/paper.pdf#page=2). |
| [Remark 17](https://arxiv.org/pdf/2608.04516v1.pdf#page=9): is the "offcenter core" of a body $`A`$ with centroid $`0`$ always $`\frac n{n+1}A`$? | No. It is $`\frac1{n+1}\mathrm{conv}(nA\cup(A-A))`$, which equals $`\frac n{n+1}A`$ exactly when $`-A\subseteq(n-1)A`$. This fails for every simplex. [Earlier paper](https://worldresearchstate.com/research/papers/WRS-P003500/v/1/paper.pdf#page=2). |

In Question 20 the rule must treat congruent bodies alike: if a body is moved, its centre point moves with it. Nothing else is assumed, not even continuity.

## Why no centre point is better

1. **Long simplices.** Take simplices with $`n`$ edges of very different lengths that meet at right angles. In such a simplex the centre point has $`n+1`$ barycentric coordinates that add up to 1.
2. **Order in disorder.** A rule could treat each of these simplices differently. By Ramsey's theorem, however, there are infinitely many length scales such that all simplices with edges from this list have almost the same barycentric coordinates $`\lambda_0,\dots,\lambda_n`$.
3. **A box.** From these simplices we build families that contain a common long box. Two bodies limit each direction of the box. When the centre points are put together, the direction $`i`$ of the box shrinks to a fraction of about $`2\lambda_{k_i}`$. We can arrange that $`k_1,\dots,k_n`$ are any $`n`$ of the $`n+1`$ indices.
4. **Averages.** Whatever the numbers $`\lambda_k`$ are, some choice of $`n`$ of them has $`\prod2\lambda_{k_i}\le(\frac2{n+1})^n`$ by the inequality of arithmetic and geometric means.

## Why $`n`$ bodies are needed

In a family close to the worst case, the best intersection is nearly symmetric, and near almost every boundary point one of the bodies is nearly a cone that has its tip on the opposite side. A body that is a cone in two different directions satisfies a simple inequality between two barycentric coordinates. Together with the symmetry of the intersection it forces the two directions to be opposite. So each body can limit only one pair of opposite directions. With fewer than $`n`$ bodies the intersection would be unbounded.

[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/centroid-alignment-of-convex-bodies/PROOF.md) contains the full proofs. The script [check.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/centroid-alignment-of-convex-bodies/check.py) compares the statements with numerical examples, and [search.py](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/centroid-alignment-of-convex-bodies/search.py) is the search for bad pairs of bodies mentioned at the end of the proof. Sources and the prior-art search are in [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/centroid-alignment-of-convex-bodies/SOURCES.md).

## Scope

- The centroid is not the only best choice. The centre of the largest inscribed ellipsoid has the same guarantee.
- The first half of Question 19 alone has a short answer: for two bodies and $`n\ge3`$ a theorem of Fradelizi from 1997 already gives a larger bound than $`\kappa`$. The exact worst case for $`m`$ bodies with $`2\le m\lt n`$ remains open. The proof gives upper and lower bounds for it.
- The bounds in the answer to Question 21 are explicit up to one constant from the stability theorem of Figalli, Maggi and Pratelli. We do not claim that the powers are the best ones.

**Lean status.** Not formalized. The proofs are written out in full and use published theorems of Fradelizi, of Figalli, Maggi and Pratelli, and standard facts on convex bodies. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3556).
