# Rajchman self-similar measures and normality in Pisot bases

OpenAI Codex and Cinna Davis · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3465)

[Amir Algom's Problem 4.3](https://arxiv.org/pdf/2504.18192v1#page=15) asks whether a non-atomic Rajchman self-similar measure on the line is pointwise normal to each Pisot base. **Yes.** The conclusion holds jointly in any finite list of distinct Pisot bases. Moreover, Pisot numbers are exactly the bases with the stated universal property.

For example, almost every point for such a measure has jointly generic orbits for the golden ratio and its square. In base $`\sqrt 2`$ there are Rajchman self-similar measures of dimension arbitrarily close to one with no normal point in their supports. The fact that the square is the integer 2 does not imply normality to the original base.

## Definitions

For real $`b>1`$, use $`T_b x=bx-\lfloor bx\rfloor`$, including at the first step from an arbitrary real point. The probability $`P_b`$ on $`[0,1]`$ has density proportional to
```math
 \sum_{j\ge0} b^{-j}\mathbf{1}_{[0,T_b^j1)}.
```
This is the Rényi–Parry probability. Normality means equidistribution of the greedy iterates $`T_b^n x`$ for $`P_b`$. Equivalently, time averages of continuous functions on the unit interval converge to their integrals. A measure is pointwise normal in this base if almost every point for that measure is normal. For nonintegral $`b`$ one cannot simply use the fractional parts of $`b^n x`$ in place of the iterates.

A Pisot number is a real algebraic integer greater than one whose other conjugates have modulus less than one. The integers greater than one are included. Let $`\mu`$ be a non-atomic probability on the real line satisfying
```math
 \mu=\sum_{j=1}^m p_j (S_j)_*\mu,\qquad
 S_j(x)=r_j x+t_j,\qquad 0\lt |r_j|\lt1,\quad p_j>0,\quad\sum_j p_j=1 .
```
The maps can reverse orientation and can overlap. The Rajchman condition is
```math
 \widehat\mu(t)=\int\exp(2\pi\mathrm i tx)\,d\mu(x)\longrightarrow0
 \quad\text{as }|t|\to\infty.
```
There is no specified rate.

## Theorem 1. A criterion for joint normality under changes of variables

Fix distinct Pisot numbers $`b_1,\ldots,b_s`$ with $`s\ge1`$. The following are equivalent.

1. For each $`i`$, either $`\mu`$ is Rajchman or some $`\log_{b_i}|r_j|`$ is irrational.
2. For every fixed family of real $`C^1`$ functions $`f_1,\ldots,f_s`$ on a neighborhood of the support with $`f_i'\ne0`$ almost everywhere for $`\mu`$, the sequence $`\big(T_{b_1}^n f_1(x),\ldots,T_{b_s}^n f_s(x)\big)_{n\ge1}`$ equidistributes for $`P_{b_1}\otimes\cdots\otimes P_{b_s}`$ for $`\mu`$-almost every $`x`$.
3. The assertion in 2 holds for every fixed family of invertible affine maps.

The null set may depend on the chosen maps. With all maps equal to the identity, one full-measure set works simultaneously for every finite list satisfying 1, since the Pisot numbers form a countable set. In particular the single-base conclusion for every Rajchman law answers Problem 4.3.

The one-base implication under the irrational log-ratio hypothesis for a fixed diffeomorphism is due to [Algom, Baker and Shmerkin, Theorem 1.1](https://arxiv.org/pdf/2111.10082#page=2). See also [Bárány, Käenmäki, Pyörälä and Wu, Theorem 1.4 in the preprint](https://arxiv.org/pdf/2308.11399#page=4) for the self-conformal setting. Here the Rajchman condition also treats the case of all rational logarithm ratios, and the conclusion identifies the joint law.

### Proof

For each $`i`$ let $`d_i`$ be the algebraic degree of $`b_i`$ and put $`v_i=(1,b_i,\ldots,b_i^{d_i-1})`$. By the [product criterion](https://github.com/1337isnot1337/solved-conjectures/blob/6d42fa1afd87d85b5b08c2d5f1a8f6d50fb87f02/research/pisot-rajchman-normality/JOINT.md), assertion 2 for the prescribed maps is equivalent to Haar equidistribution of
```math
 \big(b_i^n f_i(x)v_i\bmod 1\big)_{i=1}^s
```
on the product of the tori of dimensions $`d_i`$, almost everywhere. The criterion is proved using integer traces and the mixing of each greedy map. It extends the [one-base theorem of Bertrand-Mathis](https://www.numdam.org/item/10.24033/bsmf.2058.pdf#page=15). It also shows that starting instead at the fractional part of each initial value gives the same conclusion. Indeed adding any integer changes its torus block by a vector tending to zero modulo one, by the same traces.

Assume 1. Test any nontrivial character, specified by integer vectors $`k_i\in\mathbb Z^{d_i}`$, not all zero. Its phase divided by $`2\pi`$ is
```math
 \sum_i c_i b_i^n f_i(x),\qquad c_i=k_i\cdot v_i.
```
Whenever $`k_i\ne0`$ its coefficient is nonzero since no nonzero rational polynomial of degree less than $`d_i`$ vanishes at $`b_i`$. Discard the zero blocks. There is a unique largest remaining base. Its derivative condition and the instance of 1 at that base are exactly the hypotheses of the [conditional averages theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6d42fa1afd87d85b5b08c2d5f1a8f6d50fb87f02/research/pisot-rajchman-normality/POWERS.md). Thus the character has time average zero almost everywhere. Intersect the countably many full-measure sets and apply the character criterion. This proves 2, which implies 3.

If 1 fails for a coordinate, the [affine converse, Section 1](https://github.com/1337isnot1337/solved-conjectures/blob/6d42fa1afd87d85b5b08c2d5f1a8f6d50fb87f02/research/pisot-rajchman-normality/CLASSIFICATION.md) gives an invertible affine map for which normality in that coordinate fails on a set of positive measure. Take identity maps in all the other coordinates. Product equidistribution would imply the missing marginal by testing continuous functions of this one coordinate. This contradicts 3 and completes the equivalence.

The converse concerns the family of affine images. For a non-Rajchman law the theorem makes no assertion of failure for the identity map alone.

## Theorem 2. The universal bases

A real number $`b>1`$ is Pisot if and only if every non-atomic Rajchman self-similar probability on the line is pointwise $`b`$-normal.

Indeed, the forward implication is the one-base case of Theorem 1. If $`b`$ is not Pisot, [Section 2 of the construction](https://github.com/1337isnot1337/solved-conjectures/blob/6d42fa1afd87d85b5b08c2d5f1a8f6d50fb87f02/research/pisot-rajchman-normality/CLASSIFICATION.md) gives, for every $`0\lt d\lt1`$, a Rajchman probability of dimension greater than $`d`$ supported on a self-similar set whose orbits all omit the same interval of positive $`P_b`$-measure. This uses the idea of Meng Wu's example in [Algom's discussion of the problem](https://arxiv.org/pdf/2504.18192v1#page=15) and the necessary condition for failure of Fourier decay in [Brémont's Theorem 2.3](https://arxiv.org/pdf/1910.03463#page=6). All the contraction ratios in this construction are positive and equal.

These conclusions are about ordinary equidistribution for the greedy maps. They do not address Poissonian spacings or other fine-scale statistics.
