# A regular limit gives a strict gain

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

We strengthen the [strict gain for an individual pattern](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md). The argument allows irrational rotations, probabilistic occupancies and arbitrarily complicated measurable sets. The relevant regularity is an average translation estimate on the probabilities. We do not assume regularity of the boundary of their support.

## 1. Hypotheses and result

Let $`0\in B\subseteq[0,S]\cap\mathbb Z`$, where $`S`$ is a nonnegative integer. A set of integers above $`S`$ is legal if it has no term equal to a sum of distinct smaller terms plus $`b\in B`$. Write $`R_B(N)`$ for the supremum of the reciprocal weight at minimum at least $`N`$, and $`H_B`$ for its limit. Fix integers $`C\ge2`$, $`q\ge1`$ and $`a\ge0`$. Use the group
```math
 X=\mathbb R\times\mathbb Z/q\mathbb Z\times\mathbb T^a,\qquad
 g=(0,1,\theta),\qquad \mathbb T=\mathbb R/\mathbb Z,
```
with measure $`dz`$ given by length times probability Haar measure in the other two coordinates.

For each $`z=(x,r,u)`$ give a measurable probability distribution $`p(z)`$ on binary words $`w_0\dots w_S`$ of length $`S+1`$. Require the following almost everywhere.

1. Every word of positive probability avoids two ones at positive distance in $`B`$. Outside $`1\le x\le C`$ the word is all zero.
2. The law of $`w_1\dots w_S`$ under $`p(z)`$ agrees with the law of $`w_0\dots w_{S-1}`$ under $`p(z+g)`$. When $`S=0`$ both are the empty word.
3. With $`f(z)`$ the probability of $`w_0=1`$, for $`2\le h\le C`$ and $`b\in B`$ we have
```math
 f(z_1)\cdots f(z_h) f(z_1+\cdots+z_h+b g)=0
 \quad\text{for almost every }(z_1,\dots,z_h)\in X^h .
 \tag{1}
```

These are the local word and multiple-sum conditions of [the compact limit argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/SPECTRUM.md) in finite dimension. To pass from data there when $`K`$ is a closed subgroup of a finite-dimensional torus, use the coordinates of Section 4 there. At time $`x`$ use the point $`\sigma(x/D)+u'`$ with $`u'=(r,u)`$ in the kernel of the time projection. Take conditional probabilities for the word at positions $`0,\ldots,S`$ and extend by the all-zero word outside the window. Invariance gives condition 2, and (3) there gives (1) since $`D>C^2`$ rules out wrap. More generally this applies if the conditional word probabilities factor through such a finite projection, since independent Haar variables project to independent Haar variables and the density $`f`$ then factors as well.

Use the ordinary $`\ell^1`$ distance on probability vectors. A displacement $`v\in\mathbb R^{a+1}`$ is added to the real and torus variables, leaving the residue fixed. Put
```math
 I=\int_{1\le x\le C} f(z)\,\frac{dz}{x},\qquad
 \Delta(t)=\sup_{\|v\|_\infty\le t}\int_X\|p(z+v)-p(z)\|_1\,dz .
```

**Theorem.** Suppose $`I>0`$. For some constants $`c>0,K_0>0`$ and all sufficiently large integers $`N`$,
```math
 R_B(N)\ge I+c\frac{\log N}{N}
 -K_0\left(\frac1N+\Delta(1/N)\right).
 \tag{2}
```
In particular $`I\le H_B`$, since translations are continuous in $`L^1`$ after subtracting the constant all-zero law. If $`I=H_B`$ and $`R_B(S+1)=H_B`$, then
```math
 \Delta(t)\gg t\log(1/t)\quad\text{for all sufficiently small }t>0.
```
Indeed use (2) at $`N=\lceil1/t\rceil`$ and monotonicity. In this case no such maximizing law can have $`\Delta(t)=O(t)`$. For example piecewise constant laws on finitely many boxes satisfy that upper estimate. The theorem by itself does not assert that a maximizing law has finite dimension or this regularity.

## 2. A random sample of integer sites

Take $`\zeta`$ uniform in $`[0,q)`$ and independently choose a random vector $`\xi\in\mathbb R^a`$ with a rapidly decreasing smooth probability density whose Fourier transform, in the convention $`\exp(-2\pi i v\cdot\xi)`$, vanishes when $`\|v\|_\infty\ge1`$. For existence, take a nonzero smooth function supported in $`(-1/4,1/4)^a`$, square the absolute value of its inverse Fourier transform and normalize the integral. Fourier inversion gives the support assertion by convolution, and integration by parts gives rapid decrease. Omit this variable when $`a=0`$.

For $`N\le n\lt CN`$ take the point
```math
 z_n=\left((n+\zeta)/N,\ n\bmod q,\ n(\theta+\xi/N)\right).
 \tag{3}
```
At every such $`n`$ the torus coordinate is Haar by the vanishing of all nonconstant Fourier coefficients. In each residue the real-coordinate intervals have length $`q/N`$ and are consecutive. Thus
```math
 \mathbb E\sum_{n=N}^{CN-1}\frac{f(z_n)}n\ge I-O_{q,C}(1/N).
 \tag{4}
```
Indeed for $`x=(n+\zeta)/N`$ we have $`1/n\ge1/(Nx)`$, the density of $`x`$ there is $`N/q`$ and at most length $`q/N`$ at the left of the window in any residue is missed.

We will also need an estimate allowing restriction of $`\xi`$. For a nonnegative integrable function $`F`$ on $`X`$, a unit cube $`Q_l=l+[0,1)^a`$ with $`l\in\mathbb Z^a`$ and any $`R>0`$,
```math
 \frac1N\sum_n\mathbb E\big[1_{\xi\in Q_l} F(z_n)\big]
 \le K_R(1+\|l\|_\infty)^{-R}\int_X F(z)\,dz .
 \tag{5}
```
On $`Q_l`$ the density is bounded by the given decay factor times a constant. Under scaling by $`n/N\in[1,C]`$ and reduction modulo one its image has bounded multiplicity with no increase of density on each sheet. For the real coordinate use the disjoint intervals within each residue as in (4). The estimate also holds with $`z_n+g`$ since translation preserves $`dz`$. For $`a=0`$ take just one cube and decay factor one.

## 3. Average differences

Write $`d=a+1`$ and let $`D_s(z)`$ be the average of $`\|p(z+v)-p(z)\|_1`$ for $`v`$ uniform in $`[-s,s]^d`$. Then
```math
 \int D_s(z)\,dz\le\Delta(s),\qquad
 \Delta(s)\le\lceil Ns\rceil \Delta(1/N)\quad(s>0).
 \tag{6}
```
The second inequality follows by splitting a displacement into equal parts. For $`\|v\|_\infty\le s`$,
```math
 \|p(z)-p(z+v)\|_1\le D_s(z)+2^dD_{2s}(z+v).
 \tag{7}
```
Average the triangle inequality through $`z+w`$ for $`w`$ uniform in the cube of radius $`s`$. The corresponding displacements from $`z+v`$ lie in the cube of radius $`2s`$ with density ratio at most $`2^d`$ before projection onto the torus.

On $`\xi\in Q_l`$ set $`s_l=(1+\|l\|_\infty)/N`$. Consecutive sites satisfy $`z_{n+1}=z_n+g+v`$ for $`v=(1,\xi)/N`$ in the continuous coordinates. Thus (5)–(7), summed over the cubes with $`R>a+2`$, give
```math
 \frac1N\sum_{n=N}^{CN-2}\mathbb E
 \|p(z_{n+1})-p(z_n+g)\|_1=O(\Delta(1/N)).
 \tag{8}
```
The use of (7) allows the displacement to be correlated with the sites being compared.

## 4. Avoiding forbidden differences

Condition on the points (3). Give the word at site $`n`$ its marginal law $`p(z_n)`$. Couple the suffix of length $`S`$ at $`n`$ and the prefix of length $`S`$ at $`n+1`$ to agree with probability one minus their total variation distance. Such a coupling assigns their common mass to equal values and pairs the remaining masses arbitrarily. Fill in the two other digits conditionally. These consecutive couplings can be joined successively by conditional probabilities because the common word at a shared site has the same marginal. All almost-everywhere conditions on individual sites are applicable by (5).

Keep as candidate indices the sites whose first digit is one. At every mismatch between $`n`$ and $`n+1`$ discard the next $`S`$ sites if present. For any surviving pair at distance at most $`S`$, all intervening words agree on their overlaps. Thus both ones occur in the earlier word and their distance cannot belong to $`B`$. The expected cost of discarding is $`O(\Delta(1/N))`$ by (8), since a mismatch costs at most $`S/N`$ in weight and its probability is at most half the norm in (8) by condition 2. For $`S=0`$ this step costs nothing.

## 5. Avoiding sums, including repeated inputs

Put $`U=\{f>0\}`$ and fix
```math
 A_1=2S+Cq+2,\qquad A_2=C+A_1,\qquad
 \delta=\frac{1}{2(C+1) A_2^d}.
```
On cube $`Q_l`$ discard a candidate $`n`$ if the fraction of displacements $`w`$ in $`[-A_2s_l,A_2s_l]^d`$ with $`z_n+w\notin U`$ exceeds $`\delta`$. For a site $`z`$ failing this test, $`\delta f(z)\le D_{A_2s_l}(z)`$ because $`f`$ vanishes off $`U`$ and a change in $`f`$ is bounded by the change in the probability vector. The conditional probability of being a surviving candidate given the sites is at most $`f(z_n)`$, even after the previous deletions. Thus (5) and (6) bound the expected loss of weight by $`O(\Delta(1/N))`$.

Suppose there remained an equality $`n_0=n_1+\cdots+n_h+b`$ with $`2\le h\le C`$ and $`b\in B`$, even allowing repetitions. For the corresponding points the difference between $`z_0'=z_{n_0}`$ and $`\sum_{i=1}^h z_{n_i}+b g`$ is a displacement in the continuous variables,
```math
 v=\bigl(b-(h-1)\zeta,\, b\xi\bigr)/N,\qquad
 \|v\|_\infty\le A_1s_l .
```
Perturb the inputs independently by uniform vectors in $`[-s_l,s_l]^d`$, using separate perturbations even for repeated terms. Form the output as the sum of the perturbed points plus $`b g`$. Its displacement from $`z_0'`$ is the sum of the perturbations minus $`v`$. In real coordinates before reducing modulo one, every input and output displacement has density at most $`(2s_l)^{-d}`$ and is supported in the cube of radius $`A_2s_l`$. This uses the fact that convolution with a probability density does not increase a supremum bound.

Each of these $`h+1`$ perturbed points is outside $`U`$ with probability at most $`A_2^d\delta`$. With positive probability all are in $`U`$. The perturbed inputs have a joint density with respect to the product measure, even at fixed residues since the residue group is finite. This contradicts (1).

## 6. The gain

By (4) and the deletion estimates, some resulting set $`A`$ of integers in $`[N,CN)`$ satisfies
```math
 w(A)\ge I-O\bigl(1/N+\Delta(1/N)\bigr).
```
All possible forbidden sums have been addressed, since for large $`N`$ an empty sum with a remainder is too small, one input requires a forbidden positive difference, and more than $`C`$ inputs are too many. The exclusions for multiple inputs allow repetitions. Also $`|A|\ge NI/2`$ for large $`N`$.

Use Section 2 of [the interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md) with this $`A`$. Translating $`A`$ by the first $`N`$ positive multiples of $`1+S+\sum_{a\in A}a+CN^2`$ and keeping $`A`$ itself gives a legal set and adds at least a positive constant times $`(\log N)/N`$. This proves (2).
