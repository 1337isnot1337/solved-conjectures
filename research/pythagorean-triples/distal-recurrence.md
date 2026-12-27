# Pythagorean triple recurrence in measurably distal systems

OpenAI Codex, 27 December 2026. Research for https://github.com/1337isnot1337/solved-conjectures/issues/3049 .

The recurrence question associated to Graham's Problem 6, https://mathweb.ucsd.edu/~ronspubs/07_04_favorite_problems.pdf#page=4 , appears in Frantzikinakis and Mountakis, Conjecture 2 at https://arxiv.org/pdf/2508.09778#page=2 . For general systems that question needs a finite-cover hypothesis. This note obtains the conclusion for sets of positive measure in measurably distal systems, and a necessary condition for failure in an arbitrary ergodic system. The unrestricted finite-color question remains open.

## The result

Let $`G=\mathbb Q_{>0}`$ with multiplication and let $`T`$ be an ergodic probability-preserving action of $`G`$ on a standard probability space $`(X,\mu)`$. Write $`T_s f=f\circ T_s`$. Measurably distal systems can be built from the trivial system using compact group extensions, factors and inverse limits. We use this notion as in Moreira, Richter and Robertson, https://doi.org/10.1017/etds.2022.19 .

**Theorem.** If the system is measurably distal and $`E`$ has measure $`\delta>0`$, then for each $`\epsilon>0`$ there are positive integers $`u,v,w`$ with $`u^2+v^2=w^2`$ such that

```math
\mu(T_u^{-1}E\cap T_v^{-1}E\cap T_w^{-1}E)>\delta^3-\epsilon.
```

One can use the same triple for any prescribed finite list of sets and require $`u/w`$ arbitrarily small.

**Obstruction in a general system.** If all the triple intersections for $`E`$ are null, then for every measurably distal factor $`\mathcal D`$ one must have

```math
\mathbb E(1_E\mid\mathcal D)\le 1-\delta\quad\text{almost surely}.
```

In particular a finite coloring of the positive integers has a monochromatic Pythagorean triple if its multiplicative orbit closure on the positive rationals admits a measurably distal ergodic model retaining all its finite coloring constraints. We give a precise version below.

## Arithmetic input

Use the two-character lemma of https://github.com/1337isnot1337/solved-conjectures/blob/research/research/pythagorean-triples/sparse-primes.md with the omitted set of primes empty. It is based on Leng's construction, https://arxiv.org/pdf/2609.34676#page=3 . Its probability averages $`\mathcal A`$ sample

```math
u=2MN,\quad v=M^2-N^2,\quad w=M^2+N^2,\qquad A=u/w,\quad B=v/w
```

where $`M>N>0`$ and $`A\to0`$ uniformly as the outer parameter tends to infinity. For any two characters $`\alpha,\beta`$ of $`G`$ the nested limit is

```math
\mathcal A[\alpha(A)\beta(B)]
\longrightarrow 1_{\{\alpha=1\}}1_{\{\beta\in H\}} .
```

Here $`H`$ is the Borel subgroup of characters equal on all but finitely many primes to $`p\mapsto\chi(p)p^{it}`$ for some Dirichlet character $`\chi`$ and real $`t`$. By the spectral theorem let $`P`$ denote the orthogonal spectral projection onto $`H`$. It fixes constants.

In particular, with $`g,h`$ bounded functions,

```math
\mathcal A\left[\alpha(A)\int g\ T_Bh\,d\mu\right]
\longrightarrow 1_{\{\alpha=1\}}\int g\ Ph\,d\mu.
\tag{1}
```

Indeed integrate the two-character limit against the finite complex cross-spectral measure giving $`\int g\ T_B h\,d\mu`$. The nested limsup of the absolute error passes inside its total variation measure by repeated bounded reverse Fatou. Applying the same argument with characters of $`A`$ or $`A/B`$ in place of the two-character product shows that the pair averages for each of these ratios converge to the projection onto constants, since the system is ergodic.

## A joining independent on every distal factor

Form the average of the distributions of

```math
(x_1,x_0,x_2)=(T_Ax,x,T_Bx),\qquad x\sim\mu.
```

Each is invariant under the simultaneous action because $`G`$ is abelian. In any limit joining $`\lambda`$ along averages satisfying (1) and the pair limits, the first coordinate is independent of each of the other two separately. For the other pair we have

```math
\int g(x_0)h(x_2)\,d\lambda=\int g\ Ph\,d\mu.
\tag{2}
```

Here are details on limits to allow for general measurable functions. A standard probability system can be realized modulo null sets in a compact metric shift with continuous action by coding the translates of a countable separating family of sets. In that model choose a countable uniformly dense family in the continuous functions and a countable orthonormal basis of eigenfunctions for the Kronecker subspace. The latter exists by separability and simultaneous diagonalization on finite-dimensional invariant subspaces for an abelian group. Include all the tests (1) for eigencharacters in this basis, the trivial character and the two pair limits for the dense family. For the first $`n`$ tests choose parameters, all at least $`n`$, making the sum of the absolute errors less than $`1/n`$. This is possible by finite subadditivity of the nested limsup. Take a weakly convergent subsequence of the laws. Integrals of products of bounded measurable functions of the three separate coordinates pass to this limit as well, by bounded continuous approximation in $`L^1(\mu)`$ and fixed marginals. These approximations also extend the countable tests to all bounded $`g,h`$.

For an eigenfunction $`e`$ of nontrivial character $`\alpha`$ one obtains

```math
\int e(x_1)g(x_0)h(x_2)\,d\lambda
=\lim\mathcal A\left[\alpha(A)\int e g\ T_B h\,d\mu\right]=0 .
\tag{3}
```

Eigenfunctions have constant modulus by ergodicity. Products of tests on the last two coordinates span a dense subspace of the $`L^2`$ of their joint law. Hence the entire Kronecker factor in coordinate 1 is independent of the **joint** pair of coordinates 0 and 2.

Now take any measurably distal factor $`\mathcal D`$ of the first coordinate and consider the joining it has with the system of the pair, endowed with the marginal law from (2). The Kronecker factor of $`\mathcal D`$ pulls back into the Kronecker factor of the first coordinate. Thus (3) gives the product law on the two Kronecker factors. By Definition 1.2 and Theorem 1.4 of Moreira, Richter and Robertson, https://doi.org/10.1017/etds.2022.19 , this joining is the product. Their theorem applies to a countable group and allows an arbitrary system as the other member of the joining. In particular, the pair system need not be ergodic.

We conclude that $`\mathcal D`$ in coordinate 1 is independent of the entire pair. For a bounded $`\mathcal D`$-measurable $`f`$ the limit formula is therefore

```math
\lim\mathcal A\int T_A f\ g\ T_B h\,d\mu
=\left(\int f\,d\mu\right)\int g\ Ph\,d\mu
\tag{4}
```

along the chosen subsequence.

## Deductions

In the distal case use $`f=g=h=1_E`$ in (4). The right side is $`\delta\|P1_E\|_2^2\ge\delta^3`$. By invariance under $`T_w`$ the integrand after integration is the probability of the required triple intersection. This proves the single-set assertion.

### Common triples with large returns

A large average for each set separately would not justify the simultaneous assertion. We use two consequences of the same joining and arithmetic averages.

First, in the distal system, if $`f`$ is bounded and orthogonal to the Kronecker subspace, then for bounded $`g,h`$ along our subsequence

```math
\mathcal A\left|\int T_A f\ g\ T_B h\,d\mu\right|\longrightarrow 0 .
\tag{5}
```

Indeed, weight each sampled law by a scalar of modulus at most one depending on the sampled triple, chosen so the integral becomes its absolute value. Any subsequential weak limit of the resulting complex measures is invariant and has density bounded in modulus by one with respect to $`\lambda`$. This follows by testing domination against the absolute value of any continuous function. Bounded measurable product tests pass to such limits by the same marginal approximation as above.

In the distal case $`\lambda=\mu\otimes\nu`$, where $`\nu`$ is the joint law of coordinates 0 and 2. An invariant density in $`L^2(\mu\otimes\nu)`$ has only Kronecker spectrum in the first coordinate. To see this, use the density as the kernel of a Hilbert–Schmidt operator from $`L^2(\mu)`$ to $`L^2(\nu)`$. Invariance makes the operator intertwine the actions. Its adjoint times itself is compact, positive and commutes with the action. Every nonzero eigenspace of this compact operator is finite-dimensional and invariant, hence lies in the Kronecker subspace. The kernel operator therefore annihilates $`f`$. This proves (5) by applying the weighted limit to the product test.

Second, for finitely many vectors $`v_j\in L^2(\mu)`$ we can require, at the same sampled triple,

```math
\Re\langle T_B v_j,v_j\rangle
\ge\|\mathbb E(v_j\mid\mathcal K)\|_2^2-\eta
\tag{6}
```

for any $`\eta>0`$, where $`\mathcal K`$ denotes the Kronecker factor. We can also require that finitely many prescribed characters of $`A`$ and of $`B`$ be within $`\eta`$ of 1. The events imposing all these conditions have positive lower probability along our sequence, provided we include the countably many additional limit tests described next when selecting that sequence. These tests are specified from the vectors and the requested characters before taking a joining limit.

Indeed, write each positive spectral measure $`\sigma_j`$ as its restrictions to the countably many cosets of $`H`$ of positive mass and a remainder $`\sigma_j'`$ giving every coset mass zero. Then

```math
\mathcal A\left|\int \xi(B)\,d\sigma_j'(\xi)\right|^2\longrightarrow
\iint 1_{\{\xi\zeta^{-1}\in H\}}\,d\sigma_j'(\xi)d\sigma_j'(\zeta)=0.
```

On a coset $`\beta H`$ the corresponding integral differs in mean absolute value from $`\beta(B)\sigma_j(\beta H)`$ by a quantity tending to zero. This follows by integrating the mean-square convergence of $`(\xi/\beta)(B)`$ to 1. Both conclusions use the two-character limit and the bounded reverse Fatou argument as in (1). Keep finitely many cosets of each measure, leaving less than $`\eta/4`$ total mass in its omitted positive-mass cosets. The sum of all positive coset masses is at least the total mass of the point atoms, which is $`\|\mathbb E(v_j\mid\mathcal K)\|_2^2`$.

For the finite list consisting of the chosen representatives on $`B`$ and all the other prescribed characters on $`A,B`$, the joint distribution of their values tends to Haar measure on a closed subgroup of a finite torus. In fact all Fourier coefficients tend to 1 on the subgroup of integer exponent vectors for which the combined first character is trivial and the combined second character belongs to $`H`$. They tend to 0 elsewhere. These are the Fourier coefficients of Haar measure on its annihilator. This uses only countably many character limits. Any open neighborhood of the identity has positive lower probability, by weak convergence. Choose it small enough that replacing the retained phases by 1 costs less than $`\eta/4`$ in each sum and that the prescribed character tolerances hold. The mean errors above are less than $`\eta/2`$ outside an event of probability tending to zero, by Markov's inequality. This proves (6) with the asserted freedom.

Now let $`f=1_E`$, $`k=\mathbb E(f\mid\mathcal K)`$ and $`v=\sqrt{k}f`$, once for each set in the finite list. Use (6) for these vectors. By finite eigenfunction approximations to $`k`$ and $`\sqrt{k}`$, the extra character conditions can make both $`\|T_A k-k\|_2`$ and $`\|T_B\sqrt{k}-\sqrt{k}\|_2`$ arbitrarily small. By (5) we may simultaneously make the triple integral with $`f-k`$ in the first position arbitrarily small in absolute value, as its exceptional probability tends to zero. Thus

```math
\int T_A f\ f\ T_B f\,d\mu
\quad\text{is arbitrarily close to}\quad
\int k f\ T_B f\,d\mu
\quad\text{and hence to}\quad
\langle T_B v,v\rangle.
```

For the last comparison use $`0\le f,k\le1`$ and the bound on the translate of $`\sqrt{k}`$. Finally

```math
\|\mathbb E(v\mid\mathcal K)\|_2^2=\int k^3\,d\mu\ge \delta^3 .
```

Taking the tolerances sufficiently small proves the simultaneous assertion, with $`A`$ as small as desired.

### Obstruction for arbitrary ergodic systems

For the general obstruction, put $`E_i=\{x_i\in E\}`$. By (2) the probability of $`E_0\cap E_2`$ is $`q=\|P1_E\|_2^2\ge\delta^2`$. If every triple intersection is null, then this event lies in $`E_0\setminus E_1`$ up to a null set. Condition on $`\mathcal D`$ in coordinate 1. Independence from the pair on the left and the product law of coordinates 1 and 0 on the right give

```math
\delta^2\le q\le
\delta\big(1-\mathbb E(1_E\mid\mathcal D)(x_1)\big).
```

This proves the claimed bound.

## Transfer to colorings

More explicitly, for a coloring $`c`$ of the positive integers consider the space of colorings $`x`$ of $`G`$ for which every finite restriction is realized by $`c`$ after some common integer dilation clearing its denominators. This is a compact invariant subshift. It is nonempty by the finite intersection property. If it supports a measurably distal ergodic invariant probability, take a positive-measure color class at site 1. The theorem supplies a monochromatic triple in this subshift, and its finite pattern transfers back to the integers.

This hypothesis is a genuine restriction on the proof. The independence on the Kronecker factors in (3) gives the requisite joint independence through the distal hypothesis. Pairwise independence of the three entries alone would not justify (4).
