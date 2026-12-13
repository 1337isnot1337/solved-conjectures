# Preserving three-term progressions in a limit

This lemma is used at both lattice scales and in the proof of
[real atomicity](BOUNDED-LAG.md).
The extra compact group records oscillations visible to three-term counts.
The distinction between a lattice and the real line matters for its connectedness.

## Statement

Let $`G_n`$ be $`n^{-1}\mathbb Z`$ with measure $`1/n`$ per point, or let every
$`G_n=\mathbb R`$ with Lebesgue measure. Denote the measure by $`m_n`$.
At $`x\in G_n`$ we have a measurable subprobability law $`\nu_{n,x}`$ on a
compact metric space $`Y`$. A point of $`Y`$ can encode a colour and a score.
Allow the zero measure at unused positions. Assume

```math
dm_n(x)\,d\nu_{n,x}(y)\ \longrightarrow\ d\lambda(x,y)
```

vaguely on $`\mathbb R\times Y`$, passing to a subsequence if necessary.
Local mass bounds always permit this. Fix any countable family of Borel
sets $`B\subseteq Y`$ whose boundaries have $`\lambda`$-measure zero over
each bounded interval.

There is a subsequence, a compact metrizable abelian group $`K`$ with Haar
probability $`du`$, and measurable subprobability laws $`\nu_{x,u}`$ with

```math
dx\int_K d\nu_{x,u}(y)\,du=d\lambda(x,y)
```

in the sense of measures. Use tests $`f_n(x)=1_I(x)\nu_{n,x}(B)`$ with
$`I`$ a bounded interval with rational ends, and let
$`F(x,u)=1_I(x)\nu_{x,u}(B)`$. For every three such tests, with independent
choices of intervals and sets,

```math
\begin{aligned}
&\lim_n\int_{G_n^2} f_{1,n}(x)f_{2,n}(x+t)f_{3,n}(x+2t)
                    \,dm_n(x)\,dm_n(t)
\\ &=\int_{\mathbb R^2}\int_{K^2}
  F_1(x,u)F_2(x+t,u+v)F_3(x+2t,u+2v)
  \,du\,dv\,dx\,dt .
\end{aligned}
\tag{1}
```

For inputs on the real line $`K`$ is connected.

## Frequency extraction

Write $`e(t)=\exp(2\pi i t)`$. Use
$`\widehat f(\xi)=\int f(x)e(-\xi x)\,dm_n(x)`$. In the lattice case frequencies
lie in $`\mathbb R/n\mathbb Z`$ with Lebesgue measure on one period. In the
continuous case they lie in $`\mathbb R`$. These are the Plancherel
normalizations. Distance in the first case is taken modulo the period.

For each test and each positive integer $`k`$, the frequencies with
$`|\widehat f_n|\ge1/k`$ lie in a bounded number of unit balls, uniformly
for large $`n`$. In fact the transforms have uniformly bounded $`L^2`$ norm
and a common Lipschitz constant for that test, by bounded spatial support.
A 1-separated subset of the indicated frequencies has disjoint small
neighborhoods on which the modulus is at least $`1/(2k)`$, proving the
bound and hence the covering assertion by maximality.

List all these centres as a countable family of frequency sequences
$`\xi_{j,n}`$, padding unused entries of each finite list by zero. For each
integer vector $`b`$ of finite support, pass diagonally so that
$`\sum_j b_j\xi_{j,n}`$ either escapes every ball about zero or converges
to a finite real limit, using shortest representatives for bounded
frequencies. The vectors with finite limit form a subgroup $`L`$ and their
limits give a homomorphism $`\ell:L\to\mathbb R`$.
There are real numbers $`c_j`$ with $`\ell(b)=\sum_j b_jc_j`$ on $`L`$.
Indeed extend rationally to the rational span of $`L`$, then extend by a
basis to all finitely supported rational vectors.

Set $`\theta_{j,n}=\xi_{j,n}-c_j`$. Now bounded relations tend to zero.
Define

```math
K=\{u\in(\mathbb R/\mathbb Z)^{\mathbb N}: b\cdot u=0
                           \text{ for every }b\in L\},\qquad
u_n(x)=(x\theta_{j,n}\bmod 1)_j .
```

The character group of $`K`$ is $`\mathbb Z^{(\mathbb N)}/L`$ by compact
abelian duality. For continuous inputs, if an integer multiple other than
zero of a real frequency sequence stays bounded, the sequence stays bounded.
Hence this quotient is torsion-free and $`K`$ is connected. Equivalently
each finite coordinate projection is a subtorus, by integer diagonalization
of the relations supported there, and their inverse limit is connected.

## The limit law

The unmarked measures $`dm_n(x)\delta_{u_n(x)}`$ converge locally to
$`dx\,du`$ on the real line times the infinite torus, with $`du`$ supported
on $`K`$. Test first against a character and an interval in $`x`$. The
character tends uniformly to one there for a bounded relation.
Otherwise the integral tends to zero by integration of an exponential or
the geometric sum bound on the lattice. In the latter case the normalized
sum on a bounded interval is $`O(1/\mathop{\mathrm{dist}}(\xi,n\mathbb Z))`$
for a nonzero frequency modulo $`n`$. Approximation by trigonometric
polynomials gives the assertion.

Take a further vague limit with the marks $`\nu_{n,x}`$ included. Its
unmarked marginal is dominated by $`dx\,du`$, so disintegration gives the
laws $`\nu_{x,u}`$, absorbing the marginal density in their masses.
Projection away from the torus recovers $`\lambda`$. The test boundaries
are null since the spatial marginal is dominated by Lebesgue measure and
the mark boundary assumption holds. For a character $`\chi`$ represented by
$`b`$ write $`\omega_{\chi,n}=\sum_j b_j\theta_{j,n}`$. It follows that, for
each real $`s`$,

```math
\widehat f_n(\omega_{\chi,n}+s)
\longrightarrow
\widehat F(s,\chi)
=\int F(x,u)e(-sx)\overline{\chi(u)}\,dx\,du.
\tag{2}
```

Different representatives change the frequency by $`o(1)`$. Distinct
characters have frequencies whose mutual distances tend to infinity.

## The count

On the left of (1), the count is exactly

```math
\int \widehat f_{1,n}(\xi)\widehat f_{2,n}(-2\xi)
                          \widehat f_{3,n}(\xi)\,d\xi .
\tag{3}
```

This follows by evaluating the convolution of the two outer tests at
twice the middle position and integrating against the middle test.
Fourier inversion here applies to the convolution, whose transform is
integrable by Cauchy–Schwarz.

On the right of (1) the same argument gives

```math
\sum_{\chi\in\widehat K}\int_{\mathbb R}
\widehat F_1(s,\chi)\widehat F_2(-2s,-2\chi)
                         \widehat F_3(s,\chi)\,ds .
\tag{4}
```

The character notation is additive. The series of absolute integrals
converges by Plancherel on the outer tests and the $`L^1`$ bound for the middle
one. On the product group the convolution of the two outer $`L^2`$ functions
is continuous, so its inverse transform can indeed be evaluated at doubled
points, also when doubling on $`K`$ is not surjective.

For a finite set of characters and a fixed radius, the corresponding
frequency windows in (3) are eventually disjoint. The integral on their
union tends to the same finite, truncated part of (4) by (2) and dominated
convergence. For level $`1/k`$ of the first test, take the characters of all
its covering centres and a radius large enough to include their bounded
offsets $`c_j`$ and the unit balls. Outside these windows the error in (3)
is at most

```math
k^{-1}\|\widehat f_{2,n}(-2\cdot)\|_2\,
       \|\widehat f_{3,n}\|_2=O(1/k).
```

The first norm is unchanged by doubling on the frequency circle, and gains
a factor $`1/\sqrt2`$ on the real line. Enlarge the finite selection and
radius to make the omitted absolute integral in (4) at most $`1/k`$ too.
Taking $`k\to\infty`$ proves (1).

## Fixing a step

For bounded compactly supported tests on $`\mathbb R\times K`$ the integral
of their product at a fixed progression step $`(t,v)`$, integrated only
over the initial point $`(x,u)`$, is continuous in the step. This follows by
translation continuity in $`L^1`$ and a telescoping difference. Thus when
the right side of (1) vanishes for nonnegative tests, this integral is zero
at **every** step. In particular we can set either step coordinate to zero
and integrate over the other. This conclusion concerns almost every
initial point, which is all that is needed in the application.
