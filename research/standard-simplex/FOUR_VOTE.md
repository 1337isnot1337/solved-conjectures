# A quantitative four-candidate neighborhood of Plurality Is Stablest

We transfer [local tetrahedral stability](TETRAHEDRAL_STABILITY.md)
to the discrete functions in [ProofAtlas 402](https://www.proofatlas.ai/open-problems/#problem-top500-omission-w050054-plurality-is-stablest-balanced-positive-correlation-clause).
The hypothesis below can be checked using only the first-degree coefficients.
The full conjecture does not have that hypothesis.

## Statement

Fix $`0<\rho<1`$. Let $`f:[4]^n\to\Delta_4`$ have mean
$`\mathbf1/4`$ under independent uniform inputs. Let $`X,Y`$ have
independent coordinate pairs in which $`Y_j`$ keeps $`X_j`$ with
probability $`\rho`$ and otherwise resamples uniformly. Set
$`S_\rho(f)=\mathbb E\langle f(X),f(Y)\rangle`$.
Write $`E=\mathbf1^\perp\subset\mathbb R^4`$ and
$`Z_j=2(e_{X_j}-\mathbf1/4)\in E`$. In orthonormal coordinates on
$`E`$ these are the three orthonormal mean-zero basis functions per
voter. Stack them into $`Z\in E^n`$. Put

```math
M=\mathbb E[f(X)Z^*]:E^n\longrightarrow E,\qquad
m_*=\mathbb E\max_{1\le i\le4}G_i,
```

where $`G`$ is standard Gaussian in $`E`$. Let $`S_*`$ be Gaussian
tetrahedral stability at $`\rho`$. This is the limiting four-candidate
plurality agreement by the multivariate central limit theorem applied
to the two correlated sums of centered votes. The Gaussian tie
probability is zero.

**Theorem.** There are constants $`\delta,c,C>0`$ and
$`0<\tau_0<e^{-e}`$, depending only on $`\rho`$, with the following
property. Suppose

```math
\max_{i,j}\mathbb E\,\mathop{\mathrm{Var}}_{X_j}(f_i)\le \tau
\le\tau_0,\qquad
\|M\|_*\ge m_*-\delta ,
```

where $`\tau>0`$ and the star norm is the sum of singular values.
Then $`M`$ has rank three. Write $`B=(MM^*)^{-1/2}M`$ with the
inverse on $`E`$. Let $`V_B`$ choose the largest coordinate of $`BZ`$,
splitting ties uniformly. Then

```math
S_\rho(f)\le S_*-c\big(\mathbb E\|f(X)-V_B(X)\|_1\big)^2
+C\frac{\log\log(1/\tau)}{\log(1/\tau)}. \tag{1}
```

In particular the low-influence upper bound holds throughout a fixed
neighborhood of ordinary plurality for all sufficiently large electorates.
Indeed take $`B_0 Z=n^{-1/2}\sum_j Z_j`$, a coisometry applied to the votes.
The inner product of the plurality rule with this score in expectation
tends to $`m_*`$ by the central limit theorem and the bounded second
moment. If the rule changes by $`\epsilon`$ in mean $`\ell^1`$ distance,
the expected score changes by at most $`\sqrt{6\epsilon}`$ by
Cauchy–Schwarz. The nuclear norm dominates that expected score.
The comparison rule in the **deficit** of (1) is allowed to depend on
$`f`$. A diffuse reweighting of plurality can have the same limiting
stability as plurality.

## Gaussian transfer with first moments

Let $`L=\log(1/\tau)`$, $`\eta=K\log L/L`$ and $`\lambda=1-\eta`$,
where $`K`$ is a sufficiently large absolute constant. Take $`\tau_0`$
small enough that $`0<\eta<1/2`$. Expand $`f`$ in the product basis
and multiply degree $`d`$ by $`\lambda^d`$, obtaining a multilinear
polynomial $`Q`$. Its evaluation at $`Z`$ is the discrete noise
smoothing of $`f`$. Let $`W`$ be standard Gaussian in $`E^n`$.

We use [Isaksson–Mossel, arXiv 0903.3362v3, Theorem 3.6](https://arxiv.org/pdf/0903.3362v3)
as in their proof of Theorem 7.1. For a Lipschitz test with constant
$`A`$ on the four outputs the difference of expectations between
$`Q(Z)`$ and $`Q(W)`$ is $`O(A L^{-12})`$. Indeed the minimum input
atom is $`1/4`$, each variance is at most one, the degree tail above
$`d`$ has squared norm at most $`\lambda^{2d}`$, and the low-degree
influences are bounded by the full influences. The same estimate holds
with three additional linear scores of variance one and maximum block
influence at most $`\sqrt\tau`$, by using $`\sqrt\tau`$ throughout in
that theorem. Its error is bounded by a constant times
$`A\exp(-c_0\eta L)`$ with absolute $`c_0>0`$, so one choice of $`K`$
works in both applications.

To retain first moments use the Lipschitz test

```math
\Psi(x)=\|x\|_2^2-\mathrm{dist}(x,\Delta_4)^2
=\max_{y\in\Delta_4}(2x\cdot y-\|y\|_2^2).
```

The Lipschitz constant is at most two. The second moments of
$`Q(Z),Q(W)`$ coincide exactly by orthonormality, and $`Q(Z)`$ lies in
the simplex. Therefore the squared Gaussian $`L^2`$ error of projecting
$`Q(W)`$ to the simplex is $`O(L^{-12})`$. Its projected mean differs
from uniform by $`O(L^{-6})`$. Correct this by moving a fixed fraction of
each surplus component proportionally into the deficient components,
using the fractions given by their mean deficits. More explicitly, take
from each surplus component its mean surplus divided by its mean times
that component, and distribute the removed total at each point in
proportion to the mean deficits. This costs $`O(L^{-6})`$ in mean
$`\ell^1`$, hence $`O(L^{-3})`$ in $`L^2`$ norm. Denote the resulting
balanced Gaussian rule by $`g`$.

Write $`M_g=\mathbb E[g(W)W^*]`$. Projection onto the first chaos and
orthogonality degree by degree give

```math
\|M_g-\lambda M\|_{\mathrm{HS}}=O(L^{-3}),
\qquad S_\rho(g)=S_\rho(f)+O_\rho(\eta).
```

For stability, the Gaussian polynomial has precisely the discrete
smoothed stability since distinct multilinear monomials are orthogonal
and have noise multiplier $`\rho^d`$. Undoing the smoothing costs at
most $`\sup_d\rho^d(1-\lambda^{2d})=O_\rho(\eta)`$, and replacing the
polynomial by $`g`$ costs $`O(L^{-3})`$ by contraction.

## Orientation and distance

Choose a coisometry $`B_g:E^n\to E`$ maximizing
$`\langle B_g,M_g\rangle_{\mathrm{HS}}=\|M_g\|_*`$, extending a polar
factor if necessary. Let $`V`$ be the largest-coordinate rule on $`E`$.
Since the output dimension is three after centering,

```math
0\le m_*-\mathbb E\langle g(W),B_gW\rangle
=m_*-\|M_g\|_*\le\delta+O(\eta).
```

Splitting at a score gap $`r`$ gives a mean $`\ell^1`$ distance from
$`V(B_gW)`$ of at most $`O(r+(\delta+O(\eta))/r)`$ by the Gaussian
pairwise difference densities. Thus for sufficiently small $`\delta`$
and $`\tau_0`$ we are in the neighborhood of the Gaussian theorem.
Its proof, specifically the orientation in Section 2 and final estimate
in Section 3, bounds the deficit below by a positive constant times
the **squared distance to this very orientation**. Indeed the quantity
$`2M`$ there is exactly that mean distance.

The first moment of $`V(B_gW)`$ is $`(m_*/3) B_g`$, by symmetry and
its inner product with $`B_g`$. Its first moment differs from $`M_g`$
in Hilbert–Schmidt norm by at most the Gaussian $`L^2`$ distance of
the rules, which tends uniformly to zero as $`\delta,\tau_0\to0`$.
Thus $`M_g`$ and $`\lambda M`$ have all three singular values bounded
below by $`m_*/6`$, and $`\|B-B_g\|_{\mathrm{HS}}=O(L^{-3})`$.
For the latter estimate, for a matrix $`H=DB_H`$ with positive left
factor $`D\ge aI`$, its score loss against another coisometry $`U`$ is
$`\frac12\|D^{1/2}(B_H-U)\|_{\mathrm{HS}}^2`$. Add this identity in
both directions and use Cauchy–Schwarz.
Each voter block of $`M`$ has squared Hilbert–Schmidt norm at most
$`4\tau`$ by the influence hypothesis, so the corresponding block of
$`B`$ has squared norm $`O(\tau)`$.

We now compare the discrete and Gaussian distances at this orientation.
The difference between the winners of $`BW`$ and $`B_gW`$ has probability
$`O(L^{-1})`$ by splitting at Gaussian pair gaps $`L^{-1}`$ and using
the squared norm bound on the perturbation. To compare winners of
$`BZ`$ and $`BW`$ with the smoothed outputs, replace the winner map by
a Lipschitz map agreeing whenever all coordinate differences exceed
$`L^{-1}`$ in magnitude. For instance use
$`x\mapsto\mathrm{proj}_{\Delta_4}(Lx)`$, which is $`L`$-Lipschitz.
Use the joint invariance estimate above with the test
$`\|\mathrm{proj}_{\Delta_4}(Q)-\mathrm{proj}_{\Delta_4}(Lx)\|_1`$.
The probability of any absolute score difference at most $`t`$ is
$`O(t+L^{-1})`$ under either law, by using a linear ramp of width
$`L^{-1}`$ in the same estimate and the Gaussian bound. Consequently
the smoothed discrete distance and the Gaussian distance at $`B_g`$
differ by $`O(L^{-1})`$, including the balance correction.

Finally, conditional on the original votes, the $`\lambda`$-noisy
scores have mean $`\lambda BZ`$ and conditional variance $`O(\eta)`$
in every unit direction. Indeed the block inputs are bounded and the
sum of squared coefficients in each direction is one. For original
minimum absolute pair gap $`t>0`$ the probability of a winner change
is at most $`\min(1,O(\eta/t^2))`$. Integrating on the event
$`t\le\sqrt\eta`$ and on successive dyadic intervals above it, using the
preceding small-gap bound, gives $`O(\sqrt\eta)`$ including ties.
For a unique winner the distance to it from a probability vector $`p`$
is $`2(1-p_{\rm winner})`$. Thus self-adjointness of discrete smoothing
moves the noise to the winner in this formula, with error at most a
constant times the tie probability from the exceptional inputs. Undoing
the smoothing changes the mean distance by $`O(\sqrt\eta)`$.

The two distances therefore differ by $`O(\sqrt\eta)`$. The Gaussian
quadratic deficit, $`(a+b)^2\le2a^2+2b^2`$ and the stability comparison
now prove (1).

This argument uses the first-degree hypothesis essentially. It leaves
open whether a rule substantially below the indicated moment threshold
can beat the limiting plurality agreement.
