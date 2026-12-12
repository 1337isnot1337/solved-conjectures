# Differences of Weinstein kernels

[Finite-exception theorem](bounded.md) · [Neighboring Milin sums](neighbors.md)

Use the [kernel notation](kernel.md) with $`L=m`$ and set

```math
 H_{j,k}=\Lambda_{j-1,k}(y^2),\qquad
 p=1-y^2,\qquad D_k=\rho^k/c,\qquad 0\lt y\le1.
```

Include $`k=0`$ for the constant Fourier coefficient when needed.
Write $`j=m+O(1)`$ and let $`m\to\infty`$.
We use the following estimates on
$`H_{j+h,k}-H_{j,k}`$ for $`h=1,2`$. Only $`1\le k\le m+O(1)`$
need be considered.

1. The difference is $`o(D_k)`$ if $`mp\to\infty`$.
2. For $`0\lt\eta\le mp\le A`$ with $`\eta,A`$ fixed, the difference
   is $`o(1)`$ if $`|k-m|\to\infty`$.
   For $`h=2`$ this holds on all of $`0\le mp\le A`$.
3. For $`h=2`$, $`mp\le A`$ and $`j-1-k`$ odd,
   the difference is $`O(mp)`$. In particular it is $`O(m^{-1})`$
   times $`m^2p`$.

All of these are sequential estimates, uniform in the sense that
they hold along every sequence satisfying the indicated restrictions.

There are three more estimates when $`mp\to0`$.

```math
 \begin{aligned}
 H_{m+1,k\pm1}&=H_{m,k}+o(1) &&(1\le k\le m-1),
 \\ H_{m,k}+H_{m,k+1}&=1+o(1) &&(0\le k\le m-1),
 \\ H_{m,k}&=1/2+o(1) &&(1\le k\le m/2,\ m^2p\to\infty).
 \end{aligned}
 \tag{1}
```

## Proof of the difference estimates

Write $`\phi=2\arcsin(y\sin(\theta/2))`$ for $`0\le\theta\le\pi`$.
Thus $`\cos\phi=1-y^2+y^2\cos\theta`$. The two differences are the
cosine coefficients, with normalization $`1/\pi`$ on this interval,
of

```math
 \frac{\cos((j+1/2)\phi)}{\cos(\phi/2)},\qquad
 2\cos((j+1)\phi)
 \tag{2}
```

respectively. For the third estimate the second expression is
$`2T_{j+1}(\cos\phi)`$, using a Chebyshev polynomial of the first
kind here. At $`p=0`$ only frequency $`j+1`$ occurs. Its derivative
in $`p`$ is $`2(j+1)(1-\cos\theta)U_j(\cos\phi)`$.
For $`y\ge1/2`$ all its coefficients are $`O(m)`$ by
[Zhang (3.19), including frequency zero](https://arxiv.org/pdf/2612.08910#page=14).
Integration proves estimate 3.

First dispose of sequences with $`y\to0`$ in estimate 1. If
$`my\ge1`$ and $`k\le6my`$, (2) is bounded and $`D_k\gtrsim1/y`$.
For $`my\ge1`$ and $`k\gt6my`$ take the Laurent coefficient on
$`|z|=e`$, as in [kernel estimate (4)](kernel.md#uniform-comparison).
For $`my\lt1`$ take instead $`|z|=(2/(my))^2`$.
In both cases the Chebyshev argument
$`X=1-y^2+y^2(z+z^{-1})/2`$ tends uniformly to one.
Write $`X=(v+v^{-1})/2`$, $`|v|\ge1`$. In place of the factor $`N`$
in that estimate one now has an absolute constant, since the two
polynomials in (2) are
$`(v^{j+1}+v^{-j})/(1+v)`$ and $`v^{j+1}+v^{-j-1}`$.
The bounds are therefore $`O(e^{-k/2})`$ and
$`O((my/2)^{2k})`$, respectively. The first is $`o(D_k)`$
by $`\rho^k\ge e^{-k/40}`$ and $`c\to0`$. The second is $`o(D_k)`$
by $`\rho\ge(my/2)^2`$ and $`c=O(1/m)`$.

It remains to treat $`y`$ bounded away from zero, so $`D_k\asymp1`$,
with constants allowed to depend on that lower bound. We have

```math
 \phi'=\frac{y\cos(\theta/2)}{\cos(\phi/2)},\qquad
 \phi''=-\frac{yp\sin(\theta/2)}{2\cos^3(\phi/2)}.
 \tag{3}
```

When $`mp\to\infty`$, omit an initial interval of length $`b\lt1`$
at a cost $`O(b)`$. In the rest of the integral use intervals where
$`x=\pi-\theta`$ runs from $`X`$ to $`2X`$, ending with
$`0\le x\le\sqrt p`$ and truncating intervals as needed.
Here $`X`$ ranges dyadically down to $`\sqrt p`$ and we take
$`X=\sqrt p`$ on the last interval. Then $`\cos(\phi/2)\asymp X`$.
Each phase $`(j+O(1))\phi\pm k\theta`$ has second derivative
of magnitude at least $`c_b mp/X^3`$. The amplitudes have size
and total variation $`O(1/X)`$. The second derivative bound
for oscillatory integrals gives a contribution
$`O_b(\sqrt{X/(mp)})`$. For completeness, if the magnitude of
a second derivative is bounded below by $`B\gt0`$, the set where
the first derivative has magnitude below $`\sqrt B`$ has length
at most $`2/\sqrt B`$. Integration by parts on the two remaining
pieces costs $`O(1/\sqrt B)`$ for amplitude one by monotonicity.
Partial integration inserts a factor bounded by the amplitude
supremum plus its variation. The dyadic estimates are summable.
Taking $`b`$ arbitrarily small proves estimate 1.

For estimate 2 restrict first to $`0\le\theta\le\pi-b`$.
There $`j|\phi'-1|=O_b(A)`$ by (3).
If $`|k-m|\to\infty`$, the monotone phase derivatives tend to
infinity in absolute value uniformly. Integration by parts gives
$`o_b(1)`$. For the second expression in (2) the remaining interval
has cost $`O(b)`$. For the first, sum the preceding dyadic estimate
on $`x\le b`$, now with $`\sin(\theta/2)`$ bounded below uniformly.
The cost is $`O(\sqrt{b/\eta})`$ for large $`m`$. This proves 2.

## Proof of the small-time estimates

For $`mp\to0`$, on each compact subinterval of $`(0,\pi)`$
we have $`m(\phi-\theta)=o(1)`$.
The function

```math
 U_m(\cos\phi)-e^{i\theta}U_{m-1}(\cos\phi)
 =\cos(m\phi)+(p(1-\cos\theta)-i\sin\theta)U_{m-1}(\cos\phi)
```

differs from $`e^{-im\theta}`$ by $`o(1)`$ in $`L^1`$ on the full
circle. Indeed $`p|U_{m-1}|\le mp`$ and
$`|\sin\theta/\sin\phi|\le1/y`$. Use the complex conjugate identity
for the other shift. Comparing Fourier coefficients of indices
$`k+1`$ and $`k-1`$, respectively, gives the first line of (1).

For the second line,
$`(1+e^{-i\theta})(U_{m-1}(\cos\phi)-U_{m-1}(\cos\theta))`$
has $`L^1`$ norm $`o(1)`$. The factor controls the endpoint at
$`\pi`$, and on $`[0,1]`$ we have
$`|\phi-\theta|\lesssim p\theta`$ and
$`|\sin\phi/\sin\theta-1|\lesssim p`$, so the difference there
is $`O(mp+p)`$. The same estimates hold by reflection.
At $`p=0`$ the two consecutive coefficients sum to one in the
indicated range.

For the last line it suffices, by the first two lines, to prove
$`H_{m+1,k}-H_{m,k}=o(1)`$ for $`k\le m/2`$ when $`m^2p\to\infty`$.
On $`x=\pi-\theta\le10\sqrt p`$ the second derivative argument
above, using (3), gives $`O((m\sqrt p)^{-1/2})`$.
On the remaining interval $`\phi'\ge3/4`$ for small $`p`$ by (3),
so the phase derivatives have magnitude at least $`m/4`$.
The first amplitude in (2) has size and variation $`O(1/\sqrt p)`$.
Integration by parts gives $`O(1/(m\sqrt p))`$. Both estimates tend
to zero, as required.
