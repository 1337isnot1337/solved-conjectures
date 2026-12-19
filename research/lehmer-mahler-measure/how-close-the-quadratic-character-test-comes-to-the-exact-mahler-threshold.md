# How close the quadratic character test comes to the exact Mahler threshold

Put $`u=(\ln2)/4`$ and let $`D_m(u)`$ be the dyadic prime-mean excess of quadratic residues among high-order multipliers with fewer than $`e^{um}`$ binary sums at width $`m`$. A positive value at a single width forces an actual nontorsion unit $`b`$ with

```math
                      M(b)<1.0905181.                                        \tag{1}
```

If there is no nontorsion unit with $`M(b)<2^{1/8}=1.0905077326\ldots`$, every polynomial contributing to any positive width has degree $`d<m/31500`$. The difference between the two measure cutoffs is less than $`0.0000104`$. On all Salem division lines the smaller cutoff is exact. [Signed prime mean](quadratic-residues-among-slow-binary-multipliers.md) · [Exact Salem threshold](the-sharp-signed-prime-threshold-on-all-salem-division-lines.md)

## The finite-width restriction

A positive contributor is a root $`z=b^2`$ with $`\mathbb Q(b)=\mathbb Q(z)`$, so $`H=\ln M(z)=2\ln M(b)`$ and $`d=\deg z=\deg b`$. For $`t=1,2,\ldots`$ put

```math
 \Theta(v)=\sum_{j\in\mathbb Z}e^{-vj^2},\qquad
 C_t(H)=\ln\Theta(e^{2tH}/t),\qquad A_t(H)=(C_t(0)-C_t(H))/t .
```

The finite reflected-Gaussian inequality for two fair binary words gives

```math
 u>\frac{\ln K_m(z)}{m}
       \ge A_t(H)+\min(d/m,1/t) C_t(H).                                    \tag{2}
```

Here the inverse collision probability is a lower bound for support size by Cauchy–Schwarz. This form of the inequality allows arbitrary degree drops under powers. The function $`A_t`$ is increasing and $`C_t`$ is decreasing. The theta transformation gives, for $`Y=\pi^2t e^{-2tH}`$,

```math
 A_t(H)=H+\frac{\ln\Theta(\pi^2t)-\ln\Theta(Y)}{t},\qquad
 0\le H-A_t(H)\le\frac{2e^{-Y}}{t(1-e^{-3Y})}.                            \tag{3}
```

The bound uses $`j^2\ge1+3(j-1)`$ for positive integers $`j`$. [Two-word native inequality (3), with its rank term](https://github.com/1337isnot1337/solved-conjectures/blob/2e2b2f7b6115b89260263207564c5e4388ceea84/research/lehmer-mahler-measure/what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

For a rational certificate let $`q=10905181/10^7`$, $`h=2\ln q`$ and $`\epsilon=19/10^6`$. Direct integer comparisons give $`q^8(1-4\epsilon)>2`$ and $`3(314159/100000)^2/q^{12}>10466/1000`$. Thus $`h-u>\epsilon`$ and $`Y>10.466`$ at $`t=3,H=h`$. The first 29 terms of the exponential at $`10.466`$ sum to more than $`35100`$. It follows that $`2/[3\cdot35100(1-35100^{-3})]<\epsilon`$, so $`A_3(h)>u`$. Equation (2) implies $`H<h`$, proving (1).

Suppose now $`H\ge u`$. By (3), $`u-A_3(u)<\epsilon`$ since the same lower bound for $`Y`$ holds at $`u<h`$. Also $`C_3(h)\ge\frac12\ln(3\pi/q^{12})>3/5`$. For the last comparison $`3(314159/100000)/q^{12}>333/100>e^{6/5}`$. The exponential is bounded by its first eleven terms and a geometric tail with ratio $`1/10`$ starting at degree eleven. Equation (2) now gives $`\min(d/m,1/3)<19/(600000)`$, and hence $`m>31500d`$.

## A restriction on the conjugates in the remaining interval

At $`u=(\ln2)/4`$, every contributor with $`H\ge u`$ has **at least five** conjugates outside the unit circle and **at least five** inside, with complex pairs counted twice. More precisely, the four largest positive logarithms of the conjugate moduli sum to strictly less than $`u`$, as do the four largest for the inverses. Thus a contributor in the interval must distribute at least $`H-u`$ of its logarithmic measure outside the four largest directions on each side. The statement applies to both $`z=b^2`$ and $`b`$, with the logarithmic bounds halved for $`b`$.

To see this, the even-stride argument in the Salem note extends to four positions. The inequality $`g(z)\le(\ln K_m(z))/m<u`$ implies $`g(z^4)\le4g(z)<\ln2`$. Take a finite binary collision at $`z^4`$. On the real space of expanding embeddings let $`A`$ be multiplication by the inverse conjugates of $`z`$ and $`v`$ the digit one in every embedding. The stride-four attractor $`F`$ with maps $`x\mapsto A^4x`$ and $`x\mapsto v+A^4x`$ has intersecting first pieces by the reversed collision. It contains a path from zero to $`v`$ by the binary coding criterion. The ordinary attractor contains the sum of $`F,AF,A^2F,A^3F`$.

Select the $`s\le4`$ largest expanding logarithms, using all available if there are fewer than four. Resolve ties so that the selection splits at most one complex-conjugate pair. Keep two real coordinates for each full complex pair and one for each real root. For a split pair keep a real projection of its complex coordinate. The projected vectors $`v,Av,\ldots,A^{s-1}v`$ are linearly independent for a suitable projection. Indeed the corresponding complex Vandermonde determinant is nonzero. Changing full pairs into real and imaginary rows preserves nonsingularity. For the possible last complex row, at least one of its real and imaginary parts then gives a nonzero real determinant. Summing the first $`s`$ images of the path gives positive $`s`$-dimensional projected volume by the same degree-one torus map as in the Salem note. The projected level-$`n`$ pieces lie in boxes of volume at most $`C_z e^{-nL}`$, where $`L`$ is the sum of the selected logarithms. The possible rotation in a split complex coordinate preserves the radius bound. Since there are at most $`K_n(z)`$ pieces, $`g(z)\ge L`$. Inversion preserves binary support sizes by reversing the digit positions. Applying the same argument to $`z^{-1}`$ proves the inward bound, and equality of the fields of $`b`$ and $`b^2`$ identifies their embeddings. [Binary coding criterion, Lemma 1.7](https://arxiv.org/pdf/1506.08714#page=3) · [Area and degree argument](the-sharp-signed-prime-threshold-on-all-salem-division-lines.md#bounding-the-reduced-rate-in-one-complex-embedding)

## The dependence on the rate

The same argument works for the signed count using $`\#\{y:y^\ell=x\}-1`$ at any prime exponent $`\ell`$. Write $`z=b^\ell`$ with $`\mathbb Q(b)=\mathbb Q(z)`$, so $`H=\ell\ln M(b)`$. As $`u\downarrow0`$, any positive contributor with $`H\ge u`$ must obey

```math
 0\le H-u\ll u\exp[-\pi^2/(2\mathrm e u)],\qquad
 \frac{m}{d}\gg \frac{\ln(1/u)}{u}\exp[\pi^2/(2\mathrm e u)].              \tag{4}
```

For the first bound solve (3) at the trial point $`h=u+C u\exp[-\pi^2/(2\mathrm e u)]`$ with a sufficiently large absolute constant $`C`$. At $`t`$ the nearest positive integer to $`1/(2u)`$, the function $`x e^{-2ux}`$ is stationary at $`1/(2u)`$. Thus $`\pi^2 t e^{-2th}=\pi^2/(2\mathrm e u)+O(u)+O_C(e^{-\pi^2/(2\mathrm e u)}/u)`$. The error tends to zero at fixed $`C`$. Equations (2)–(3) and monotonicity exclude $`H\ge h`$. At the same $`t`$, Poisson summation gives $`C_t(H)\ge\frac12\ln(\pi t)-tH\gg\ln(1/u)`$. The rank term in (2) is at most $`u-A_t(u)\ll u\exp[-\pi^2/(2\mathrm e u)]`$. It therefore selects $`d/m`$ for sufficiently small $`u`$ and proves the width bound in (4). These bounds localize the possible positive contribution when all measures are at or above the proposed cutoff. They leave its existence open.
