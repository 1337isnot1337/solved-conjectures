# A continuous model that survives the signed packing estimates

This tests the limit argument for [Erdős 41](https://www.erdosproblems.com/41). It is a barrier to a proof using those estimates alone. The model is a measure on the real half-line. It gives no integer counterexample.

The [finite concentration proof](SCALES.md) passes a noncancelling signed count to an integral. For order three, the same count gives a useful further constraint on a profile. For an interval of length $`d`$, at scale $`N`$ at most $`2(dN+1)`$ noncancelling ordered triples have normalized output $`x+y-z`$ there, and the cancelling ones have normalized mass $`O(N^{-1/3})`$. Thus the limiting mixed convolution is bounded by twice Lebesgue measure. Positive sums have the analogous bound with six in place of two.

Here is a singular, locally finite, nonzero measure $`\lambda`$ on $`(0,\infty)`$ such that

1. $`\lambda((0,R])\asymp R^{1/3}`$ for **every** $`R\gt0`$.
2. Every signed three-fold convolution on the whole line has a bounded density. Multiplying the measure by a sufficiently small fixed constant makes all the density bounds at most two.
3. For each choice of signs and every $`R\gt0`$,

```math
 \iiint_{(0,R]^3}
 \frac{\max(x,y,z)}{|\pm x\pm y\pm z|}\,
 d\lambda(x)d\lambda(y)d\lambda(z)
 \ \ll\ R .
```

The normalized dyadic restrictions are periodic, so a uniformly random phase supplies a stationary law of the kind considered in [the preceding note](SCALES.md). The same proof of the two-thirds energy estimate there applies. Consequently these restrictions, even taken together, cannot exclude a positive lower density in the continuous model.

## A shell with gaps and Fourier decay

Put $`q=2^{24}`$. In a base-$`q`$ tree, at every node independently retain a uniformly random translate modulo $`q`$ of the multiples of 64 in $`\{0,\ldots,q-1\}`$. Give the retained children equal mass. Each digit has inclusion probability $`1/64`$ and exactly $`2^{18}`$ children remain. This is [Shmerkin, *Salem sets with no arithmetic progressions*, Section 2.1, Theorem 2.1](https://arxiv.org/pdf/1510.07596#page=5), with constant bases and branching numbers. The logarithmic ratio of branching to base is $`3/4`$, and the successive-base condition is $`1/n\to0`$. Choose $`1/3\lt\alpha\lt3/8`$ and apply the theorem with exponent $`2\alpha`$. There is a realization whose probability $`\rho`$ has

```math
 |\widehat\rho(k)|\ll (1+|k|)^{-\alpha}
 \quad(k\in\mathbb Z).
```

The measure is atomless, since every level-$`n`$ cylinder has mass at most $`2^{-18n}`$. It is singular since the level covers have lengths $`64^{-n}`$ in total.

For real frequencies, first weight by a nonnegative smooth function $`w`$ supported compactly in $`(0,1)`$ with positive integral against $`\rho`$, then renormalize. For $`\xi=k+\theta`$ with $`|\theta|\le1/2`$, the periodic extension of $`w(x)e^{-2\pi i\theta x}`$ has rapidly decreasing Fourier coefficients uniformly in $`\theta`$, by integration by parts. Convolving these coefficients with the integer bound gives the same decay at $`\xi`$. Map the weighted probability by $`x\mapsto1+x/8`$, obtaining $`\sigma`$ on $`[1,9/8]`$ with

```math
 |\widehat\sigma(\xi)|\ll(1+|\xi|)^{-\alpha}
 \quad(\xi\in\mathbb R).
```

If two distinct support points first differ in digit $`n`$ before this affine map, their digits differ by at least 64. The remaining tail can cancel at most one unit of that place. Their distance after mapping lies in

```math
 \left[\frac{63}{8}q^{-n},\,\frac18 q^{1-n}\right].
```

In particular, relative to **any** integral power of $`q`$, a difference in this shell is either at most one eighth of that power in absolute value or at least $`63/8`$ times that power.

## Combine all scales

Write $`D_a`$ for pushforward by multiplication by $`a`$. Define

```math
 \sigma_j=q^{j/3}D_{q^j}\sigma,\qquad
 \lambda=\sum_{j\in\mathbb Z}\sigma_j.
```

Summing geometric masses proves property 1. Countably many null carriers give singularity, and $`\lambda(qE)=q^{1/3}\lambda(E)`$. Thus the measures $`2^{-j/3}D_{2^{-j}}(\lambda|_{(0,2^j]})`$ have period 24 in $`j`$.

Fix three shell indices $`J\ge K\ge I`$ and arbitrary signs. Every output $`t`$ satisfies

```math
 \tfrac12 q^I\le |t|\le4q^J .
 \qquad (1)
```

A unique largest shell dominates the other two. For three equal indices the odd number of summands and the interval $`[1,9/8]`$ give the claim. For $`J=K\gt I`$ only opposite signs on the two large terms require attention. By the digit gap, their difference is at most $`q^I/8`$ or at least $`63q^I/8`$ in absolute value. Either leaves the stated separation after adding the last term.

Take $`0\lt\eta\lt\alpha-1/3`$. The signed convolution for these three shells has sup norm

```math
 \ll q^{-\eta(J-I)} .
 \qquad (2)
```

Indeed, by Fourier inversion bound it by the integral of the absolute product of transforms. Substitute $`u=q^K\xi`$. On the largest and smallest factors use $`(1+v)^{-\alpha}\le v^{-\beta}`$ for $`v\gt0`$, with $`\beta=1/3+\eta`$ and $`1/3-\eta`$ respectively. This gives

```math
 q^{(J+I-2K)/3}
 q^{-(J-K)(1/3+\eta)-(I-K)(1/3-\eta)}
 \int_{\mathbb R} |u|^{-2/3}(1+|u|)^{-\alpha}\,du
 \ \ll\ q^{-\eta(J-I)} .
```

The integral converges at both ends. All constants are uniform in the signs.

For fixed $`t\ne0`$ and spread $`m=J-I`$, (1) allows $`O(m+1)`$ choices of $`J`$, then at most $`m+1`$ choices of $`K`$. Sum (2) over the indices and the at most six permutations. This proves property 2 by Tonelli's theorem. No triple contributes an atom at zero.

Finally the contribution to property 3 from one such triple of shells is at most

```math
 C q^J q^{-\eta m}\int_{q^I/2}^{4q^J}\frac{dt}{t}
 \ \ll\ q^J (1+m) q^{-\eta m}.
```

Restriction to $`(0,R]`$ only reduces the positive integral. Sum over the middle index, all $`m\ge0`$, and then all $`J`$ with $`q^J\le R`$, obtaining $`O(R)`$.

The combinatorial problem still requires that different integer multisets have distinct sums. The construction shows why retaining only the indicated convolution inequalities loses information about that requirement.
