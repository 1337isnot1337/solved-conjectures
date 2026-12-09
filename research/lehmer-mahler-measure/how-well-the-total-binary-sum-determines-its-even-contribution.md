# How well the total binary sum determines its even contribution

At a prime $`p`$ let $`n=\lceil\log_2p\rceil`$, let $`x`$ have multiplicative order greater than $`\sqrt p`$, and use independent fair bits in the original word. Write $`U`$ and $`V`$ for the contributions of its even and odd positions, including the factor $`x`$ in the odd contribution. A decoder sees $`Z=U+V`$ and tries to guess $`U`$. Its optimum success probability is

```math
 \pi=\sum_z\max_u\Pr(U=u,V=z-u).
```

Let $`E=-\ln\Pr(Z=Z')`$ for an independent copy, and consider sequences with $`h=E/n\to0`$. The original-width inverse supplies a marked nontorsion algebraic unit $`\alpha`$ that controls every subset of positions at this same prime. For its minimal polynomial $`P`$, put

```math
 d=\deg P,\qquad H=\ln M(P),\qquad
 L=nH+\tfrac d2\ln(n/d),\qquad
 \Delta=d\ln d-\ln|\mathrm{disc}(P)|,\qquad \Delta_+=\max(0,\Delta).
```

If $`[\mathbb Q(\alpha):\mathbb Q(\alpha^2)]=1`$ and $`\Delta_+=o(L)`$, the success probability for this one word satisfies

```math
                    -\ln\pi=(1+o(1))E=(1+o(1))L.                         \tag{1}
```

For every fixed $`0<\delta<1`$, all but $`\exp[-\delta E+o(E)]`$ of the word probability is on totals compatible with more than $`\exp[(1-\delta)E]`$ different even contributions. If the relative degree is two, **every** individual total has at most $`\exp[o(E)]`$ compatible even contributions, without a discriminant hypothesis. These statements concern the actual prime at each member of the sequence. The existence of sequences with $`h\to0`$ is conditional on the failure of a Mahler measure gap. The statements use the one source furnished by the inverse, not a choice made separately for the lanes. [All-mask inverse and finite Gaussian estimate](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md)

## What the two lane probabilities cost

Let $`A(J)`$ be the negative log peak and $`E(J)`$ the negative log collision probability for a subset $`J`$ of the sites. We use the following two conclusions of the original-width inverse. Reduction preserves native equalities. Every single modular fiber on any mask contains at most $`\exp(n\eta_1)`$ native values, and its modular collision probability summed over equal-word pairs is at most $`\exp(n\eta_2)`$ times the native collision probability on the mask. Here one may take $`\eta_1=O((1+w)e^{-2w})`$ and $`\eta_2=-\ln(1-e^{-c e^{2w}})`$, with $`w\asymp1/h`$ and absolute constants. In particular $`n\eta_i=o(E)`$. The same inverse gives $`H\to0`$; also $`d/n\to0`$ because the first $`\min(n,d)`$ native powers are independent and the peak transfers. Consequently $`d=o(L)`$ and $`L\to\infty`$. [Projected points in one fiber and collision mass](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#the-prime-and-the-original-endpoint-probabilities)

For relative degree one, $`\beta=\alpha^2`$ has degree $`d`$ and log measure $`2H`$. The native even and odd lanes both consist of consecutive powers of $`\beta`$, up to an invertible scalar, of respective lengths $`m=\lceil n/2\rceil,\lfloor n/2\rfloor`$. For either length their native negative log peak and collision cost are each at least $`L-o(L)`$. In detail, use the reflected Gaussian at integer stride parameter $`t=\lfloor\min(m/d,1/(4H))\rfloor`$, which tends to infinity. For the peak use $`b=1`$, for collisions $`b=2`$. With $`D_a=\sum_{j\in\mathbb Z}e^{-j^2/(2a^2)}`$ and $`a^2=bt/4`$, the native lower bound is

```math
 \frac mt\ln\frac{D_a}{D_{a e^{-2tH}}}+d\ln D_{a e^{-2tH}}
 \ \ge\ 2mH+\tfrac d2\ln t-O(d)-O((m/t)e^{-ct}).                       \tag{2}
```

The rank equals $`d`$ because $`t\le m/d`$. Poisson summation and $`tH\le1/4`$ give the inequality. The last error is $`o(L)`$: $`m/t=O(d+mH)`$. Replacing $`\ln t`$ by $`\ln(n/d)`$ costs $`O(d)+O(d\ln^+(nH/d))=o(L)`$ after multiplication by $`d`$. For bounded $`nH/d`$ this follows from $`d=o(L)`$; if $`nH/d\to\infty`$ it follows from $`\ln s=o(s)`$. Thus each actual lane peak and each actual lane collision probability is at most $`\exp[-L+o(L+E)]`$. Applying the same argument to all $`n`$ sites at $`\alpha`$ with native log measure $`H`$ gives $`E\ge L-o(L+E)`$. [Exact finite rank at all relative power-field degrees](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

In particular, conditional on two original words agreeing in total, the probability $`q`$ that they agree on the even contribution as well is the product of the two lane collision probabilities divided by $`e^{-E}`$. Independence of the two sets of positions gives this identity exactly. Hence

```math
                 q\le\exp[E-2L+o(L+E)]                                  \tag{3}
```

in relative degree one, with no condition on $`\Delta`$. In particular exact recovery forces $`E\ge(2-o(1))L`$ in this case. The one-word decision in (1) additionally controls the conditional distribution at totals drawn with their ordinary endpoint probability.

## A typical set of totals and the optimal decoder

Let $`a_j\in\mathbb Z^d`$ be the power-basis column of $`\alpha^j`$ and $`G=\sum_{j<n}a_ja_j^{\mathsf T}`$. Since the first $`d`$ columns are the identity, $`G\ge I`$. Hadamard's inequality on the conjugate rows of the power matrix gives

```math
       (\det G)^{1/2}\le n^{d/2}e^{(n-1)H}/|\mathrm{disc}(P)|^{1/2}
                    \le e^{L+\Delta/2}.                                 \tag{4}
```

Adding an independent uniform vector on the centered unit cube to the native endpoint preserves its discrete Shannon entropy as differential entropy, since that cube tiles the coefficient lattice. Its resulting covariance is $`G/4+I/12\le G/3`$. The Gaussian maximum-entropy bound yields native Shannon entropy at most $`L+\Delta/2+O(d)`$. Reduction and the comparison of collision with Shannon entropy therefore give $`E\le L+\Delta/2+O(d)`$. [Power-basis determinant and entropy calculation](what-random-thinning-retains-at-one-slow-prime-multiplier.md)

The high-probability count needed for a decoder follows from the same determinant. For a native endpoint $`X`$, any unit-vector projection of $`G^{-1/2}(X-\mathbb EX)`$ has moment generating function at $`s`$ bounded by $`e^{s^2/8}`$, by multiplying the hyperbolic cosines of its fair summands. A Euclidean $`1/2`$-net of at most $`5^d`$ directions and a Chernoff bound give norm at most $`C\sqrt{d+L}`$ outside probability $`e^{-2L}`$, for an absolute $`C`$. Adding a centered unit cube to each lattice point inside this ellipsoid enlarges its radius in normalized coordinates by at most $`\sqrt d/2`$ because $`G\ge I`$. The cubes have disjoint interiors. Using the $`d`$-dimensional unit-ball volume bound $`(C'/\sqrt d)^d`$ and (4), the number of those lattice points is at most

```math
     \exp[L+\Delta/2+O(d\ln(2+L/d))]=\exp[L+\Delta/2+o(L)].
```

Their reductions form a set of possible actual totals with at least the same probability. A decoder can select only one ordered lane pair per such total. Every such pair has mass at most $`\exp[-2L+o(L+E)]`$ by independence and (2). Conversely it can always predict the unconditional modal even value. The power order $`\mathbb Z[\beta]`$ has finite index in $`\mathbb Z[\alpha]`$ in relative degree one, so its discriminant equals $`\mathrm{disc}(P)`$ times the squared index. The determinant and Shannon bound applied to the even lane at $`\beta`$ gives a negative log peak of at most $`L+\Delta_+/2+o(L)`$. Reduction only increases the modal mass. Together these arguments give, in relative degree one when $`\Delta_+=O(L)`$,

```math
 L-\Delta_+/2-o(L)\le -\ln\pi\le L+\Delta_+/2+o(L).                    \tag{5}
```

Indeed (4) then ensures $`E=O(L)`$, so all transfer errors are $`o(L)`$. If $`\Delta_+=o(L)`$, the lower bound on $`E`$ and (4) also give $`E=(1+o(1))L`$. For a total compatible with at most $`K`$ even values the best conditional guess succeeds with probability at least $`1/K`$. Thus the mass of all such totals is at most $`K\pi`$. This proves the asserted multiplicity conclusion of (1).

In relative degree two, $`1,\alpha`$ are independent over $`\mathbb Q(\alpha^2)`$, so the native total determines both native contributions. Each of the at most $`\exp(n\eta_1)`$ native totals in a modular fiber therefore gives just one pair of modular contributions. This establishes the uniform bound on every such fiber and $`-\ln\pi\le n\eta_1=o(E)`$. All little-oh bounds above are along the stated slow sequences; the constants in (5) may use the fixed bound on $`\Delta_+/L`$. The estimates leave open how often a moving source has a large positive discriminant deficit or a quadratic degree drop.
