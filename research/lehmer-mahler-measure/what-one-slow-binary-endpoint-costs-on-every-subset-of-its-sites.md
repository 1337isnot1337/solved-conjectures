# What one slow binary endpoint costs on every subset of its sites

Fix $`C,\kappa>0`$. At a prime $`p`$ take $`n=\lceil C\ln p\rceil`$ and a mark $`x`$ of multiplicative order at least $`\kappa n`$. For a set $`J`$ of the first $`n`$ positions, use independent fair bits on $`J`$ and let $`E_1(J)`$ be minus the log of the largest endpoint probability and $`E_2(J)`$ minus the log of the probability that two such words agree. The subscript counts the number of words in the test. Put $`u=E_1([0,n))/n`$, $`v=E_2([0,n))/n`$, so $`u\le v\le2u`$.

At every sufficiently large prime where $`u`$ is sufficiently small there is a **single** marked nontorsion algebraic unit $`\alpha`$ accounting for every mask. Write $`H=\ln M(\alpha)`$ and $`d=[\mathbb Q(\alpha):\mathbb Q]`$. In particular, as $`v\to0`$,

```math
 H\le v+O_{C,\kappa}\!\left(v\exp\!\left[-\frac{\pi^2}{2\mathrm e v}\right]\right),
 \qquad H\le u+O_{C,\kappa}(e^{-c_C/u}).                              \tag{1}
```

There is a positive degree term in the same inequalities before solving for $`H`$. For instance, with absolute $`c>0`$ and $`v`$ sufficiently small,

```math
 v\ge H+\tfrac12\min(d/n,H)\ln(c/H)
       -O_{C,\kappa}\!\left(H e^{-\pi^2/(2\mathrm e H)}
                  +\exp[-c\exp(c_C/u)]\right).                          \tag{2}
```

Thus a near equality between the collision exponent and the measure constrains the degree too. If $`H\ge v/2`$ and $`|v-H|=o(v)`$ along a sequence, then $`d/n=o(v/\ln(1/v))`$. These estimates apply to the original word at that prime, with the mark and the number field allowed to vary.

## A finite bound retaining the rank in each arithmetic progression

First work over any nontorsion algebraic unit $`\alpha`$, using its ordinary characteristic-zero endpoints. Fix an arbitrary finite mask $`J`$ of nonnegative exponents, with $`m=|J|`$. Choose any positive integer $`r`$. There is an integer $`k=re`$ such that $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$. To see this, start with $`k_0=r`$ and iterate $`k_{i+1}=r[\mathbb Q(\alpha):\mathbb Q(\alpha^{k_i})]`$. Each term divides the next by nesting of the power fields, and all terms are at most $`rd`$. Put $`\beta=\alpha^k`$. Counting conjugates with multiplicity gives $`\ln M(\beta)=rH`$. For $`0\le a<k`$ let $`s_a`$ be the rational rank of the powers $`\beta^j`$ with $`a+kj\in J`$, and set $`R=\sum_a s_a/r`$. For a consecutive initial mask of length $`n`$, the progression lengths differ by at most one, and $`s_a`$ is their minimum with $`d/e`$. Consequently $`R=\min(d,n/r)`$. [Power-field decomposition](the-entropy-of-slow-modes-at-reductions-of-an-algebraic-unit.md#a-relative-error-bound-independent-of-the-degree)

Write $`D_s=\sum_{j\in\mathbb Z}e^{-j^2/(2s^2)}`$. For $`b=1,2`$ set $`\sigma^2=br/4`$. At the native endpoints the following holds with no limiting operation:

```math
 E_b^{\alpha}(J)\ \ge\ \frac mr\ln\frac{D_\sigma}{D_{\sigma e^{-rH}}}
                         +R\ln D_{\sigma e^{-rH}}.                       \tag{3}
```

On the character torus of $`\mathbb Z[\alpha]`$, Fourier inversion bounds the peak by the integral of the product of $`|\cos(\pi y_i)|`$ at the observed phases. For collisions the integral with the squares is exact. Group the progressions $`a=le+j`$ together for $`0\le j<e`$ and apply Hölder to the $`r`$ groups. In one group the $`e`$ progression characters are independent Haar characters of $`\mathbb Z[\beta]`$: their additive lattices form a direct sum because the first $`e`$ powers of $`\alpha`$ are independent over $`\mathbb Q(\beta)`$. Restriction of a Haar character to their sum is Haar.

On one progression $`|\cos(\pi y)|^{br}\le\exp[-br\pi^2\|y\|_{\mathbb R/\mathbb Z}^2/2]`$ by integrating $`\tan t\ge t`$ on $`[0,\pi/2)`$. The last expression is at most the characteristic function of the centered discrete Gaussian of variance parameter $`\sigma^2`$, by pairing opposite terms in its Poisson sum. The integral of the resulting product is the probability of a zero native Gaussian-digit sum. For a progression with $`l`$ occupied sites its integral relation lattice has rank $`l-s_a`$. Its unnormalized Gaussian mass is at most $`D_{\sigma/M(\beta)}^{l-s_a}`$. Indeed every relation polynomial is the minimal polynomial of $`\beta`$ times an integral cofactor. Choose a cofactor basis in echelon form on the first nonzero coefficient. Reflect the inside roots of the minimal polynomial so it has constant coefficient of modulus $`M(\beta)`$ and the same modulus on the circle. Parseval preserves the coefficient two-norm. Retain the pivot coordinates of the new product and sum the basis coordinates from last to first. Each pivot spacing is at least $`M(\beta)`$, and a shifted one-dimensional Gaussian sum is largest at zero. This works for arbitrary gaps in the mask. Divide by $`D_\sigma^l`$, take the product over progressions to the power $`1/r`$ and take negative logs. This gives (3). [Reflected Gaussian calculation](what-an-almost-invariant-vector-costs-in-degree-and-mahler-measure.md#a-gaussian-digit-test-retaining-both-degree-and-measure)

## The prime and the original endpoint probabilities

Take the unit from the observed-atom lift with $`w=(\ln2)(\ln p)/(8nu)`$. It satisfies $`H\ll_{C,\kappa}u`$ and a cyclotomic factor is excluded at the stated orders. At the plateau of that lift every integral polynomial in the chosen low subspace is a multiple of the marked polynomial. Pad a mask with zeros and use the same orthogonal projection off that subspace. The projected modular evaluation kernel on the mask is a sublattice of the full projected kernel. Its rank is at most $`m`$ and every rank-$`j`$ sublattice has determinant at least $`e^{wj}`$ by the full kernel bound. [Observed-atom lift and projected lattice count](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

For the peak, the binary words in any one modular fiber have at most $`\exp(mK(1+w)e^{-2w})`$ distinct projected points with an absolute $`K`$. This follows by counting them in a translate of the projected lattice inside a ball of radius $`\sqrt m/2`$. Each projected point determines the native endpoint. For collisions use the centered difference $`U`$ of two independent binary words after orthogonal projection. Its mass at any projected vector $`z`$ is at most $`e^{-\|z\|^2/2}\Pr(U=0)`$. Summing over the projected evaluation lattice and using its determinant bounds gives a ratio of modular to native collision probability at most $`(1-e^{-e^{2w}/(4\pi\mathrm e)})^{-m}`$. The zero projection always implies a native collision. [Gaussian domination for the difference of two fair words](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#bounding-each-projected-atom-relative-to-the-zero-atom)

It follows that (3) holds at the prime with subtractions of $`mK(1+w)e^{-2w}`$ for $`b=1`$ and $`-m\ln(1-e^{-e^{2w}/(4\pi\mathrm e)})`$ for $`b=2`$ from its right side. The same $`\alpha`$ works for every choice of $`r`$ and $`J`$. In particular this is a lower bound on distinct modular subset sums, since the logarithm of their number bounds both endpoint exponents from above.

For small $`H`$ choose $`r`$ nearest to $`1/(2H)`$. Poisson summation gives $`D_s=\sqrt{2\pi}s(1+2\sum_{j\ge1}e^{-2\pi^2s^2j^2})`$. Hence the first term of (3), divided by $`m`$, is at least

```math
 H-O\!\left(H\exp[-b\pi^2/(4\mathrm e H)]\right).
```

Indeed $`rH=1/2+O(H)`$ and $`rH e^{-2rH}=1/(2\mathrm e)+O(H^2)`$ by stationarity at its maximum. Also $`\ln D_{\sigma e^{-rH}}\ge\tfrac12\ln(c/H)`$ with absolute $`c>0`$. For the full word $`R/n=\min(d/n,1/r)\ge\min(d/n,H)`$ for small $`H`$. These estimates and the two projection errors give (2) and its peak analogue. To invert the collision inequality first use $`H=O(v)`$ and $`u\le v`$ to get $`H\le v+O(e^{-c'/v})`$ with some $`c'>0`$. If $`H>v`$ this implies $`1/H=1/v+o(1)`$, which retains the displayed exponent in (1) on substituting again. For the peak the projection error is $`O_C(e^{-c_C/u})`$. The argument leaves open whether a nontorsion unit in (1) can have arbitrarily small positive $`H`$.

## First returns at the same algebraic unit

For a fixed nontorsion unit $`\alpha`$ let $`u_j`$ be the probability that two independent binary walks from zero meet at time $`j`$, and let $`f_j`$ be the probability that this is their first positive meeting. Write $`h=\lim_j-j^{-1}\ln u_j`$ and $`h_F=\lim_j-j^{-1}\ln f_j`$. For all sufficiently small positive $`H`$, put $`A=H\exp[-\pi^2/(2\mathrm e H)]`$. With absolute constants we have

```math
 0\le h_F-h\ll A\,\frac{\ln(2d)+1/H}{d\ln(1/H)}=o(A)
                       \qquad(H\to0).                                   \tag{4}
```

In particular $`h_F\le H+o(A)`$ at the original unit. The upper bound $`h\le H`$ follows by Cauchy–Schwarz from the count $`O_\alpha((1+j)^d e^{jH})`$ of possible endpoints in the archimedean conjugate box.

We recall the renewal input. A signed return at $`\alpha^2`$ exists when $`2H<\ln2`$, by the same endpoint count there. Interleaving a strict return with zeros and joining two copies with one or two overlapping digits gives consecutive attainable lengths. The one-site splice $`f_{a+b-1}\ge4f_af_b`$ for $`a,b\ge2`$ then gives existence of $`h_F`$ by supermultiplicativity on a cofinite set of adjusted lengths, and $`4f_j\le e^{-(j-1)h_F}`$ for $`j\ge2`$. Since $`f_j\le u_j`$, we have $`\Delta=h_F-h\ge0`$. If $`\Delta>0`$, the first-return generating series converges beyond $`e^h`$ and satisfies $`\sum_{j\ge1}f_j e^{hj}=1`$. Indeed renewal gives a sum less than one below $`e^h`$, and a sum strictly less than one there would allow the ordinary return series to converge beyond its radius $`e^h`$. [First-return splices and renewal](how-many-states-recognize-a-binary-collision-in-a-given-order.md)

Apply the native collision bound (3) at each length $`j`$ with $`r`$ nearest to $`1/(2H)`$. The same theta estimate as in (2), now without the prime projection error, yields for absolute $`c,C>0`$

```math
 f_j e^{hj}\le u_j e^{hj}
       \le \exp\!\left[CjA-c\min(d,jH)\ln(1/H)\right].                  \tag{5}
```

Set $`B=d\ln(1/H)`$ and $`\theta=(\ln2)/2`$. A nonsingleton first return uses a nonzero signed polynomial, so its length exceeds $`d`$. For $`j\ge d`$ the first $`d`$ bits are independent as power-basis coordinates. Independent convolution therefore bounds the largest endpoint probability, and hence $`u_j`$, by $`2^{-d}`$. The normalized mass of nonsingleton first returns with $`j<\theta d/H`$ is at most $`O((d/H)e^{-d(\ln2)/2})`$.

Let $`T=\lfloor c_1 B/A\rfloor`$ for a sufficiently small absolute $`c_1>0`$. Throughout $`\theta d/H\le j\le T`$, (5) bounds the total normalized mass by $`T e^{-c_2 B}`$ with $`c_2>0`$ absolute. Both mass bounds tend to zero: Dobrowolski's inequality implies $`dH^2\to\infty`$ as $`H\to0`$, and $`\ln(2T)\ll\ln(2d)+1/H=o(B)`$. [Dobrowolski's degree and measure bound](https://doi.org/10.4064/aa-34-4-391-401)

For $`\Delta>0`$ the singleton contributes $`e^h/2=1/2+o(1)`$, so a fixed positive normalized mass lies beyond $`T`$. Summing the splice bound there gives $`1\ll e^h e^{-\Delta T}/(1-e^{-\Delta})`$. This forces $`\Delta\ll\ln(2T)/T`$: for $`\Delta\ge 2\ln(2T)/T`$ the right side tends to zero. Substitution of $`T`$ proves (4), with the case $`\Delta=0`$ immediate.
