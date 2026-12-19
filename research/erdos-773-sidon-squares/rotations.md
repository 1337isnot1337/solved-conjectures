# Counting square-sum collisions by averaging rational rotations

We prove [bound (3) for long runs](runs.md). Here $`1\le q\le N`$, $`N^\varepsilon\le L\le N`$, and $`\alpha N`$ roots in $`[1,N]`$ lie in selected step-$`q`$ runs of length at least $`L`$. The other roots are ignored. Assume $`\alpha\ge L^{-1/2+\delta}`$ with $`0\lt\delta\lt1/2`$. In particular $`q(L-1)\le N-1`$. We show that at least

```math
 c_{\varepsilon,\delta}\,\alpha^4 N^2\log L
```

four-element sets of these roots give two pairs with the same sum of squares. All implicit constants may depend on $`\varepsilon,\delta`$.

The idea is to sum correlations of a set of root pairs with its rotations. We average the set first and then square its norm. Two issues arise.

- Products of rotations have many factorizations. We put half weight on each of the two Gaussian primes above an eligible rational prime, with an additional inverse norm factor. After squaring, the combined coefficient fits the lattice count for **one** rotation.
- Avoiding every prime in $`q`$ could cost an unbounded factor. At the small split primes in $`q`$ we allow integral shifts in the two valuations, one up and one down. Cauchy–Schwarz on norm residues and the Fourier bias of squares recover the loss.

## 1. A set with room for rounding

We identify the plane with the complex numbers. All local copies of the plane use two coordinates as well. Put

```math
 X=\mathbb R^2\times\prod_{p\mid q}\mathbb Q_p^2 .
```

Use Lebesgue measure and additive Haar measures with $`\mathbb Z_p^2`$ of measure one. Write $`v_p(p)=1`$ for the valuation. A rational matrix acts on every factor. In particular rotations with rational entries preserve product measure. We use the usual [local change of variables](https://rcluckers.perso.math.cnrs.fr/prints/Popa.pdf), with factor $`|\det|_p`$ at $`p`$.

For each residue $`r\bmod q`$, form a set $`I_r`$ of real numbers. Each selected run $`a,a+q,\ldots,a+(l-1)q`$ in class $`r`$ contributes the middle half of

```math
 \left[(a-q/2)/N,\ (a+(l-1/2)q)/N\right].
```

The intervals retained have length at least $`b=qL/(2N)`$ and lie in $`[0,1]`$ for large $`L`$. Their mean total length over the residues is $`\alpha/2`$. Define $`F`$ on $`X`$ as the indicator of the following conditions.

- All local coordinates are integral. Their first and second residues modulo the prime powers in $`q`$ give $`r,s\bmod q`$ by the Chinese remainder theorem.
- The real coordinates $`x,y`$ lie in $`I_r,I_s`$ respectively, with $`y-x\ge b/8`$.

Then $`\|F\|_2^2\le\alpha^2/4`$. The gap makes both pairs strictly increasing even after rounding.

For any squarefree $`P\mid q`$, let $`\nu`$ be the law of $`r^2\bmod P`$ when $`r\bmod q`$ is sampled with probability proportional to the length of $`I_r`$. Define $`\mu(t)`$ as the integral of $`F`$ on the part with local squared norm $`t\bmod P`$. We have

```math
 \mu(t)\ge c\alpha^2(\nu*\nu)(t).
 \tag{1}
```

Indeed on any two contributing intervals, the excluded strip $`|y-x|\lt b/8`$ removes at most a quarter of the rectangle, by fixing $`x`$. After summation at a fixed norm residue, exchange of coordinates gives equal mass to the two remaining orders. Here convolution adds two independent residues.

## 2. Rotations and their integer lifts

Fix for each split prime $`p\equiv1\bmod4`$ a Gaussian prime $`\pi_p`$ above it, so $`p=\pi_p\overline{\pi_p}`$. For a finitely supported integer vector $`e`$ on split primes define

```math
 z(e)=\prod_{e_p>0}\pi_p^{e_p}\prod_{e_p\lt0}\overline{\pi_p}^{-e_p},
 \qquad T_e(w)=\frac{z(e)}{\overline{z(e)}}w .
```

We use the rational two-by-two matrix of this multiplication on $`X`$. Unique factorization in $`\mathbb Z[i]`$ gives $`(z,\bar z)=1`$, and $`T_eT_f=T_{e+f}`$ with all the $`T_e`$ distinct. Put

```math
 m=|z|^2=\prod_p p^{|e_p|},\qquad
 m_0=\prod_{p\nmid q}p^{|e_p|},\qquad
 C(e)=\int_X F(w)F(T_e w)\,dw .
```

For any collection of nonzero $`e`$ with $`m\le L^{2-\delta}`$, the number of four-set collisions is at least

```math
 \frac{N^2}{6}\sum_e \frac{C(e)}{m_0}.
 \tag{2}
```

To see this, change variables $`w=\bar z\,v`$ in every factor. The determinant is $`m`$, so the product of the absolute determinant factors equals $`m_0`$. At a prime dividing $`q`$, both $`\bar z v`$ and $`z v`$ must be integral. This is equivalent to integrality of $`v`$ by the Gaussian Bézout identity, which also holds as an identity of multiplication matrices. Thus the local integral after this substitution is a uniform average over $`a\in(\mathbb Z/q)^2`$. Rescale the real variable by $`N`$ to get

```math
 \frac{N^2 C(e)}{m_0}
 =\frac{1}{q^2}\sum_a\int_{\mathbb R^2}
 F(\bar z v/N,\bar z a)\, F(zv/N,za)\,dv ,
```

where now the first entry is real two-dimensional and the second specifies all the integral residues.

For fixed $`a`$ tile the real plane by squares of side $`q`$ centered at Gaussian integers $`v'`$ in this residue class. Wherever the integrand equals one, replacing $`v`$ by its tile center moves each unscaled image by at most $`q\sqrt m`$. This is $`o(qL)`$ uniformly. Each new coordinate is an integer of the required residue and lies inside the original run interval, since the retained middle half has margin at least $`qL/4`$ in unscaled units. The two pairs $`\bar z v',zv'`$ are strictly increasing. They have the same squared norm and are distinct, since $`T_e`$ is a nonidentity rotation and the roots are positive. If they shared one entry, the other entries would agree too.

Each successful tile contributes at most one after division by $`q^2`$. The ordered pair of increasing pairs determines its rotation by complex division, hence $`e`$ and then $`v'`$. There are at most six choices of the first pair from a four-set. This proves (2).

## 3. The two averaging measures

Let $`y=c_0\delta\log L`$ for a sufficiently small absolute $`c_0>0`$ and put

```math
 S=\{p\mid q:p\equiv1\bmod4,\ p\le y\},\qquad
 P=\prod_{p\in S}p,\qquad J_p=8+\lceil\sqrt{y/p}\rceil\quad(p\in S).
```

Let $`B`$ be the box of shift vectors supported on $`S`$ with $`0\le j_p\lt J_p`$. The elementary Chebyshev bound $`\sum_{p\le t}\log p\ll t`$ and partial summation give

```math
 \sum_{p\in S} J_p\log p\ll y\qquad
 \text{and}\qquad \sum_{p\in S}\frac1{pJ_p}\ll1 .
 \tag{3}
```

For the second estimate one may sum $`1/\sqrt{yp}`$ over all integers up to $`y`$. Choose $`c_0`$ so that the first sum is at most $`\delta\log L`$. Thus any difference of two box vectors costs at most $`L^\delta`$ in squared norm.

Independently use vectors $`a`$ supported on split primes **outside** $`q`$, with entries $`0,1,-1`$ and

```math
 L^{1-3\delta/2}\le m(a)=|z(a)|^2\le L^{1-\delta}.
```

Give them weights $`\lambda_a=\prod_{a_p\ne0}1/(2p)`$ and let $`W=\sum_a\lambda_a`$. Then

```math
 \sqrt{\log L}\prod_{p\in S}(1-1/p)\ll W\ll\sqrt{\log L}.
 \tag{4}
```

Here are details for the cutoff. We use [Mertens' theorem in the progression 1 modulo 4](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf), in particular $`\sum_{p\le x,\ p\equiv1\bmod4}1/p=\frac12\log\log x+C+o(1)`$. The upper bound follows by allowing arbitrary choices at all split primes up to $`L`$, for a factor $`1+1/p`$ each.

For the lower bound use one split prime in $`[L^{1-3\delta/2}, L^{1-5\delta/4}]`$, and any choices at split primes up to $`L^{c_1\delta}`$ for a small absolute $`c_1>0`$, all outside $`q`$. The reciprocal sum on the large interval is bounded below by a positive constant depending on $`\delta`$. Indeed even the entire loss from primes dividing $`q`$ above $`y`$ is at most $`(\log q)/(y\log y)=o(1)`$, since $`L\ge N^\varepsilon`$. The small choices have total weight

```math
 \prod_{\substack{p\le L^{c_1\delta},\ p\equiv1\bmod4\\p\nmid q}}
 (1+1/p)
 \gg \sqrt{\log L}\prod_{p\in S}(1-1/p).
```

Under their normalized weights the expected log of their product of primes is bounded by $`\sum_{p\le L^{c_1\delta}}\log(p)/p\ll c_1\delta\log L`$. Make this at most $`(\delta/8)\log L`$. At least half the weight has product at most $`L^{\delta/4}`$, as required. The distinguished large prime is uniquely recoverable. This proves (4).

Apply the rotations on functions by $`U_e F(w)=F(T_e w)`$, and set

```math
 G=\sum_{j\in B}\sum_a \lambda_a U_{a+j}F,\qquad
 E=\frac{\|G\|_2^2}{|B|}.
```

In the expansion into $`C(e)`$, every squared norm is at most $`L^{2-2\delta}L^\delta=L^{2-\delta}`$. For each difference of box indices the coefficient after division by $`|B|`$ is at most one. Outside $`q`$, dropping the norm restrictions in the weight convolution gives at a split prime the following factors for each specified **signed** difference:

```math
 0:\ 1+1/(2p^2),\qquad
 \pm1:\ 1/p,\qquad \pm2:\ 1/(4p^2).
```

The product is bounded by an absolute constant times $`1/m_0`$. Since all correlations are nonnegative, (2) bounds the off-diagonal part of $`E`$ above by a constant times the four-set count divided by $`N^2`$. The diagonal $`e=0`$ contributes at most

```math
 \|F\|_2^2\sum_a\lambda_a^2
 \ll \alpha^2 L^{-1+3\delta/2}\sqrt{\log L}
 =o(\alpha^4\log L)
 \tag{5}
```

by the assumed density. It remains to prove $`E\gg\alpha^4\log L`$.

## 4. Volume at the small primes

The real support of $`G`$ lies in the disk of radius two. At $`p\mid q`$ outside $`S`$, all the rotations used and their inverses have integral entries, so the support there stays integral. At $`p\in S`$, take a square root $`i_p`$ of $`-1`$ in $`\mathbb Z_p`$ and change coordinates to

```math
 \xi=x+i_p y',\qquad \eta=x-i_p y'.
```

Here $`x,y'`$ are the two local entries. This change preserves measure since $`p`$ is odd. The local squared norm is $`\xi\eta`$. Choose the sign of $`i_p`$ so that the first component of $`\pi_p`$ has valuation one and the second valuation zero. This is possible because their product is $`p`$. The two valuations under $`T_{a+j}`$ change by $`j_p,-j_p`$ respectively. The other primes' factors act by units.

Ignore null sets where a component is zero. On the support of $`G`$, $`k=v_p(\xi\eta)\ge0`$ and

```math
 -(J_p-1)\le v_p(\xi)\le k .
```

Indeed a term with index $`j`$ requires $`v_p(\xi)+j_p\ge0`$ and $`v_p(\eta)-j_p\ge0`$. For each fixed $`k`$ there are at most $`J_p+k`$ valuation pairs, each of measure $`(1-1/p)^2 p^{-k}`$. For $`k=0`$ the unit product is uniform on nonzero residues modulo $`p`$. Consequently the volume available at a specified norm residue $`t_p`$ is at most

```math
 \frac{J_p(1-1/p)}p
 \left(1+\frac{p}{(p-1)J_p}\mathbf1_{t_p=0}\right).
 \tag{6}
```

For zero this follows by summing $`(J_p+k)(1-1/p)^2p^{-k}`$ over $`k\ge1`$.

Write $`w_p`$ for the reciprocal of the parenthesis in (6). The mass of $`G`$ at each norm residue $`t\bmod P`$ is $`|B|W\mu(t)`$ since every transformation preserves both norm and measure. Cauchy–Schwarz on these sets using the volume bound, followed by (1), gives

```math
 E\gg \alpha^4 W^2
 \left(\prod_{p\in S}(1-1/p)^{-1}\right)
 P\sum_{t\bmod P}|(\nu*\nu)(t)|^2
 \prod_{p\in S}w_p(t_p).
 \tag{7}
```

## 5. Weighted Fourier bound

We show that the weighted energy in (7), starting with the factor $`P`$, is at least a constant times $`\prod_{p\in S}(1-1/p)^{-1}`$. This is a weighted version of the [finite Fourier bound for periodic masks](periodic-masks.md#a-finite-fourier-bound). It allows arbitrary dependence among the residue coordinates.

At a single prime, take $`\widehat f(a)=\sum_t f(t)e^{2\pi iat/p}`$. Put $`u_p=1-4/(pJ_p)`$ and $`v_p^*=1-4/J_p`$. For all complex $`f`$,

```math
 p\sum_t w_p(t)|f(t)|^2
 \ge u_p|\widehat f(0)|^2+v_p^*\sum_{a\ne0}|\widehat f(a)|^2.
 \tag{8}
```

In fact $`1-w_p(0)\le 2/J_p`$ and $`w_p(t)=1`$ for nonzero $`t`$. By inversion and Cauchy–Schwarz,

```math
 p|f(0)|^2\le \frac2p|\widehat f(0)|^2+2\sum_{a\ne0}|\widehat f(a)|^2.
```

Subtract the possible loss in Parseval to obtain (8). Iterate (8) one coordinate at a time, using its positive coefficients, with $`f=\nu*\nu`$. This bounds the weighted energy below by the sum of $`|\widehat\nu(a)|^4`$ with weight $`u_p`$ at a zero frequency and $`v_p^*`$ at a nonzero frequency in coordinate $`p`$.

For every $`D\subseteq S`$,

```math
 \sum_{\{a:\ \mathrm{supp}(a)=D\}}|\widehat\nu(a)|^4
 \ge\prod_{p\in D}\frac{p-1}{(p+1)^2}.
 \tag{9}
```

Indeed take the test function equal to one on squares including zero and $`-(p+1)/(p-1)`$ on nonsquares. Its mean is zero and its mean square is $`(p+1)/(p-1)`$. For its **normalized** Fourier coefficients $`c_a`$, Hölder and Parseval give $`(\sum |c_a|^{4/3})^3\le(p-1)((p+1)/(p-1))^2`$. Multiply the tests for $`p\in D`$. The product equals one on the support of $`\nu`$, so taking expectation of its Fourier expansion and applying Hölder with exponents $`4/3,4`$ proves (9). For the empty set use total mass one.

Summing over supports gives the desired lower bound since

```math
 \prod_{p\in S}\left(u_p+v_p^*\frac{p-1}{(p+1)^2}\right)
 \gg \prod_{p\in S}(1-1/p)^{-1}.
```

To verify it, multiply each factor on the left by $`1-1/p`$. With both weights replaced by one the result is $`1-4/(p+1)^2`$. The further loss is $`O(1/(pJ_p))`$. The factors stay bounded away from zero and the total losses are bounded by (3). Empty products are one throughout.

Thus (4) and (7) give $`E\gg\alpha^4\log L`$. Subtract (5) and apply (2) to finish the proof.

[Long runs and the unrestricted question](runs.md) · [Checks and sources](rotation-checks.md)
