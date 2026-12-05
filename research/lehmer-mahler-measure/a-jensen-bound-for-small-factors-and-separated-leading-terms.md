# A Jensen bound for small factors and separated leading terms

Let $`P`$ have $`k\ge3`$ nonzero coefficients, all $`\pm1`$, with its initial monomial removed. Let $`D`$ be the distance from the highest exponent to the third highest, and put $`C_k=4\sqrt{k-2}`$. For any noncyclotomic irreducible factor $`f`$ with degree $`d`$ and $`L=\log M(f)`$, one has
```math
       \frac{D}{d}(1-3L)_+^2
                   \le 40L\big(1+\log^+(C_k/L)\big).
\tag{1}
```
Reversal gives the same bound on the three lowest exponents. In particular both widths are $`O_k(dL\log(1/L))`$ as $`L\to0`$. The proof uses the quadratic height bound and a circle integral for the top two terms. It gives a quantitative alternative to the polynomial deformation for short end triples. [Quadratic height bound](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md). [Short end triples and exact resultants](short-end-triples-and-exact-resultants-in-the-six-term-residual.md).

## Exponential decay of the radial integral

For a monic polynomial $`Q`$ with nonzero constant term define
```math
          J_Q(t)=\sum_{Q(z)=0}(\log|z|-t)_+,\qquad t\ge0.
```
Zeros are counted with multiplicity. By Jensen this is the circle mean of $`\log|e^{-nt}Q(e^{t+i\theta})|`$, where $`n=\deg Q`$. Normalize the leading sign of $`P`$ and divide by the leading monomial on that circle. The two highest terms become $`H=1\pm e^{-st-is\theta}`$ for an integer $`s\ge1`$. The remaining terms have combined modulus at most $`(k-2)e^{-Dt}`$. The circle mean of $`\log|H|`$ is zero. For $`0\le \rho\le1`$ one has
```math
     \int_{-\pi}^{\pi}|1-\rho e^{i\phi}|^{-1/2}
                     \frac{d\phi}{2\pi}\le2 .
```
Indeed $`|1-\rho e^{i\phi}|^2=(\rho-\cos\phi)^2+\sin^2\phi`$. Use $`\sin\phi\ge2\phi/\pi`$ on $`[0,\pi/2]`$ and integrate $`|\sin\phi|^{-1/2}`$ by symmetry. The bound is unchanged under integer rotations of frequency or a sign. Applying $`\log(1+v)\le2\sqrt v`$ to the relative error gives
```math
         0\le J_P(t)\le C_k e^{-Dt/2}.
\tag{2}
```
This bound is uniform in the gap between the first two exponents. In particular $`\sum_{P(z)=0}(\log^+|z|)^2=2\int_0^\infty J_P(t)\,dt\le4C_k/D`$.

For a factor $`f`$, root inclusion and monotonicity give $`J_f(t)\le\min(L,C_k e^{-Dt/2})`$. Integrating the minimum gives
```math
       \sum_{f(z)=0}(\log^+|z|)^2
              \le \frac{4L}D\big(1+\log^+(C_k/L)\big).
```
Combining this with $`(1-3L)_+^2\le10d\sum_{f(z)=0}(\log^+|z|)^2`$ proves (1).

## A bound on all the factor degrees at once

Let $`D_+,D_-`$ be the upper and lower triple widths, let $`N=\deg P`$, and count noncyclotomic irreducible factors with multiplicity. Writing $`d_i`$ for their degrees and $`b`$ for their number, one has
```math
      \sum_{i=1}^b\frac1{d_i}
           \le 40C_k(D_+^{-1}+D_-^{-1}),\qquad
      b\le\sqrt{40C_k N(D_+^{-1}+D_-^{-1})}.
```
All factors are algebraic units because both ends of $`P`$ have coefficient of modulus one. Apply the full quadratic bound $`1/(10d_i)\le\sum_{f_i(z)=0}(\log|z|)^2`$ and sum. The positive logs are controlled by (2) for $`P`$, and the negative logs by (2) for its reversal. Cauchy–Schwarz and $`\sum d_i\le N`$ give the second inequality.

In the six-term family $`A(X)\pm X^mA^*(X)`$ with $`A`$ a signed nonreciprocal trinomial of degree $`D`$ and $`m/D\to\infty`$, one has uniformly
```math
     d_i\gg\sqrt{\frac{mD}{\log(2m/D)}},\qquad
     b\ll\sqrt{m/D}.
```
Indeed $`L_i\le d_i\log3/(m-D)`$ by the root equation and the height bound for the projective pair of trinomials. If $`L_i\ge1/6`$ this already gives $`d_i\gg m`$. Otherwise (1) gives $`D/d_i\ll L_i(1+\log^+(C_6/L_i))`$. The right side is increasing in $`L_i`$ and $`d_i\gg D`$ by the reciprocal-degree sum bound. Substitution gives $`D/d_i\ll(d_i/m)\log(2m/D)`$ for sufficiently large $`m/D`$. A degree proportional to $`m`$ would suffice for a uniform gap in this family. [Exact degree–measure comparison](the-mahler-mass-of-each-factor-in-reciprocal-trinomial-pairs.md).

## Leading blocks with more terms

For a monic signed polynomial $`P`$ with at most $`k`$ terms, let $`B`$ be its leading block, shifted down until its lowest exponent is zero. Suppose every remaining term of $`P`$ has distance at least $`m`$ below the highest exponent. Then at every $`t\ge0`$,
```math
                   |J_P(t)-J_B(t)|\le C(k)e^{-s_k m t},
            \qquad s_k=\frac{1}{4(k-1)} .
\tag{3}
```
In particular, whenever the leading block is a product of cyclotomics, (1) holds with $`D`$ replaced by $`m`$ and constants depending only on $`k`$. The block and its degree may vary.

To prove (3), divide each polynomial on the circle by its leading monomial. Denote the resulting functions by $`V,U`$, respectively. Their difference has modulus at most $`k e^{-mt}`$. Each is a trigonometric polynomial with at most $`k`$ terms and maximum coefficient modulus one. For each, say $`U`$, the one-variable sparse sublevel bound gives
```math
        \mathbb P(|U|\le h)\le 6k\,h^{1/[2(k-1)]}\qquad (0\lt h\le1).
```
The constant monomial case satisfies the same estimate. Integration of the tail gives $`\mathbb E|U|^{-s_k}\le 1+6k`$, and the same bound holds for $`V`$. Away from their finite zero sets one has $`\log|V|-\log|U|\le\log(1+k e^{-mt}/|U|)`$. Interchange the functions for the opposite bound and use $`\log(1+v)\le v^{s_k}/s_k`$. This proves (3), for instance with $`C(k)=(1+6k)k^{s_k}/s_k`$. If $`B`$ is cyclotomic then $`J_B=0`$, so the factor moment proof above applies directly. [Brunault, Guilloux, Mehrabdollahei and Pengo, Theorem 4.6](https://arxiv.org/pdf/2203.12259#page=9).

For a reciprocal pair $`P=X^mB\pm B^*`$ with a monic signed seed of at most $`k`$ terms and $`m\ge1`$, let $`b`$ be the number of exterior zeros of $`B`$ counted with multiplicity. If $`1\le b\le m`$, then
```math
          |\log M(P)-\log M(B)|\ll_k
                   \frac{b}{m}\log(2m/b).
\tag{4}
```
Here overlap of the two blocks is allowed. On the normalized circles their difference is bounded by $`ke^{-mt}`$. There are at most $`2k`$ terms in the full polynomial and its maximum coefficient modulus is at least one due to the leading term. Dividing by that maximum if necessary gives the same negative moment estimate. Thus (3) with constants for $`2k`$ still holds. Rouché’s theorem gives at most $`b`$ exterior zeros for $`P`$. Cancel the common unit-circle zeros, scale the $`B^*`$ summand by a real factor below one, then pass to one by continuity. Hence both $`J_P(0)-J_P(t)`$ and $`J_B(0)-J_B(t)`$ belong to $`[0,bt]`$. In (3) take $`t=\log(2m/b)/(s_{2k}m)`$ to give (4). If $`b=0`$, the Rouché argument gives equality of the two measures, both one. This replaces a sufficient hypothesis $`b^2=o(m)`$ by $`b=o(m)`$ for signed seeds with a bounded number of terms. [Earlier exterior-root estimate](periods-and-exterior-roots-of-reciprocal-end-blocks.md#a-circle-selected-using-the-exterior-roots).

In particular, for trinomial seeds and $`m/D\to\infty`$, every noncyclotomic irreducible factor is eventually reciprocal. Parseval and Jensen give $`M(B)\le\sqrt3`$. Distinct nonreciprocal factors in a reciprocal polynomial occur in reciprocal pairs of equal measure, each at least the plastic number $`\theta`$ by Smyth. Since $`\theta^2>\sqrt3`$, (4) excludes such a pair for all sufficiently large $`m/D`$, uniformly in the seed. [Smyth’s bound](https://doi.org/10.1112/blms/3.2.169).
