# When a bounded-digit walk first covers the prime field

At a prime $`p`$ let $`L_{p,K}(x)`$ be the first width at which the sums $`\sum_{i=0}^{n-1}a_i x^i`$ with integer digits $`0\le a_i\le K`$ reach every residue. These sums are the vertices reachable from zero in $`n`$ steps of the affine walk $`v\mapsto xv+a`$. The time is finite for $`K\ge1`$ and $`x\ne0`$ since arbitrarily many powers equal one. Write $`Q=\ln p`$ and $`T_p(K)`$ for the largest such time over multipliers of order greater than $`Q^2`$. A primitive root is eligible for large $`p`$.

Let $`h`$ be the infimum of $`H(P)=\ln M(P)`$ over monic irreducible nontorsion unit polynomials. For a sufficiently large absolute $`A`$ take $`K=\lceil A(\ln Q)^{3/2}\rceil`$. Then

```math
               \limsup_{p\to\infty}\frac{T_p(K)}{\ln p}=\frac1h .       \tag{1}
```

The right side is infinite if $`h=0`$. The equality persists on any set of primes of relative density one. If $`h>0`$, every eligible multiplier at every sufficiently large prime covers by width $`\lceil Q/h\rceil`$. Here the digit cap applies separately at each position. An earlier threshold concerns the total number of signed steps. [Total step budget](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/lehmer-mahler-measure/the-mahler-threshold-for-logarithmic-diameter-in-a-prime-cycle.md)

Varying the alphabet reveals a second coefficient. Fix $`s>0`$ and put $`K=\lceil Q^s\rceil`$. If $`h>0`$ is attained, let

```math
 b_s=\min_{P:\,H(P)=h}\big(s\deg P+u(P)\big),\qquad
 u(P)=\#\{z:P(z)=0,\ |z|=1\},
```

counting both members of each complex conjugate pair. The polynomials in the minimum belong to the same class as above. Only bounded degrees can improve the score of any one minimizer. Then

```math
 \begin{aligned}
 hT_p(K)&\le Q-b_s\ln Q+O_s(1)&&\text{at every sufficiently large prime},
 \\ hT_p(K)&= Q-b_s\ln Q+O_s(1)&&\text{on a set of positive prime density}.
 \end{aligned}                                                         \tag{2}
```

The constants may depend on the minimizing polynomials. If $`h>0`$ is unattained, $`(Q-hT_p(K))/\ln Q\to+\infty`$. Formula (1) also holds for this alphabet. The positivity of $`h`$ remains open.

## A missing residue at the second scale

The scalar missing-residue theorem supplies the inverse estimate. For $`w\ge4`$ put $`b=\lfloor Q/w\rfloor`$. If $`n\ge4b+6`$, $`K\ge C e^w(\ln(2n))^{3/2}`$ and some residue is missing, there is a primitive integral $`D`$ vanishing at $`x`$, with nonzero end coefficients, such that

```math
 1\le\deg D\le c\le b,\qquad (n-2c-1)H(D)+wc\le {Q}                     \tag{3}
```

for an integer $`c`$. If $`n\ge Q/\ln2`$ then $`H(D)\lt\ln2`$ since $`wc>(2c+1)\ln2`$. The end coefficients are therefore units. Choose a monic irreducible factor $`P`$ vanishing at $`x`$. If it were cyclotomic, the order $`j`$ of $`x`$ would divide the cyclotomic index, giving $`\varphi(j)\le\deg P`$. But $`\varphi(j)\ge\sqrt{j/2}>Q/\sqrt2>b`$ for an eligible multiplier. The totient inequality follows prime power by prime power, with a factor of two lost only at the prime two after squaring. Thus $`H(D)\ge H(P)\ge h`$. [Scalar theorem and proof](how-many-multipliers-share-a-larger-digit-partition-at-one-prime.md)

Suppose $`h>0`$. The unit with polynomial $`T^2-T-1`$ gives $`h\lt\ln2`$. At $`n=\lceil Q/h\rceil`$ take $`w=4`$. The hypotheses hold for the alphabet in (1) once $`p`$ is large, since $`\ln(2n)/\ln Q\to1`$ and $`n-4b\to\infty`$. But (3) would give $`Q\ge nh+(w-2h)c-h>Q`$. This proves the upper bound, which also applies to the larger alphabet of (2).

For (2) consider $`n=\lceil(Q-b_s\ln Q)/h+B_0\rceil`$ for fixed $`B_0`$ and choose $`w=\ln K-\tfrac32\ln\ln(2n)-\ln(2C)`$. If a residue is missing, (3) now gives

```math
 c\le\frac{Q-nh+h}{w-2h}\le b_s/s+o(1),\qquad
 h\le H(P)\le H(D)\le\frac{Q}{n-2c-1}=h+o(1).
```

The degrees and measures are bounded, so the integer coefficients range over a finite list. For large enough primes only $`H(P)=h`$ survives. If the infimum is unattained, the same reasoning with any fixed positive number in place of $`b_s`$ eliminates the whole list. The choice $`c\le b_s/s+1`$ for large primes makes the candidate list independent of $`B_0`$. This permits choosing $`B_0`$ after examining the list.

## Coverage at every reduction of a fixed unit

Fix $`P`$ of degree $`d`$, with $`H=H(P)>0`$ and $`u=u(P)`$. Put $`U=Q-d\ln K`$. If $`K\ge2\|P\|_1+2`$ and $`U\to\infty`$, then uniformly in the alphabet, the reducing prime and the root,

```math
                        H L_{p,K}(x)=U-u\ln U+O_P(1).                   \tag{4}
```

Here $`\|P\|_1`$ is the sum of the absolute coefficients. At each conjugate $`z`$ all endpoints have modulus at most $`K S_n(|z|)`$, where $`S_n(r)=\sum_{j=0}^{n-1}r^j`$. Put $`V_n=\prod_{P(z)=0}S_n(|z|)\asymp_P e^{nH}n^u`$. A fixed fine mesh has at most one order point in each cell by the integral norm. Every radius is at least one, so the number of endpoints before reduction is $`O_P(K^d V_n)`$. Full coverage requires $`K^d V_n\gg_P p`$.

Conversely the explicit estimate for $`F=P`$ in the companion note gives full coverage when $`K^d V_n\ge C_P p`$. Use signed digits of height $`\lfloor K/2\rfloor`$ and translate their intervals into $`[0,K]`$. The available real coefficient margin $`\lfloor K/2\rfloor+1-\|P\|_1/2`$ is at least $`K/4`$. At the first full width the preceding width was incomplete, consecutive volumes have bounded ratio, and the counting bound forces this width to tend to infinity as $`U\to\infty`$. Hence $`nH+u\ln n=U+O_P(1)`$ at the first full width. First $`n\asymp_P U`$ and then substitution gives (4). [Bound from an annihilating polynomial](how-a-short-recurrence-controls-coverage-at-each-reduction.md) · [Earlier fixed-source ideal covering theorem](https://github.com/1337isnot1337/solved-conjectures/blob/c2163e2ec5a66574c7a940c52074511bb4a73a89/research/lehmer-mahler-measure/digit-height-for-covering-geometric-powers-and-their-local-quotients.md#lattice-covering-for-all-finite-ideals)

For the alphabet of (2), this gives $`HL_{p,K}(x)=Q-(sd+u)\ln Q+O_P(1)`$. Every candidate with $`H=h`$ from (3) therefore covers by the upper width of (2) for a sufficiently large fixed $`B_0`$. For the reverse bound choose a minimizer realizing $`b_s`$. Primes splitting completely in its splitting field have positive density by Chebotarev. In a dyad $`X<p\le2X`$ discard prime divisors of the product of $`|N(\alpha^j-1)|`$ over $`1\le j\le\lceil(\ln(2X))^2\rceil`$, for a root $`\alpha`$ of this fixed polynomial. The product is nonzero and its logarithm is $`O_P((\ln X)^4)`$ since $`|N(\alpha^j-1)|\le2^d M(P)^j`$. The discarded primes have density zero. Every root at the remaining split primes has order greater than $`Q^2`$, so (4) supplies the matching lower bound. The same argument for **each fixed unit** yields a positive-density set with $`T_p(K)/Q\ge 1/H(P)-o_P(1)`$ for either alphabet. Taking the supremum over units proves the lower bound of (1), including the case $`h=0`$. [Chebotarev and the norm sieve](the-exact-worst-exponents-for-reversing-binary-power-sums.md#uniform-bounds-and-dyadic-realization)

## The distribution of the second coefficient

Suppose $`h>0`$ is attained and fix $`s>0`$. Let $`r`$ be a real number different from all scores $`s\deg P+u(P)`$ with $`H(P)=h`$. These scores form a locally finite set. Take the finite list of minimizers with score strictly below $`r`$. The proportion of primes with

```math
                  \frac{Q-hT_p(\lceil Q^s\rceil)}{\ln Q}\le r
```

tends to the proportion of elements of the joint splitting group fixing at least one root on this list. An empty list gives zero. This holds for natural prime density and for the relative prime count in each large dyad.

Indeed a root on the list has eligible order after the same density-zero deletion, and (4) gives the displayed inequality since its score is strictly below $`r`$. Conversely if the inequality holds, the maximizing root is still missing a residue at $`n=\lfloor(Q-r\ln Q)/h\rfloor-1`$. Apply (3) at that width as before. It gives a finite list depending on $`r,s`$ and forces $`H(P)=h`$ for all sufficiently large primes for which the event occurs. For $`r<0`$ the first bound on $`c`$ already rules the event out. Formula (4) for the finite list forces the marked score to be at most $`r+O_{r,s}(1/\ln Q)`$. At the chosen continuity threshold this leaves exactly the scores strictly below $`r`$. Outside finitely many ramified primes the existence of a modular root is the stated Frobenius condition. Chebotarev proves the density assertion.

## An unconditional bound with the degree cutoff visible

Let $`h_m`$ be the lesser of $`\ln2`$ and the infimum of $`H(P)`$ over nontorsion unit polynomials in the original irreducible class of degree at most $`m`$. An empty class contributes $`\ln2`$. The finite-degree gap is positive by boundedness of the coefficients when $`M(P)\le2`$. For $`2\le f\le Q/(10\ln\ln Q)`$ take $`K=\lceil\exp(Q/f)\rceil`$. At every sufficiently large prime,

```math
          T_p(K)\le\left\lceil\frac{Q}{h_{\lfloor2f\rfloor}}\right\rceil
          \ll Q\left(\frac{\ln(4+f)}{\ln\ln(4+f)}\right)^3 .               \tag{5}
```

Put $`w=Q/(2f)`$ and use the width in the first bound. Dobrowolski's lower bound gives the second bound, uniformly in $`f`$. Thus $`\ln(2n)=O(\ln Q)`$ there. Since $`w\ge5\ln\ln Q`$, the digit assumption for (3) holds uniformly, and $`n\ge Q/\ln2>4\lfloor Q/w\rfloor+6`$ for large $`p`$. A missing residue would give a nontorsion factor with degree at most $`\lfloor2f\rfloor`$ and measure at least $`\exp(h_{\lfloor2f\rfloor})`$. Substituting this gap in (3) contradicts the choice of width as in (1). For the small alphabet in (1) take $`w=4`$. The same argument gives $`T_p(K)\le\lceil Q/h_{\lfloor Q/4\rfloor}\rceil`$ because Dobrowolski gives $`\ln(2n)/\ln Q\to1`$ at this width. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

For any prescribed $`g(Q)\to\infty`$ one can choose $`f(Q)\to\infty`$ slowly enough that (5) gives $`T_p(K)\le Qg(Q)`$. This alphabet is still subpower, so every fixed unit satisfies (4) as $`p\to\infty`$. If $`h=0`$ the worst times therefore have unbounded ratio to $`Q`$ on every density-one set of primes, yet choosing the digit cap can make the upper bound on the ratio diverge arbitrarily slowly. A bounded ratio for even one subpower alphabet would imply $`h>0`$ by the fixed-unit counting bound.
