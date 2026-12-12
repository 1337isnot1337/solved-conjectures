# Quadratic residues among slow binary multipliers

At an odd prime $`p`$, let $`K_m(x)`$ be the number of subset sums of $`1,x,\ldots,x^{m-1}`$ in $`\mathbb F_p`$. Fix $`0<u<\ln 2`$. Give a quadratic residue weight $`+1`$ and a nonresidue weight $`-1`$, using the Legendre symbol $`\chi_p`$. At each positive integer width $`m`$ put

```math
 D_m(u)=\lim_{X\to\infty}\frac{1}{\pi(2X)-\pi(X)}
   \sum_{X\lt p\le 2X}\ \sum_{\substack{x\in\mathbb F_p^\times
              \\ {\rm ord}(x^2)>p^{1/3},\ K_m(x)\lt e^{um}}}\chi_p(x).          \tag{1}
```

The prime limit is taken separately at each fixed width. It exists and is a nonnegative integer. At each fixed rate there are just two possibilities. Either $`D_m(u)=0`$ at every width, or $`\liminf_{m\to\infty}D_m(u)/m>0`$. In particular, a sublinear excess of quadratic residues, even along a subsequence of widths at one positive rate, would prove

```math
                     \ln M(\alpha)\ge u/2                                  \tag{2}
```

for every nontorsion algebraic unit $`\alpha`$. Conversely, a uniform positive Mahler gap gives a positive rate for which (1) vanishes at every width. The contributions at primes $`3\bmod4`$ vanish identically even before averaging. Existence of a rate with sublinear excess remains open.

## What the prime average counts

Over any field the notation $`K_m`$ uses the same digits. At fixed $`m`$ the deficit implies a collision between distinct binary words because $`e^{um}<2^m`$. Remove monomial factors from all nonzero word differences and factor them over $`\mathbb Q`$. Their extremal nonzero coefficients are $`\pm1`$, so the irreducible factors normalize to monic integral unit polynomials. Exclude the finitely many prime divisors of the nonzero resultants between distinct factors and between a factor and any word difference it does not divide. At a reduced root of a remaining candidate $`P`$, exactly the same binary words coincide as at a characteristic-zero root $`\alpha`$. Distinct candidates have disjoint root sets.

A cyclotomic candidate eventually fails the order condition. For each fixed nontorsion candidate, $`\ln|N_{\mathbb Q(\alpha)/\mathbb Q}(\alpha^{2j}-1)|=O_\alpha(j+1)`$. A prime with a reduced root of $`{\rm ord}(x^2)\le p^{1/3}`$ divides one such norm with $`j\le(2X)^{1/3}`$. The resulting $`O_\alpha(X^{2/3}/\ln X)`$ exceptional primes have zero dyadic density. At fixed width the number of relevant roots per prime is bounded.

Above each nonzero root $`x`$ the equation $`y^2=x`$ has exactly $`1+\chi_p(x)`$ solutions. The signed root count for $`P`$ is therefore the number of roots of $`P(T^2)`$ minus the number of roots of $`P(T)`$. For a fixed squarefree polynomial, Chebotarev and the orbit-counting lemma give dyadic prime mean equal to the number of irreducible factors over $`\mathbb Q`$. Indeed each unramified prime counts the fixed points of Frobenius, outside finitely many discriminant exceptions. The orbits on roots of $`P(T^2)`$ correspond to the orbits on the two square roots of $`\alpha`$ under the stabilizer of $`\alpha`$. This gives two orbits when $`\alpha`$ is a square in $`\mathbb Q(\alpha)`$ and one otherwise. Thus

```math
 D_m(u)=\#\{P:\ P\text{ monic irreducible nontorsion unit polynomial},\quad
 K_m(\alpha)\lt e^{um},\quad \alpha\in\mathbb Q(\alpha)^{\times2}\}.          \tag{3}
```

Each polynomial counts once, independently of degree. Replacing $`x`$ by $`-x`$ translates the set of binary sums by a fixed amount, since one can reverse each odd-position bit. The order test is unchanged and $`\chi_p(-x)=-\chi_p(x)`$ at $`p\equiv3\pmod4`$. These terms cancel pairwise. Equivalently, the dyadic prime mean conditioned on $`p\equiv1\pmod4`$ is $`2D_m(u)`$.

## One square gives a linear excess

Write $`g(\alpha)=\lim_{n\to\infty}(\ln K_n(\alpha))/n`$. Concatenation gives subadditivity, so the limit is the infimum. If one polynomial contributes to (3) at any width, its root $`\beta`$ satisfies $`g(\beta)<u`$. Fix an integer $`L`$ such that $`K_j(\beta)<e^{uj}`$ for every $`j\ge L`$.

For every odd positive integer $`t\le m/L`$, choose a $`t`$-th root $`\gamma_t`$ of $`\beta`$. If $`b^2=\beta`$ in $`\mathbb Q(\beta)`$, then $`b\gamma_t^{(1-t)/2}`$ lies in $`\mathbb Q(\gamma_t)`$ and squares to $`\gamma_t`$. Splitting the $`m`$ positions into their residue classes modulo $`t`$ bounds $`K_m(\gamma_t)`$ by the product of $`t`$ values of $`K_j(\beta)`$ at block lengths $`j\ge L`$ summing to $`m`$. The product is strictly less than $`e^{um}`$. The $`\gamma_t`$ are nontorsion units and their absolute logarithmic Weil heights are $`h(\beta)/t`$. Thus different $`t`$ give distinct minimal polynomials. By (3), $`\liminf_m D_m(u)/m\ge1/(2L)`$ whenever any width contributes.

## Passing from an arbitrary unit to a square in its own field

For any nontorsion algebraic unit $`\alpha`$, one has $`g(\alpha)\le\ln M(\alpha)`$. Indeed binary sums are lattice points of $`\mathbb Z[\alpha]`$ in the conjugate embedding. At embeddings with modulus below one they occupy a bounded box, at modulus one the side lengths are $`O(m)`$, and at modulus above one they are $`O_\alpha(|\alpha_i|^m)`$. Enlarging the box by one fixed fundamental domain gives $`K_m(\alpha)\ll_\alpha (m+1)^{\deg\alpha}M(\alpha)^m`$, counting complex embeddings in pairs.

Start with any such $`\alpha`$. Repeatedly replace the current $`z`$ by $`z^2`$ while $`[\mathbb Q(z):\mathbb Q(z^2)]=2`$. Each replacement halves the degree and preserves the rate. Indeed binary words of length $`2j`$ have the form $`a+zb`$, with $`a,b`$ independently ranging over the length-$`j`$ sums at $`z^2`$. Independence of $`1,z`$ over $`\mathbb Q(z^2)`$ gives $`K_{2j}(z)=K_j(z^2)^2`$. At the first step where the fields are equal put $`\beta=z^2`$. It is a square in its own field. Taking only the even-position digits gives $`K_j(z^2)\le K_{2j}(z)`$, hence $`g(\beta)\le2g(\alpha)`$. The procedure terminates because the degree is a positive integer.

It follows that $`g(\alpha)<u/2`$ forces a linear excess in (1). This proves (2) when the liminf of the normalized excess is zero. For the converse, the algebraic binary entropy lower bound gives an absolute $`c>0`$ with $`g(\alpha)\ge c\min(\ln2,\ln M(\alpha))`$. Shannon entropy at each width is at most the log support size, and replacing fair signs by fair bits preserves the entropy. Thus a uniform positive Mahler gap supplies a positive $`u`$ below every such rate. Formula (3) is then empty. A primitive positive-leading minimal polynomial of a nonzero nonunit has leading or constant coefficient of absolute value at least two, giving Mahler measure at least two. [Algebraic binary entropy bound, Theorem 5](https://arxiv.org/pdf/1510.04043#page=3)

## One convergent sum over all widths

For a finite-field multiplier let $`T_p(x)`$ be its first width with $`K_m(x)<e^{um}`$. This exists since $`K_m(x)\le p`$. One can use a fixed weight $`2^{-T_p(x)}`$ and average the same quadratic character over all eligible multipliers. At each width the mean counts just the polynomials in (3) whose first deficit occurs there. The exchange of the width sum and prime limit is unconditional. For two independent fair words the nonidentical collision probability at a deficient base is at least $`e^{-um}-2^{-m}`$, while a nonzero difference has at most $`m-1`$ roots at each prime. Thus the number of deficient bases is $`O_u(m e^{um})`$ at every prime, and $`\sum_m m(e^u/2)^m<\infty`$. The resulting single weighted mean vanishes exactly when all the counts (3) vanish.

## A fixed numerical rate and a test at each prime exponent

For a prime integer $`\ell`$, replace $`\chi_p(x)`$ in (1) by $`f_{p,\ell}(x)-1`$, where $`f_{p,\ell}(x)=\#\{y\in\mathbb F_p^\times:y^\ell=x\}`$. Denote the limit by $`D_{m,\ell}(u)`$. The quadratic case is unchanged. At $`p\not\equiv1\pmod\ell`$ this weight is identically zero. In all cases its absolute value is at most $`\ell`$.

The same prime-average proof counts each candidate $`P`$ with multiplicity equal to the number of irreducible factors of $`T^\ell-\alpha`$ over $`K=\mathbb Q(\alpha)`$ minus one. This multiplicity is positive precisely when $`\alpha\in K^{\times\ell}`$. Indeed if a radical $`\gamma`$ has degree $`1\le b<\ell`$ over $`K`$, its relative norm satisfies $`N(\gamma)^\ell=\alpha^b`$, and Bézout's identity gives an $`\ell`$-th root in $`K`$. For such a source $`\beta`$, all its $`t`$-th roots with $`\gcd(t,\ell)=1`$ are again $`\ell`$-th powers in their own fields by the same Bézout identity applied to the exponents $`t,\ell`$. Their distinct heights and their binary sums give the same linear excess as before, now with lower slope $`(1-1/\ell)/L`$.

Let $`H_*=\inf_\alpha\ln M(\alpha)`$ over nontorsion algebraic units. For any fixed $`0<u<\ln 2`$,

```math
 \ell H_*\lt u
 \quad\Longrightarrow\quad
 \liminf_{m\to\infty}\frac{D_{m,\ell}(u)}{m}>0
 \quad\Longrightarrow\quad \ell H_*\lt I^{-1}(u).                         \tag{4}
```

Here $`I(H)=[(1+v)\ln(1+v)+(1-v)\ln(1-v)]/2`$ with $`v=\sqrt{1-e^{-2H}}`$. It increases from zero to $`\ln 2`$. The largest binary atom at width $`m`$ is at most $`e^{-mI(H)}`$, so $`g(\alpha)\ge I(H)`$. [Native binary atom bound](https://github.com/1337isnot1337/solved-conjectures/blob/2e2b2f7b6115b89260263207564c5e4388ceea84/research/lehmer-mahler-measure/the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For the first implication, start from $`\ln M(\alpha)<u/\ell`$. Pass from $`z`$ to $`z^\ell`$ as long as the field degree drops by the factor $`\ell`$. The Mahler measure is preserved at such a step by $`\ln M(z)=[\mathbb Q(z):\mathbb Q]h(z)`$ and $`h(z^\ell)=\ell h(z)`$. When the relative degree first lies below $`\ell`$, put $`\beta=z^\ell`$. Its log Mahler measure is at most $`\ell\ln M(\alpha)<u`$, and the norm argument shows it is an $`\ell`$-th power in its own field. For the second implication take a contributing $`\beta=b^\ell`$, with $`b\in\mathbb Q(\beta)`$. Then $`b`$ is a nontorsion unit and $`\mathbb Q(b)=\mathbb Q(\beta)`$, so $`\ell\ln M(b)=\ln M(\beta)<I^{-1}(u)`$.

In particular one may fix $`u=(\ln 2)/4`$ once and for all. Lehmer's conjecture is equivalent to sublinear excess along some subsequence of widths for **one** prime exponent $`\ell`$ at that fixed rate. If the gap is positive, (4) in fact gives identically zero excess for every sufficiently large prime exponent. For $`\ell=2`$ the numerical alternatives at this rate are explicit. Sublinear excess implies $`M(\alpha)\ge2^{1/8}=1.0905077\ldots`$ for every nontorsion unit. Positive excess at even one width produces a nontorsion unit $`b`$ with

```math
 M(b)<\big(1-(\ln2)/2\big)^{-1/4}=1.1122459\ldots .                        \tag{5}
```

Indeed $`I(H)\ge v^2/2=(1-e^{-2H})/2`$ by its positive even-power expansion. Apply this to $`H=2\ln M(b)`$ for the contributing square. Formula (5) gives a smaller measure than the classical degree-ten example. The finite-width theta bound sharpens (5) to $`M(b)<1.0905181`$. On the division lines of all Salem numbers, a positive contribution at this rate is equivalent to the existence of a Salem number below $`2^{1/8}`$. Deciding whether the unrestricted prime mean is positive remains open. [Finite-width bound](how-close-the-quadratic-character-test-comes-to-the-exact-mahler-threshold.md) · [Exact Salem threshold](the-sharp-signed-prime-threshold-on-all-salem-division-lines.md)
