# Every fixed number of sufficiently short powers extends to an integral basis

Let $`s\ge2`$, put $`m=64s^2`$, and define

```math
                     B=(m^3+1)^s,\qquad c_s=\frac1{64m^3 B^2}.
```

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ and put $`h=\log M(\alpha)`$. Choose at most $`s`$ distinct integer exponents in an interval of width $`E`$. If $`Eh/d\lt c_s`$, their powers of $`\alpha`$ extend together to an integral basis of $`O_{\mathbb Q(\alpha)}`$. The constant works simultaneously for all rational primes, with arbitrary ramification, and requires no separate upper bound on $`h`$. In particular a monic integer polynomial with no zero or root-of-unity roots has logarithmic Mahler measure at least $`c_s`$ whenever its reduction at any prime has at most $`s`$ nonzero coefficients.

The argument constructs an auxiliary polynomial taking a value divisible by a high power of the given prime. Its exponents are actual sums of the original exponents. The number of such sums grows polynomially with the number of summands for fixed $`s`$. This gives the auxiliary polynomial by counting coefficient vectors in a finite module. The bounds for small explicit supports are larger than the uniform constant here. [Six arbitrary powers](six-short-powers-and-the-frobenius-sign-product.md). [Four reciprocal pairs](four-reciprocal-pairs-of-short-powers-extend-to-an-integral-basis.md). [Nine symmetric powers](harmonic-corrections-exclude-nine-short-reciprocal-powers.md).

## A polynomial divisible at the selected unit

Suppose a nontrivial dependence exists in $`O_K/pO_K`$, where $`K=\mathbb Q(\alpha)`$. Remove exponents with zero coefficient and translate the remaining exponents so their minimum is zero. Translation multiplies the evaluation by a unit. Let $`A\subset[0,E]`$ be the resulting support. It has at least two elements because $`\alpha`$ is a unit. Choose $`F\in\mathbb Z[X]`$ supported on $`A`$ lifting the dependence with every coefficient nonzero modulo $`p`$. In particular $`F(\alpha)\in pO_K`$ and its leading coefficient is a unit modulo $`p^m`$.

Write $`S_0=\{0\}`$ and $`S_j=(jm)A`$ for the set of **distinct** sums of $`jm`$ elements of $`A`$, repetitions allowed. Since $`0\in A`$, these sets are nested. For $`j\le m^2`$ one has $`S_j\subset[0,m^3E]`$ and $`|S_j|\le B`$, since each exponent in $`A`$ occurs between zero and $`m^3`$ times. Also $`\log_2 B\lt m/2`$. Indeed

```math
      \log_2(m^3+1)\le 19+6\log_2 s\le 13+6s\lt32s.
```

The sum of the $`m^2`$ successive base-two logarithmic cardinality ratios is less than $`m/2`$. Take a step with $`\log_2(|S_j|/|S_{j-1}|)\lt1/(2m)`$, write $`N=|S_j|`$ and $`\Delta=N-|S_{j-1}|`$. Then $`m\Delta\lt N/2`$ since $`1-2^{-x}\le x`$ for $`x\ge0`$.

Let $`V`$ be the free coefficient module on $`S_j`$ over $`\mathbb Z/p^m\mathbb Z`$. It contains the translates

```math
                           X^aF(X)^m,\qquad a\in S_{j-1}.
```

Their supports lie in $`S_{j-1}+mA=S_j`$. Their leading monomials are distinct and their leading coefficients are units. In any nonzero linear combination in this ring, take the largest $`a`$ having a nonzero multiplier. Its leading coefficient survives, even for a multiplier divisible by $`p`$. Thus their span has $`p^{m|S_{j-1}|}`$ elements. The quotient has $`p^{m\Delta}\lt p^N`$ elements.

There are $`p^N`$ ordinary polynomials on $`S_j`$ with coefficients from $`0`$ through $`p-1`$. Two distinct ones have the same quotient class. Their difference is a nonzero polynomial $`G`$ of degree at most $`m^3E`$, with at most $`B`$ terms and all coefficients of absolute value at most $`p-1`$. Modulo $`p^m`$ it belongs to the span of the indicated translates. Lifting the multipliers to integers gives $`G=HF^m+p^m J`$ for some $`H,J\in\mathbb Z[X]`$. Consequently

```math
                              G(\alpha)\in p^m O_K.
```

The [finite module replay](verify_sparse_modular_sumset.py) performs the pivot reductions on actual coefficient words at primes two, three and five. The cubic unit example produces both a polynomial vanishing at the unit and one whose value has all power-basis coefficients divisible by four. These examples check the construction at small parameters. The cardinality argument above proves it for all parameters.

## The two possible evaluations

Put $`L=Eh/d`$. If $`G(\alpha)=0`$, the monic minimal polynomial of $`\alpha`$ divides $`G`$. Its roots are all nonzero and nontorsion. The coefficient correlation inequality applied to $`G`$ gives

```math
 h\ge \frac{d}{64\deg G}
       \left(\frac{\max_a|[X^a]G|}{\sum_a|[X^a]G|}\right)^2
   \ge\frac{d}{64m^3E B^2}.
```

Here the coefficient ratio is at least the reciprocal of the support size, independently of $`p`$. This is the only case using the coefficient correlation theorem. [Coefficient correlation inequality (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

If $`G(\alpha)\ne0`$, its norm has absolute value at least $`p^{md}`$. At every conjugate $`z`$ one has $`|G(z)|\le(p-1)B\max(1,|z|)^{m^3E}`$. Therefore

```math
       p^m\le |N_{K/\mathbb Q}G(\alpha)|^{1/d}
               \le(p-1)B\exp(m^3L),\qquad
       m^3L>(m/2-1)\log p.
```

The last inequality uses $`B\lt 2^{m/2}\le p^{m/2}`$. It implies $`L>c_s`$. Both evaluations exclude a modular dependence at $`L\lt c_s`$.

A rational relation would yield an integral relation with coprime coefficients and hence a nontrivial modular dependence. The powers are therefore rationally independent in this range. An index prime in the saturation of their integer span would likewise give a nonzero dependence in $`O_K/pO_K`$, by multiplying an element of order $`p`$ in the saturation quotient by $`p`$. Their span is saturated and extends to a basis of the free group $`O_K`$.

## Coefficients and residue dimensions

Let $`P`$ be monic of degree $`n`$, and suppose its reduction modulo some prime has support of size at most $`s`$. Evaluating its reduced coefficient pattern at each nontorsion unit root gives a dependence in width at most $`n`$. For an irreducible factor $`H`$ with such a root this yields $`\log M(H)\ge c_s\deg(H)/n`$. Sum with multiplicity. If $`D`$ is the total degree of these factors then $`\log M(P)\ge c_sD/n`$. A nonzero nonunit root already gives an irreducible monic factor with absolute constant coefficient at least two and hence $`M(P)\ge2`$. This proves the opening claim when every root is nonzero and nontorsion. The hypothesis allows arbitrarily many nonzero integer coefficients divisible by the chosen prime. Related results give bounds in terms of the number of actual monomials, or under the condition that every coefficient is odd. [Dobrowolski, Mahler’s measure in terms of the number of monomials](https://www.impan.pl/shop/publication/transaction/download/product/83526). [Borwein, Dobrowolski and Mossinghoff, odd coefficients](https://annals.math.princeton.edu/2007/166-2/p02).

The bound also applies to a sparse nonzero polynomial multiple modulo $`p`$ of the minimal polynomial of a unit. For example, if the reduced coefficients are constant on each of at most $`t`$ disjoint arithmetic progressions with common difference $`q>0`$ and zero elsewhere, multiplication by $`1-X^q`$ leaves at most $`2t`$ terms. A minimal polynomial of degree $`n`$ with this pattern satisfies $`\log M(P)\ge c_{2t}n/(n+q)`$. A progression with more than one term gives $`q\le n`$, while singleton progressions already give a sparse reduction directly.

Since $`\log(1/c_s)=O(s\log(2s))`$, the number of nonzero residues at **every** prime on a putative sequence of small-Mahler minimal polynomials is at least of order $`\log(1/h)/\log\log(1/h)`$ as $`h\to0`$. Another consequence concerns $`r_p=\dim_{\mathbb F_p}\mathbb F_p[\bar\alpha]`$ in $`O_K/pO_K`$. Write $`T=d/h`$. For large $`T`$ choose $`s`$ of order $`\log T/\log\log T`$ with a sufficiently small absolute constant so $`c_s>T^{-1/2}`$. Any two distinct words of Hamming weight at most $`t=\lfloor s/2\rfloor`$ on the first $`N=\lfloor T^{1/2}\rfloor`$ exponents still differ in the residue algebra. Indeed their difference is supported on at most $`s`$ sites in width less than $`c_s T`$. Thus $`p^{r_p}\ge\binom Nt`$, and $`\binom Nt\ge(N/t)^t`$ proves, uniformly in $`p`$,

```math
                       r_p\log p\gg \frac{(\log(d/h))^2}{\log\log(d/h)}.
```

To settle Lehmer by this argument one would need an independent reason forcing a relation whose support and width violate the bound. The constant $`c_s`$ decreases with $`s`$, so the general question remains open.
