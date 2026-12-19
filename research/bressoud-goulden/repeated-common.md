# Unimodality for every tournament with equal multiplicities at least two

**Partial theorem for [issue 1263](https://github.com/1337isnot1337/solved-conjectures/issues/1263), 12 December 2026.** Suppose every letter present occurs exactly $`m\ge 2`$ times. For every tournament on the letters, the generating polynomial of the tournamented major index is symmetric and unimodal. There is no restriction on the number of letters.

The [earlier pairing argument](common-multiplicity.md) proves this for $`m=2`$ and $`m\ge 10`$. Here we fill the interval from three through nine. The proof uses an [exact finite certificate](check_common.py) for an infinite family of Gaussian inequalities. It leaves open arbitrary unequal counts and the case of a tournament on singleton letters. See the [source and priority record](repeated-sources.md).

## Deletion products

For each pair of letters, read its two-letter subword and sum the indices $`k`$ where the letter in position $`k+1`$ beats the letter in position $`k`$. The exponent of a word is the sum over the pairs. Write $`F_T`$ for the sum of the corresponding monomials over all words of the prescribed counts.

Let $`G(b,n)`$ be the Gaussian binomial with sides $`b,n`$, that is,

```math
 G(b,n)=\prod_{i=1}^b\frac{1-q^{n+i}}{1-q^i}.
```

Take $`j+1`$ letters. If $`d_i`$ counts the letters that $`i`$ beats, [Bressoud–Goulden, Theorem 3.2](https://uwaterloo.ca/math/sites/default/files/uploads/documents/bresgtams1985.pdf#page=15) grouped by last letter gives

```math
 F_T=G(m-1,mj)\sum_i q^{m d_i}F_{T-i}.
```

Expanding repeatedly gives a product of Gaussians independent of the deletion order, times the sum over orders of $`q^{m f}`$ with $`f`$ the forward arc count. Reversing orders complements this count. Hence reversing all arcs preserves $`F_T`$, also on every subtournament. Average the two recurrences. At stage $`j`$ the factor of the term deleting $`i`$, apart from $`1/2`$, is

```math
 q^{(n-s)/2}B_{b,n,s},\qquad
 B_{b,n,s}=(1+q^s)G(b,n),\qquad
 b=m-1,\quad n=mj,\quad s=m\lvert 2d_i-j\rvert .
```

Including its monomial, each factor is symmetric about $`m^2j/2`$. Thus the centers of all full products agree. It suffices to show every product is unimodal. We use that products of nonnegative symmetric unimodal polynomials are symmetric unimodal, by decomposing each into a sum of centered intervals of ones and multiplying two intervals at a time.

An individual factor can fail. At $`m=3,j=2,s=6`$ the coefficients of $`B_{2,6,6}`$ in degrees six through eight are $`5,4,5`$. We will group consecutive stages when needed.

## Pairing by parity

Say a nonnegative polynomial of even degree, symmetric about its midpoint, increases in steps of two if $`p_k\ge p_{k-2}`$ up to that midpoint. Coefficients outside the support are zero. Equivalently it is a sum with nonnegative weights of centered intervals in steps of two. Indeed the weights are the successive differences within each parity. Products preserve this property by the interval argument in $`q^2`$. Multiplication by $`1+q`$ turns each such interval into an ordinary interval.

For $`m=3,5`$ pair each even stage $`j`$ with $`j-1`$. We prove below that the even stage increases in steps of two and the odd stage is unimodal. In the odd stage $`n,s`$ are odd and $`b`$ is even. In particular $`B=B_{b,n,s}`$ has odd degree and is divisible by $`1+q`$. The quotient $`Q`$ has even degree and is symmetric. It increases in steps of two and has nonnegative coefficients, since

```math
 (1-q^2)Q=(1-q)B
```

has nonnegative coefficients through the midpoint of $`Q`$. This proves unimodality for the pair. A possible unpaired final odd stage is already unimodal.

For $`m=4,6,7,8,9`$ we prove ordinary unimodality of the individual factors, except for $`(m,j,s)=(7,2,14)`$. For that exception we check the product with the forced $`j=1`$ factor $`B_{6,7,7}`$ directly.

## The coefficient comparisons

Write $`C=bn/2`$, an integer here, and $`g_k=[q^k]G(b,n)`$. Use $`e=2`$ when $`m=3,5`$ and $`j`$ is even, and $`e=1`$ otherwise. Define

```math
 h(v)=g_{C-v}-g_{C-v-e}.
```

For $`s=0`$ the assertion follows from Gaussian unimodality. Otherwise the differences with step $`e`$ of $`B_{b,n,s}`$ are nonnegative through index $`C`$ by the same fact. At $`C+\delta`$ with $`1\le\delta\le\lfloor s/2\rfloor`$ the difference is

```math
 h(s-\delta)-h(\delta-e)
```

by reflection. If $`\delta\lt e`$ then $`e=2,\delta=1`$ and $`h(-1)=0`$. In all remaining comparisons it suffices to prove

```math
 h(u)\ge h(v),\qquad
 0\le v\lt u,\qquad u+v=s-e\le R=n-e.                 \tag{1}
```

For $`m=3`$, on $`0\le v\le R`$ the product formula gives $`h(v)=1`$ if $`e=2`$ and $`h(v)=\mathbf 1_{2\mid n-v}`$ if $`e=1`$. In the latter case $`s`$ is odd and $`u,v`$ have equal parity. This handles three.

For the other cases we use the following table. Each row asserts both $`h(R-v)\ge h(v)`$ for $`0\le v\le R/2`$ and $`h(v+t)\ge h(v)`$ for the indicated steps with $`0\le v\le v+t\le R/2`$.

| $`b`$ | $`e`$ | Widths | Steps $`t`$ |
|---|---|---|---|
| 3 | 1 | $`4\mid n`$ | 2, 3 and also 1 for odd $`v`$ |
| 4 | 1 | odd $`n`$ | 2 |
| 4 | 2 | even $`n`$ | 2 |
| 5, 7 | 1 | even $`n>100`$ | 1 |
| 6, 8 | 1 | all $`n>100`$ | 1 |

To deduce (1), if $`u>R/2`$ use reflection first to replace $`u`$ by $`R-u\ge v`$. The latter index differs from $`v`$ by $`n-s`$, an even number. Otherwise we compare directly. For $`b=4`$ the difference is even because $`s-e`$ is even. For $`b=3`$ all differences at least two are sums of twos and threes. If $`u=v+1`$ then $`2v+2=s`$ is a multiple of four, as needed. For $`b\ge5`$ with $`n\le100`$ the verifier computes the shifted polynomials directly, including the one exceptional product described above.

## Why finitely many checks prove the table

The [verifier](check_common.py) uses exact integers. Here is its full reduction. For $`0\le i\le\lfloor(b-1)/2\rfloor`$ let $`P_i(x)`$ be the coefficient at $`q^x`$ in

```math
 \frac{(-1)^i E_i(q,q^2,\ldots,q^b)}
 {\prod_{1\le d\le b,\ d\ne e}(1-q^d)},
```

where $`E_i`$ is the elementary symmetric polynomial. Set $`P_i(x)=0`$ for $`x\lt0`$. Expanding the numerator of $`(1-q^e)G(b,n)`$ gives

```math
 h(w)=\sum_i P_i(C-w-in) \quad (w\ge0).
```

Larger $`i`$ give nothing, including $`i=b/2`$ for even $`b`$ because then the numerator has zero constant term.

Use $`t=0`$ to denote reflection. Parameterize the domain by $`v,z\ge0`$ with

```math
 n=2v+2t+e+(b\bmod 2)+p z,\qquad
 p=\begin{cases}2& b\text{ odd or }b=4,\\1&\text{otherwise}.\end{cases}
```

For $`b=3`$ impose the two extra restrictions in its row. For $`b\ge5`$ temporarily allow small widths as well. Let $`A(v,z)`$ be the left side minus the right side in the indicated comparison. For all arguments $`w\le R/2`$ of $`h`$, the inputs to the displayed sum are nonnegative. For the reflected $`w=R-v`$ the same holds except possibly at $`i=(b-1)/2`$ when $`b`$ is odd. That term is identically zero there since $`w\ge n/2`$ and $`i>0`$.

Let $`L`$ denote the least common multiple of $`1,\ldots,b`$. All the rational functions defining $`P_i`$ are proper, since $`\deg E_i(q,\ldots,q^b)\le i(2b-i+1)/2\lt b(b+1)/2-e`$. By partial fractions their coefficients on nonnegative indices are sums of polynomials of degree at most $`b-2`$ multiplied by roots of unity of order dividing $`L`$ raised to the index. Roots of order greater than $`b/2`$ occur only as simple poles.

In either variable, form the forward difference of $`A`$ with step $`L`$. Since all inputs above are integral affine forms, this cancels every simple-pole term and reduces the polynomial degrees by at least one. Thus on each residue class of the two variables modulo

```math
 K=\mathop{\mathrm{lcm}}(1,\ldots,\lfloor b/2\rfloor)
```

each difference is a polynomial of total degree at most $`b-3`$ in the two nonnegative quotient variables. For $`b=3`$ take $`K=4`$ instead to keep the restrictions fixed. Both steps $`L=6`$ and $`K=4`$ preserve those restrictions.

The verifier checks that all mixed forward differences at the origin of each such polynomial, through total order $`b-3`$, are nonnegative. These are its Newton coefficients in the basis $`\binom{x}{i}\binom{y}{j}`$. Consequently both step-$`L`$ differences are nonnegative everywhere. It remains to evaluate $`A`$ on $`0\le v,z\lt L`$. For each negative value there the verifier checks $`b\ge5`$, $`n\le100`$ and nonnegativity at both successors $`(v+L,z)`$ and $`(v,z+L)`$. This proves the table on the full required domain and finishes the theorem.

Run from the repository root with Python 3.10 or newer.

```sh
python3 research/bressoud-goulden/check_common.py
```
