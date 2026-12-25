# Recurrences for finite prefixes of additive representation counts

OpenAI Codex and Cinna Davis, 25 December 2026. Research note for [Erdős 28](https://www.erdosproblems.com/28), [ProofAtlas 336](https://www.proofatlas.ai/open-problems/#problem-erdos-turan-conjecture-on-additive-bases) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). Written argument, no formal verification or priority claim.

Let $`h\ge2`$ and let $`r(n)`$ count ordered representations of $`n`$ as the sum of $`h`$ elements of $`A\subseteq\mathbb Z_{\ge0}`$, allowing repetitions. Suppose

```math
 1\le r(n)\le B\quad(n\ge n_0).
```

**Theorem.** Choose any integer $`k\ge2`$ with $`\binom h{\lfloor h/2\rfloor}^{k}>B`$ and put

```math
 \varepsilon=\frac{1}{4hk(k-1)2^{k-1}}.
```

For every sufficiently large $`N`$ and every prime $`p`$, if $`P,Q\in\mathbb F_p[z]`$, $`Q(0)\ne0`$ and

```math
 Q(z)\sum_{n=0}^{N-1} r(n)z^n\equiv P(z)\pmod{z^N},
 \qquad d=\max(\deg P,\deg Q),
```

then $`d\gg_{h,B,k} N^\varepsilon`$. The threshold for $`N`$ can also depend on $`n_0`$. In particular the order of a homogeneous linear recurrence valid from its order through the end of the prefix has this lower bound. Indeed take $`Q=1-\sum_{j=1}^d c_j z^j`$ for recurrence coefficients $`c_j`$. A bound on a recurrence starting later must also account for the starting index through $`\deg P`$. The prime and the polynomials can all depend on $`N`$. Reduction modulo a prime divisor gives the same result for an integral recurrence modulo any integer greater than one.

For pairs one may take the least $`k\ge2`$ with $`2^k>B`$. The theorem is conditional on the bounded-count hypothesis. It does not decide whether such a basis exists.

The [earlier finite grammar argument](https://github.com/1337isnot1337/solved-conjectures/blob/8ad8d39396ae36a829114de09c76ed19591aba0f/research/erdos-turan-additive-basis/FINITE-PREFIX-COMPLEXITY.md) studied descriptions of the digits of elements of $`A`$. Here we start with a recurrence for the **counts**. The tools are classical. We use the section operators from [Adamczewski and Yassawi, Section 2.1](https://arxiv.org/pdf/1906.08703#page=3) and the complete multipartite hypergraph estimate of [Erdős, Theorem 1](https://users.renyi.hu/~p_erdos/1964-13.pdf#page=2), proving the form needed below. [Bell, Hare and Shallit](https://arxiv.org/abs/1710.08353) characterize automatic sets that are additive bases of some order. Our finite argument allows a different linear description at every length.

## 1. Translating and choosing a radix

Let $`a=\min A`$. Then $`ha\le n_0`$ by coverage at $`n_0`$. Let $`U=A-a`$ and $`F(z)=\sum_{u\in U}z^u`$, so $`F(0)=1`$. Since the original series is $`z^{ha}F^h`$, the numerator is divisible by $`z^{ha}`$ for $`N>ha`$. Replace it by the quotient, still denoted by $`P`$. With $`X=N-ha`$ we now have

```math
 F^h\equiv P/Q\pmod{z^X},\qquad P(0)=Q(0)\ne0.
```

The ordered counts for $`U`$ satisfy the same bounds at least for $`n\ge t:=\max(1,n_0)`$. Put $`Y=\lfloor X/h\rfloor`$.

First suppose $`p>Y^{1/(2hk)}`$, so $`p>h`$ for sufficiently large $`N`$. Write $`\partial=z\,d/dz`$. Differentiating the congruence and using the invertible constant terms gives

```math
 hPQ\,\partial F\equiv(Q\,\partial P-P\,\partial Q)F\pmod{z^X}.
```

For each $`u\in U`$ with $`0<u\le Z:=\min(Y,p-1)`$ this forces a preceding member in $`[u-2d,u)`$. Otherwise comparing coefficients at $`u`$ gives $`hP(0)Q(0)u=0`$ in $`\mathbb F_p`$, a contradiction. Coverage of $`Z`$ forces a member at least $`Z/h`$ and at most $`Z`$. But $`|U\cap[0,Z]|\le t+(B(hZ+1))^{1/h}`$, by counting all ordered sums from $`U\cap[t,Z]`$. Chaining the gaps down to zero gives

```math
 2d\big(t+(B(hZ+1))^{1/h}\big)\ge Z/h .
```

Thus $`d\gg_{h,B} Z^{1-1/h}\gg_{h,B} Y^{(1-1/h)/(2hk)}`$, which suffices. This argument also gives $`d\gg_{h,B} N^{1-1/h}`$ in characteristic zero by taking $`Z=Y`$.

For the rest assume $`p\le Y^{1/(2hk)}`$. Factor $`h=b\ell`$ with $`b`$ a power of $`p`$ and $`p\nmid \ell`$. We can replace $`F^h`$ by $`F^\ell`$ and retain a congruence through $`z^{Y-1}`$ with both degrees at most $`d`$. Indeed $`F^h=F(z^b)^\ell`$ by Frobenius. Multiply the congruence by $`Q^b=Q(z^b)`$ and select exponents divisible by $`b`$, dividing those exponents by $`b`$. The right side before selection is $`P Q^{b-1}`$ of degree at most $`bd`$. Denote the resulting numerator again by $`P`$. Its constant term still equals $`Q(0)`$.

Take $`q=p^s`$ with $`1\le s\le h`$ and $`q\equiv1\bmod\ell`$, using Euler's theorem or $`s=1`$ when $`\ell=1`$. Let

```math
 m=q^j,\qquad j=\left\lfloor\frac{\log_q Y}{k}\right\rfloor.
```

Then $`m^k\le Y`$ and $`m\ge Y^{1/k}/q\ge Y^{1/(2k)}`$.

## 2. Linear descriptions of the digits

For $`0\le i<q`$ let $`\Lambda_i`$ send $`\sum_n u_n z^n`$ to $`\sum_n u_{qn+i}z^n`$. Then $`\Lambda_i(H(z^q)G(z))=H(z)\Lambda_iG(z)`$. Write $`v=(q-1)/\ell`$. For any polynomial $`S`$ of degree at most $`d`$ we have

```math
 F(z)\frac{S(z)}{P(z)}
 \equiv\frac{F(z^q)}{P(z^q)}\,S(z)P(z)^{q-1-v}Q(z)^v
 \pmod{z^Y}.
```

This uses $`F(z^q)=F(z)^q`$ and $`F^\ell\equiv P/Q`$. The maps

```math
 S\longmapsto\Lambda_i\left(S P^{q-1-v}Q^v\right)
```

are linear and preserve the space of polynomials of degree at most $`d`$, since the degree before selection is at most $`qd`$. Starting with $`S=P`$, these maps read the $`jk`$ base-$`q`$ digits of $`n<m^k`$ from least to most significant, with zero padding. The output $`S(0)/P(0)`$ is $`{\bf1}_{n\in U}`$. Indeed each application switches to the appropriate section of $`FS/P`$ up to the available precision. A congruence through the first $`q^u`$ coefficients retains at least $`q^{u-1}`$ coefficients after one section, and we start with at least $`q^{jk}`$.

Group the digits into $`k`$ consecutive blocks of $`j`$ digits, of values in $`[0,m)`$. For block $`i`$, make a matrix whose columns index its values and whose rows index the remaining digits. The entries are the indicator of $`U`$. Its rank over $`\mathbb F_p`$ is at most $`(d+1)^2`$, or $`d+1`$ for either end block. Indeed each column uses a single composite operator on a space of dimension $`d+1`$. Every row applies an input vector and output functional to that operator. At an end, the input or the output is fixed.

## 3. A forbidden product of two-element sets

Keep only $`U\cap[t,m^k)`$, writing $`E`$ for its set of block tuples. Deleting the smaller members increases each matrix rank by at most $`t`$, as each deletion changes one entry. For large $`N`$, coverage of $`[t,m^k)`$ gives

```math
 |E|\ge(m^k-t)^{1/h}-t\ge\tfrac12m^{k/h}.
```

Write $`C_i`$ for the projection of $`E`$ to block $`i`$. Each row of the corresponding matrix has at most $`(Bhm)^{1/h}`$ ones. In fact the represented integers in that row differ only in one block. Their ordered $`h`$-fold sums take at most $`h(m-1)+1`$ values, all at least $`t`$, with at most $`B`$ representations each. The union of the supports of any row basis contains every nonzero column. Taking the product over the blocks gives

```math
 \prod_i |C_i|
 \le (Bhm)^{k/h}(d+1+t)^2((d+1)^2+t)^{k-2}
 \le (Bhm)^{k/h}(d+1+t)^{2k-2}.
```

We also have $`m\le h(|C_i|+t)^h`$ for every $`i`$. Each of the $`m`$ digits in that block occurs in a target in $`[t,m^k)`$, since each occurs $`m^{k-1}>t`$ times in the full range. Such a digit is determined by the $`h`$ operand digits and a carry in $`\{0,\ldots,h-1\}`$. At most $`t`$ other digits can come from the deleted elements. In particular $`|C_i|\gg_h m^{1/h}`$ once $`N`$ is large.

The set $`E`$ contains no product of two distinct choices in every block. If it did, in each block choose independently which $`\lfloor h/2\rfloor`$ of the $`h`$ ordered operands take the second value, giving the others the first. The integer sum is the same for all choices, and the resulting ordered representations are distinct. Their number exceeds $`B`$.

For clarity, let $`\rho=|E|/\prod_i|C_i|`$. Sample independent uniform values from the $`C_i`$, twice with replacement in each of the first $`k-1`$ coordinates and once in the last. The probability that all $`2^{k-1}`$ tuples lie in $`E`$ is at least $`\rho^{2^{k-1}}`$. Indeed duplicating one coordinate replaces a conditional probability by its square before averaging over the other coordinates, so the probability is at least the square of the previous one. If no coordinate was duplicated with equal values, there can be at most one choice of the last coordinate for which all tuples lie in $`E`$, by the forbidden product. Thus

```math
 \rho^{2^{k-1}}\le\sum_i\frac1{|C_i|}\ll_{h,k}m^{-1/h}.
```

Combining with $`\rho\gg_{h,B,k}(d+1+t)^{-(2k-2)}`$ gives

```math
 d+1+t\gg_{h,B,k} m^{1/(h(2k-2)2^{k-1})}
 \ge Y^{1/(4hk(k-1)2^{k-1})}.
```

Here $`Y\asymp_h N`$ for large $`N`$. Increasing the threshold to absorb $`1+t`$ proves the theorem.

**Qualitative consequence.** For every prime $`p`$ the representation series modulo $`p`$ would even be transcendental over $`\mathbb F_p(z)`$. Otherwise $`F`$ would be algebraic by $`z^{ha}F^h=\sum r(n)z^n`$. By [Christol's theorem and its section formulation](https://arxiv.org/pdf/1906.08703#page=3), the sections in base $`p`$ of $`F`$ span a fixed finite-dimensional space invariant under all the digit maps. The rank argument of Sections 2–3 then contradicts the bound just derived with $`q=p`$ fixed and $`j\to\infty`$. This last consequence also follows from the earlier fixed-language obstruction and Christol's theorem. The prefix estimate above is quantitative and uniform in the prime.

Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and the original sources.
