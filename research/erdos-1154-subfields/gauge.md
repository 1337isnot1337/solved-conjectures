# Subfields from a single Hausdorff gauge

Use Cantor space $`2^\omega`$ with distance $`2^{-m}`$ for sequences with exactly $`m`$ common initial bits. Define a Hausdorff gauge by

```math
 g(2^{-m})=\frac{1}{\log_2(m+2)}\quad(m\ge0),\qquad g(0)=0,
```

interpolating linearly. Let $`\lambda`$ be the least size of a set of positive Hausdorff $`g`$-measure there. This cardinal is uncountable, and at most the least size of a set of positive Hausdorff dimension, since $`g(r)`$ eventually dominates every positive power of $`r`$.

**Theorem.** Suppose $`X\subseteq 2^\omega`$ has Hausdorff dimension one and $`|X|\le\lambda`$. For every $`0\lt s\lt1`$ there is an algebraically independent set $`A\subseteq[0,1]`$ of size $`|X|`$ with

```math
 \dim_{\rm H} A=\dim_{\rm H}\mathbb Q(A)=s.
```

In particular this answers both parts of [Erdős 1154](https://www.erdosproblems.com/1154) under the stated hypothesis. Use $`\mathbb Q`$ and $`\mathbb R`$ at the endpoints. The proof works in ZFC but does not establish that the hypothesis always holds.

## Predicting coefficients

For any $`Y\subseteq2^\omega`$ of size below $`\lambda`$, there are finite binary strings $`\sigma_j`$, $`j=1,2,\ldots`$, such that every member of $`Y`$ extends infinitely many of them and

```math
 \frac{\log_2(|\sigma_j|+2)}{j}\longrightarrow\infty .
```

Indeed, for every positive integer $`k`$, cover $`Y`$ by cylinders of total $`g`$-cost less than $`2^{-k}`$. A nonsingleton in Cantor space lies in a cylinder of the same diameter, and countably many singletons can be covered at arbitrarily small cost. Combine these covers, retaining repetitions, and list in order of nondecreasing length. For nonempty $`Y`$ this is an infinite list and each bounded length occurs only finitely often. The costs $`a_j=g(2^{-|\sigma_j|})`$ form a nonincreasing summable sequence. Thus $`ja_j\to0`$, by bounding half this quantity by the tail from $`\lceil j/2\rceil`$. The empty case is immediate.

Fix a subfield $`F\subseteq\mathbb R`$ of size below $`\lambda`$. Code the following objects by binary sequences.

* For each real in $`[0,1]`$ algebraic over $`F`$, use a zero followed by a binary expansion of that real.
* For each nonconstant rational function in $`F(T)`$, choose a numerator and a denominator of degree at most $`d`$, with all coefficients in $`[-1,1]`$ after division by a common positive integer. Use a one, then $`d`$ ones and a zero, then the interleaved expansions of these $`2(d+1)`$ coefficients after sending $`[-1,1]`$ affinely to $`[0,1]`$.

Use all ones for the expansion of one. Apply the prediction result to this collection of at most $`|F|`$ codes. Complete each $`\sigma_j`$ by zeros and decode according to the two formats. Useless predictions may be ignored. For any fixed integer $`B>1`$, put $`n_j=B^j`$. Whenever a fixed code extends $`\sigma_j`$, for all sufficiently large such $`j`$ its tag and degree, if present, are correct and every predicted coordinate differs from the true one by at most $`2^{-2n_j}`$. In fact $`|\sigma_j|/B^j\to\infty`$ and only a fixed number of streams are interleaved for this code.

## Free digits for the field operations

For $`n\ge1`$ set $`p(n)=\lfloor sn\rfloor`$, $`q(n)=p(n)+\lceil\sqrt n\rceil`$, and

```math
 G=\{y\in\mathbb R:\operatorname{dist}(y,2^{-q(n)}\mathbb Z)
             \lt n2^{-n}\text{ for infinitely many }n\}.
```

In any bounded interval the $`n`$th cover uses $`O(2^{q(n)})`$ intervals of length $`2n2^{-n}`$. The costs are summable for every exponent greater than $`s`$, so $`\dim_{\rm H}G\le s`$.

Fix $`B`$ with $`sB>1`$, and $`x\in X`$. We construct $`u\in[0,1]`$ transcendental over $`F`$ with $`h(u)\in G`$ for every nonconstant $`h\in F(T)`$. Choose an arbitrary first bit, so $`n_0=1`$. At stage $`j\ge1`$ write $`n=n_j`$. Put the next unused bits of $`x`$ into positions $`n_{j-1}+1`$ through $`p(n)`$, allowing an empty range. This fixes a closed dyadic interval $`I`$ of length $`2^{-p(n)}`$. We may choose any closed dyadic subinterval of depth $`n`$ in $`I`$ by filling in the remaining bits of the block.

For a predicted algebraic real $`a`$, choose a subinterval disjoint from $`[a-2^{-2n},a+2^{-2n}]`$ if possible. For a predicted pair of polynomials defining $`H`$, choose a subinterval on which its denominator is nonzero and

```math
 \operatorname{dist}(H(v),2^{-q(n)}\mathbb Z)\lt (n/2)2^{-n}
```

for every point $`v`$ of the subinterval, if possible. If the prediction fails or the choice is impossible, take any subinterval.

The nested intervals determine $`u`$. Every algebraic real over $`F`$ in the unit interval was correctly predicted within $`2^{-2n}`$ at arbitrarily late stages. The two end subintervals of $`I`$ are eventually farther apart than $`2\cdot2^{-2n}`$. Hence each such real was excluded. In particular $`u`$ has a unique binary expansion.

Now fix one of the true rational functions $`h=P/Q`$. We have $`Q(u)\ne0`$ and $`h'(u)\ne0`$ by transcendence and nonconstancy. On a closed neighborhood of $`u`$ the denominator is bounded away from zero and so is the absolute derivative. Along the infinitely many successful code predictions, for all sufficiently large stages the predicted functions $`H`$ are defined throughout this neighborhood and satisfy there

```math
 0<c\le |H'|\le C,\qquad |H-h|\le C2^{-2n}
```

with fixed positive constants. This follows from the quotient and derivative formulas and the fixed degree. The corresponding intervals $`I`$ are eventually in this neighborhood. The length of $`H(I)`$ is at least $`c2^{-p(n)}`$, greater than the grid spacing $`2^{-q(n)}`$ for large $`n`$. Any depth-$`n`$ subinterval in $`I`$ containing a preimage of a grid point satisfies the requested bound when $`n>2C`$. Thus the construction succeeds on these predictions. The error $`C2^{-2n}`$ fits in the unused half of the tolerance, giving $`h(u)\in G`$.

## Combining the generators

Enumerate all pairs $`(B,x)`$ as above in the initial ordinal of $`|X|`$. Choose one generator $`u_{B,x}`$ per pair, taking $`F`$ to be generated over $`\mathbb Q`$ by all earlier choices. Each earlier field has cardinality below $`\lambda`$, including when $`\lambda`$ is singular. This uses only that each expression involves finitely many generators. The resulting set $`A`$ is algebraically independent. Every nonrational element of $`\mathbb Q(A)`$ is a nonconstant rational expression in its last necessary generator over the earlier field. Hence $`\mathbb Q(A)\subseteq\mathbb Q\cup G`$.

For fixed $`B`$, the positions of the encoded bits of $`x`$ depend only on $`B,s`$. If $`k(m)`$ counts those among the first $`m`$ positions, then

```math
 \liminf_{m\to\infty} \frac{k(m)}m
 =\lim_{j\to\infty}\frac{\sum_{i=1}^{j}(\lfloor s B^i\rfloor-B^{i-1})}{B^j}
 =\frac{sB-1}{B-1}.
```

In each block the fraction first increases and then decreases, so its minimum is at an endpoint. For any $`0\lt a\lt(sB-1)/(B-1)`$, a dyadic cover of the generators at this $`B`$ by intervals of sufficiently large depths $`m`$ gives a cover of $`X`$ by cylinders of lengths $`k(m)\ge am`$. There are no dyadic endpoint ambiguities for the generators. Ordinary intervals can be covered by at most two dyadic intervals of comparable size. Since $`\dim_{\rm H} X=1`$, the generators at this $`B`$ have dimension at least $`a`$. Let $`B`$ tend to infinity to obtain the lower bound $`s`$.

## Scope of the hypothesis

A set of size less than $`\operatorname{cov}(\mathcal M)`$ has Hausdorff $`g`$-measure zero. Indeed, fix lengths $`l_j`$ with summable $`g(2^{-l_j})`$ and $`l_j\ge1`$. In the product of the finite sets of strings of these lengths, predicting a given point infinitely often is comeager, since any finite specification leaves fresh coordinates. Fewer than $`\operatorname{cov}(\mathcal M)`$ such requirements can be met in this Cantor space. The tails of the resulting cover prove the assertion. Thus $`\operatorname{cov}(\mathcal M)\le\lambda`$.

By [Goto, Section 2](https://arxiv.org/abs/2611.29506v1), the least size of a positive-dimensional subset of Cantor space is the least size of a set of positive Hausdorff $`t`$-measure for each $`0\lt t\lt1`$. A countable union for $`t\uparrow1`$ then has dimension one. Equivalently, the hypothesis here is that the uniformity of the $`g`$-null ideal equals the uniformity of the ideal of sets of Hausdorff dimension zero. The present proof does not compare these two uniformities in the other direction.
