# A fixed fraction of the way to the middle

**Theorem.** Let $`\lambda`$ be a nonrectangular partition of $`n\ge7`$. Write $`m=n-\max(\lambda_1,\lambda'_1)`$, and let $`f_j`$ count standard tableaux with major index $`j`$ above its minimum. Then

```math
 f_{k-1}\le f_k\qquad
 \left(1\le k\le\left\lfloor\frac{mn}{1000}\right\rfloor\right).
```

The bound is proportional to the degree of the polynomial, even for shapes with an arbitrarily long first row. The argument uses hook counts and integer inequalities. [Lean proves the theorem](HookUniform.lean) directly for the major-index distribution, using [the tableau and hook definitions](HOOK-GAPS.md) in the earlier proof. This is a partial result for [Billey, Konvalinka and Swanson, Conjecture 8.1](https://arxiv.org/pdf/1905.00975#page=24). The [proposed classification](CLASSIFICATION.md) already predicts the required comparisons outside its list of exceptions.

In the [tilted formulation](LARGE-TILT.md#1-kernels), every remaining comparison has $`nt\lt2000`$. Indeed the first-row formula below gives $`t(k-1/2)\le m`$ since each of the $`m`$ denominator factors contributes at most one to this scaled mean. If $`k\gt mn/1000`$, then $`k-1/2\ge k/2\gt mn/2000`$.

## Reduction

We can assume $`m\gt500`$ by the [initial interval through half the size](HOOK-GAPS.md). Transpose if necessary to have first row $`L=n-m`$ and remaining diagram $`\nu`$. We use the [hook formula and first-row cancellation](PROOF.md#setup)

```math
 F(z)=\sum_j f_jz^j
 =\frac{\prod_{i=1}^n(1-z^i)}{\prod_{x\in\lambda}(1-z^{h(x)})}
 =\frac{\prod_{s\in S}(1-z^s)}{\prod_{x\in\nu}(1-z^{h(x)})},
 \qquad S=\{L+i-\nu_i:1\le i\le m\},
```

with zeros padded. The degree is at most $`mn`$ and at least $`mn/4`$. Indeed, it counts pairs of cells in distinct rows and columns by summing the arm and leg lengths in the hook formula. Pairs meeting the first row alone give $`m(L-1)`$, enough for $`L\ge n/4+1`$. Otherwise $`L\le(n+3)/4`$. Each cell shares a row or column with at most $`2L-2`$ others, giving at least $`n(n-2L+1)/2\ge mn/4`$ such pairs. We seek nonnegative coefficients of $`(1-z)F`$.

If $`n\ge40m`$, the [long-row argument](LONG-PREFIX.md) proves the theorem. It keeps all numerator degrees above $`n-2m`$ in an auxiliary product. For the rest let $`n\lt40m`$ and set

```math
 P=\min\{m,\lfloor n/7\rfloor\}.
```

Use the degree list $`B`$ consisting of two copies of $`1,\ldots,P`$. For shapes on two rows or two columns, delete one copy of $`d=L-m+1`$ if $`d\le P`$. Thus either there is no deletion, or $`2\le d\le P`$.

The [two-copy count](TWO-COPIES.md) shows that for any gap set in $`[1,P]`$ the number of hooks in that set is at least the number of members of $`B`$ in the set. Apply the [regular sequence criterion for lists](LARGE-TILT.md#3-the-first-177-comparisons), [proved here in Lean](HookListSystem.lean). This gives a series $`C`$ with nonnegative coefficients such that

```math
 C(z)=\frac{\prod_{j\in B}(1-z^j)}{\prod_{x\in\lambda}(1-z^{h(x)})},
 \qquad (1-z)F(z)=C(z)A(z),\qquad
 A(z)=\frac{\prod_{P\lt j\le n}(1-z^j)}
            {\prod_{2\le j\le P,\ j\ne d}(1-z^j)}.
```

In the two-line case keep $`d=L-m+1`$ even when it exceeds $`P`$. Otherwise set $`d=0`$. We have $`P\ge71`$, and if $`d\ne0`$ then $`P\ge142`$ since $`n\ge2m`$. We prove that $`A`$ has nonnegative coefficients through $`P^2/20`$. This suffices when $`P=m`$ by $`n\lt40m`$. Otherwise $`49P^2\ge(n-6)^2\ge mn`$ since $`L\ge\sqrt n\gt12`$.

## The coefficient transfer

Put $`a_k=[z^k]A(z)`$. For $`i\ge1`$ define

```math
 D_i=\sum_{\substack{h\mid i\\h\ne1,d}} h,\quad
 c_i=\sum_{\substack{h\mid i\\2\le h\le P,\ h\ne d}}h
      -\sum_{\substack{h\mid i\\P\lt h\le n}}h,\quad
 b_i=w(i)D_i,\qquad
 w(j)=1+[j\le P].
```

The constant terms of $`b,c`$ are zero. [Logarithmic differentiation](HookLogarithm.lean) gives $`ka_k=(c*a)_k`$, where $`*`$ denotes convolution. For $`i\le P`$ we have $`b_i=2c_i`$. For $`i\gt P`$ put $`V_i=\sum_{h\mid i,\ h\gt P}h`$. Removing degrees beyond $`n`$ from the sum in the subtraction can only increase $`c_i`$. Each of the divisors in $`V_i`$ has a distinct complementary divisor at most $`i/P`$. Thus [the loss satisfies](HookWindowKernel.lean)

```math
 P(2b_i-4c_i)\le 6P V_i\le6i^2.
```

Below we show

```math
 5(b*b)_i\ge 6Pi^2\qquad(i\gt P). \tag{1}
```

For $`K=\lfloor P^2/20\rfloor`$, it follows that $`(b*b)_i\ge4K(2b_i-4c_i)`$ for every $`i`$. Use [induction](HookConvolution.lean) through $`K`$ to prove $`a_k\ge0`$ and $`0\le (b*a)_k\le4ka_k`$. The base case uses $`a_0=1`$. At step $`k\ge1`$ use the earlier inequalities in both directions to get

```math
 4K\big(2(b*a)_k-4ka_k\big)
 \le (b*b*a)_k \le 4K(b*a)_k .
```

All terms on the right of the first inequality involve only earlier indices of $`a`$ since $`b_0=c_0=0`$. Rearranging proves the induction step. [The transfer](HookWindowTransfer.lean) and [the hook count](HookPairTransfer.lean) now yield [the quadratic bound](HookQuadratic.lean).

### A weighted divisor sum

Fix $`i\gt P`$. Put $`T(j)=j(i-j)w(j)w(i-j)`$ and $`W=\sum_{j=0}^i T(j)`$. For $`J(r)=\sum_{j=0}^r j(i-j)`$ we have $`6J(r)=r(r+1)(3i-2r-1)`$. If $`i\le2P`$ then $`W=4J(P)`$. Otherwise $`W=J(i)+2J(P)`$. In either case

```math
 6W\ge4Pi^2.
```

In the first case [subtracting](HookWindow.lean) leaves $`4P((i-P)(2P-i)+3i-3P-1)`$. In the second case it leaves $`(i-2P)((i-P)^2+P^2+6P-1)+P(6P-4)`$.

For any positive integer $`h`$ we have

```math
 h\sum_{\substack{0\le j\le i\\h\mid j}} T(j)\ge W-hi^2.
```

Indeed $`w(j)w(i-j)`$ is the sum of four indicators corresponding to the whole interval, the two restrictions $`j\le P`$ and $`i-j\le P`$ separately and their intersection. On each interval [expand](HookLevels.lean)

```math
 j(i-j)=\sum_{0\le l\lt\min(j,i-j)}(i-2l-1).
```

At each level the indices form an interval. The number of multiples of $`h`$ in the interval is at least its cardinality divided by $`h`$ minus one. The sum of the level weights is at most $`i^2/4`$, so [adding the four estimates](HookSampling.lean) gives the bound.

Let $`X_h`$ count the contribution to $`(b*b)_i`$ from choosing divisors $`j/h`$ of $`j`$ and $`i-j`$ of $`i-j`$, with both deletions respected. Before division by $`h`$ the loss from excluding one is at most $`4i(h+1)`$ at $`j=h,i-1`$. The extra deletion at $`j=hd,i-d`$ costs at most $`2i^2`$. Write $`\epsilon=[d\ne0]`$ using $`d=0`$ when the shape has more than two rows and columns. Thus [each slice](HookSlices.lean) gives

```math
 X_h\ge \frac{W}{h^2}-\frac{(1+2\epsilon)i^2+4i(h+1)}{h}.
```

Retain these terms for $`1\le h\le5`$ and their reflections, counting $`h=1`$ once. The choices are distinct since for $`h\gt1`$ just one divisor is the full index. With $`u_1=1`$ and $`u_2=\cdots=u_5=2`$, [the five-divisor bound](HookFiveDivisors.lean) is

```math
 (b*b)_i\ge \sum_{h=1}^5 u_h X_h
 \ge \frac{3469}{1800}W-\frac{107}{30}(1+2\epsilon)i^2-\frac{754}{15}i.
```

This implies (1) since $`i\gt P`$ and $`229P/2700\ge107(1+2\epsilon)/30+754/(15P)`$ for $`P\ge71`$ when $`\epsilon=0`$ and $`P\ge142`$ otherwise.

## Verification and credit

From the repository's `lean/` directory with its pinned Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` run

```sh
lake env bash ../research/bks-tableau-unimodality/verify_uniform.sh
```

The [script](verify_uniform.sh) builds 76 modules in a fresh directory with warnings as errors. It checks four explicit statements covering the two-copy bound, the quadratic bound and both the restricted and uniform intervals through $`\lfloor mn/1000\rfloor`$. It inspects the dependencies on axioms of 151 public results in the 41 new modules and runs `leanchecker` on all 76. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The degree estimates and translation into the tilt parameter are written deductions. They are unnecessary for the Lean comparison theorem. No independent human review is claimed.

The optional command `python3 -B check_quadratic.py` in this directory checks 3,519 shape and gap set pairs, 5,836 consecutive comparisons on nine shapes and 4,386 positive indices in five comparison products. For the long-row argument the [script](check_quadratic.py) also checks seven divisor convolutions and 40,080 positive indices in a product with all 2,002 numerator factors active. These checks use the earlier hook, gap and expansion routines. They are separate from the proof.

The [transfer through 177](LARGE-TILT.md#3-the-first-177-comparisons), [counting argument with rooks](HOOK-GAPS.md#a-counting-proof-with-rooks) and [growth estimate for restricted partitions](LONG-LINE.md#growth-of-restricted-partitions) are the starting points. The [project credits](README.md#source-and-status) identify the work of OpenAI Codex and Claude for Cinna Davis. Clear1nsight used OpenAI Codex for the extensions here. The argument leaves the comparisons beyond the interval and verification of the full classification open.
