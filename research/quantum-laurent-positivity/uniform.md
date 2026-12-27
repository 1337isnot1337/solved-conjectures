# A linear threshold in the smaller multiplicity

In the [one-sided argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/one-side.md), the fixed side may itself grow. We use its notation and hypotheses, in particular the graded character, duality and numerical hard Lefschetz inputs. This is a local statement for [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042).

**Theorem.** There exists an absolute constant $`K`$ such that, for the two alphabets $`[2]_v,[3]_v`$ with multiplicities $`2A,3B`$, either order and either input type, at either parameter $`v^2,v^3`$, we have
```math
 (v^2-1+v^{-2})W\in\mathbb N[v^{\pm1}]
 \qquad\text{whenever}\qquad k\ge K\min(A,B).
```
Here $`k`$ is the positive integer in the two-alphabet formula. We do not give a numerical value of $`K`$.

## Reduction

Otherwise take a sequence of failures with $`k/\min(A,B)\to\infty`$. Repeatedly apply either [reflection](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/hook-extension.md) that reduces a multiplicity, stopping when
```math
 2A\le3kB,\qquad 2B\le2kA.
```
A nonpositive replacement gives zero output and so is impossible. The minimum does not increase. Both resulting counts tend to infinity by one-sided uniformity, since a bounded subsequence of either would contradict it after passing to a fixed value.

If $`A\le3B/2`$, set $`d=3,L=B,e=2,M=A`$. Otherwise set $`d=2,L=A,e=3,M=B`$. Thus $`a=dL`$ and $`b=eM`$ are the source and sink counts after possibly reversing the order. We have
```math
 2L\le kb,\qquad k/M\to\infty,\qquad
 \frac ML\le
 \begin{cases}
  3/2&d=3,\\
  2/3&d=2 .
 \end{cases}                                                \tag{1}
```
In particular $`\min(a,b)`$ is bounded below by a positive constant times $`M`$.

Use the same central exponent test, with $`r=\delta+t\le D/2`$. For the cut threshold $`C`$, the square completion in the one-sided proof bounds the two Vandermonde losses together by
```math
 (L/b+M/a)uw+1
```
on a cut of sizes $`u,w`$. Since $`L/b\le k/2`$, $`M/a=O(1)`$, and $`uw\ge\min(a,b)-1`$, this gives $`C\ge c_0 kM`$ for some absolute $`c_0>0`$ eventually. Thus we may restrict attention to
```math
 c_0 kM\le t\le \tfrac d2 L(kb-L),\qquad t/M^2\to\infty.    \tag{2}
```
The upper bound follows from $`D-2\delta=kab-dL^2-eM^2+1`$. It remains to show $`J_r\ge U_t`$ with the two quantities of the one-sided proof.

## A smaller loss at the sinks

Recall the partition $`\rho=(M+2,M-2)`$ for $`e=2`$, or $`\rho=(M+1,M,M-1)`$ for $`e=3`$. Set $`s=\sum_i\binom{\rho_i}2`$. We want the untwisted sink type $`\rho^T`$ in degree $`s`$. In this degree any monomial having a sink exponent greater than $`M+1`$ projects to zero in that type. Indeed every alternation in blocks of lengths $`\rho_i`$ kills it. A surviving monomial must have distinct exponents in each block and total degree $`s`$, so its exponents in each block must be exactly $`0,\ldots,\rho_i-1`$. All conjugates of the column antisymmetrizer together detect the entire type. One may use the polynomial ring before removing the mean, since taking the quotient by the mean preserves this isotypic projection and kills no copy in its first degree.

Consequently, in testing whether cut products meet the indicated subspace, every selected source exponent is at least $`w(k-M-1)`$ in any surviving term of sink degree $`s`$. Only the $`w`$ involved sink variables can absorb degree from that source. More explicitly, take the bidegree in source and sink variables before projecting, expand each cut term and then project to the sink type. Even though the ideal can mix bidegrees, every element of the ideal projects to a linear combination supported on the indicated large source exponents.

We can thus use (1) of the one-sided proof with the thresholds $`kw-s`$ replaced by $`wq`$, where $`q=k-M-1`$. This is the only change needed in the linear independence argument.

## Simultaneous prefix counts

Use $`\epsilon=1/100`$ and
```math
 m=\min\{L,\lfloor\sqrt{2(1-\epsilon)t/d}\rfloor\},\qquad
 h=\lfloor 2(1-\epsilon)t/(dm)\rfloor .
```
The box calculation in the one-sided proof uses only $`2L\le kb`$ and the upper bound of (2). It gives $`L+h\le(1-\epsilon/5)kb\lt qb`$ eventually, with the strict inequality following from $`M/k\to0`$.

In each block of length $`L`$ keep the first $`L-m`$ nonnegative integers and encode the remaining $`m`$ chosen exponents by a binary word of length $`m+h`$ with $`m`$ ones. At least a fraction $`1/(m+h)`$ of these words have density of ones at least $`m/(m+h)`$ on every nonempty prefix. Indeed subtract this density from every digit, then rotate immediately after a minimum of the cumulative sum. The total is zero, so this gives a valid rotation in every orbit.

Such a word has excess at most $`mh/2`$. In fact summing the prefix inequalities shows that its selected positions have sum at most the mean sum of a uniformly random subset. After prepending the forced ones, every prefix of the full interval has density at least $`L/(L+h)`$, by linear interpolation between the endpoint counts. Therefore a prefix of length $`wq`$ contains strictly more than $`wL/b`$ exponents when $`w\lt b`$, since $`L+h\lt qb`$. For a prefix longer than the interval use all $`L`$ exponents. This gives all the required inequalities without a union bound depending on $`b`$.

The excess calculation and numerical monotonicity from the one-sided proof now give
```math
 J_r\ge\frac{\binom{m+h}{m}^{d}}{(m+h)^d(t+1)} .              \tag{3}
```
The new denominator costs only $`O(\log(t+1))`$ on taking logarithms.

## Uniform estimates

Let $`P_j(t)`$ be the number of partitions of size at most $`t`$ into parts at most $`j`$. We have $`U_t\le P_L(t)P_M(t)`$. For every $`j`$ the box estimate gives
```math
 \log P_j(t)\le j\left(2+\log\left(\frac{t}{j^2}
                         +\frac12+\frac1{2j}\right)\right).
```
In particular $`\log P_M(t)=o(\sqrt t)`$ by (2).

When $`m\lt L`$, the unrestricted partition bound for $`P_L(t)`$ and the central binomial estimate in the one-sided argument apply unchanged. The logarithm of the lower bound in (3) has leading constant $`2\log(2)\sqrt{2d(1-\epsilon)}`$ on the scale $`\sqrt t`$, exceeding $`\pi\sqrt{2/3}`$.

Suppose $`m=L`$ and put $`x=t/L^2`$. On any subsequence with $`x`$ bounded, $`\log P_M(t)=o(L)`$. Thus the same strictly positive gap
```math
 2F(0.99x)-2-\log(x+1/2),\qquad
 F(y)=(1+y)\log(1+y)-y\log y ,
```
as in the one-sided proof suffices since $`x\ge1`$.

Finally, on a subsequence with $`x\to\infty`$, the box estimate gives
```math
 \log U_t\le (L+M)\log x+O(L).
```
Indeed $`M\log(L/M)`$ is bounded above by a constant times $`L`$. By (3) and $`\binom{L+h}{L}\ge(1+h/L)^L`$,
```math
 \log J_r\ge dL\log x-O(L+\log(t+1)).
```
The gap $`dL-(L+M)`$ is at least $`L/3`$ by (1). This proves the desired comparison, since $`\log(t+1)=o(L\log x)`$ on this subsequence. Every sequence has a subsequence of one of the stated kinds. Hence there is no sequence of failures as proposed.

The remaining range includes a fixed small arrow count with both vertex counts large. The proof needs a positive margin between $`L+h`$ and $`b(k-M-1)`$, which is unavailable there.
