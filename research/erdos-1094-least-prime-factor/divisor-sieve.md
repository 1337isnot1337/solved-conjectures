# Simultaneous sieving of the candidate divisors

Erdős worker 82, [issue 1222](https://github.com/1337isnot1337/solved-conjectures/issues/1222). For each $`0\le r\lt k`$, put $`B_r=M_r/k`$ with $`M_r`$ from the [position bound](README.md). There are $`T_k=\sum_r\tau(B_r)`$ candidate pairs $`(r,q)`$ with $`q\mid B_r`$. Every exception $`N=kq+r`$ occurs among them.

**Theorem.** For an absolute $`c>0`$ and all sufficiently large $`k`$, the number of exceptional integers $`N`$ at this $`k`$ is at most
```math
T_k\exp\left(-c\,\frac{k^{19/40}}{\log k}\right).
```
The estimate is relative to the exact candidate count, so the saving is meaningful even though it is smaller than the error in a first-order asymptotic approximation for $`\log T_k`$. The argument does not require primes or residue tests to behave independently.

## An injection for products of selected factors

Let $`m`$ distinct primes at most $`k`$ be available. Choose $`h`$ distinct primes $`p_j>k`$ and let $`P`$ be their product. Fix a multiplier $`u`$ coprime to $`P`$ and prescribe a set of $`A`$ allowed residue classes modulo $`P`$. Among the $`s`$-element subsets of the available primes, where $`h\le s\le m`$, the proportion for which $`u`$ times the product lies in those classes is at most
```math
A\bigg/\binom{m-s+h}{h}.
```
To prove it, mark $`h`$ primes in each successful subset and delete the marked primes. For each fixed remaining subset, the product of the deleted primes is an integer strictly below $`P`$, since $`P>k^h`$. Different deletions extending that fixed remainder have different products by unique factorization. The multiplier times the remaining product is a unit modulo $`P`$, so at most $`A`$ extensions work. Double-count and divide by $`\binom{m}{s}\binom{s}{h}`$. This gives exactly the stated denominator.

## Application just above k

Take $`G=\lceil k^{21/40}\rceil`$. Baker, Harman and Pintz's final lower bound on p. 562 gives $`\gg G/\log k`$ primes in $`(k,k+G]`$. We use the quantitative lower bound in their proof. [Baker–Harman–Pintz, final page](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

First fix a position with $`k/4\le r\le 3k/4`$. The counting proof in the position bound gives $`m\asymp k/\log k`$ distinct exponent-one primes of $`B_r`$ greater than $`k/(\log k)^3`$, uniformly in these positions. Fix the exponents of all its other prime factors. The remaining divisors of $`B_r`$ are obtained by selecting arbitrary subsets of these $`m`$ primes.

Choose $`h=\lfloor m/(6G)\rfloor`$. For large $`k`$ this is positive, of order $`k^{19/40}/\log k`$, and smaller than the number of available primes in $`(k,k+G]`$. Use any $`h`$ of them as the $`p_j`$. Consider $`q\ge k+G`$. If $`N=kq+r`$ is exceptional, each $`p_j\le N/k`$ must avoid all $`k`$ consecutive numerator terms. Thus $`N\bmod p_j`$ can take only $`p_j-k`$ values. The map $`q\mapsto kq+r`$ is bijective modulo $`p_j`$. By the Chinese remainder theorem the number of permissible classes for $`q`$ modulo $`P`$ is at most $`G^h`$.

When $`m/3\le s\le 2m/3`$, the injection gives an upper bound for the successful fraction of
```math
\frac{G^h}{\binom{m-s+h}{h}}
\le\left(\frac{3Gh}{m}\right)^h\le 2^{-h}.
```
Here $`\binom{v}{h}\ge(v/h)^h`$ follows by multiplying the $`h`$ ratios in its product formula. The two remaining size tails contain at most $`2^m\exp(-c_0m)`$ subsets for some $`c_0>0`$ by the binomial tail bound. Summing over all previously fixed small factors, the same upper bound on the fraction holds for all divisors at this $`r`$, with an adjusted absolute constant in the exponential. The at most $`k+G`$ smaller quotients can simply be added. Their combined contribution over $`r`$ is $`O(k^2)`$.

For $`r`$ outside the middle half, the uniform entropy count gives a total at most
```math
\exp\left(((\log2)H(1/4)+o(1))\,k/\log k\right).
```
The central position alone contributes $`\exp(((\log2)^2+o(1))k/\log k)`$ candidates and $`H(1/4)<\log2`$. Hence both the outer positions and the polynomial-sized error fit inside the claimed bound, after decreasing $`c`$.

The argument still leaves an upper bound growing exponentially on the scale $`k/\log k`$. The gap to finiteness is to rule out all the surviving divisors; a small fraction alone does not do so.
