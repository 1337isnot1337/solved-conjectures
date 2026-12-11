# Borwein–Choi with large odd prime factors at every binary height

This is a partial result for [Conjecture 4.1 of Borwein and Choi](https://www.sfu.ca/~schoia/paper/cyclo1.pdf#page=13). It uses results of [Kevin Fathi, 4 December 2026](https://doi.org/10.5281/zenodo.24850536), denoted by F below, and a [lemma on signs of rational sines](sines.md).

## Statement

For an odd integer $`M>1`$ put

```math
 R(M)=\prod_{p^e\parallel M}(2e+1),\qquad H(r)=(1024r)^{256r}.
```

Products over $`p`$ use primes. The number $`R(M)`$ counts ordered coprime divisor pairs, allowing the divisor one.

**Theorem.** If every prime factor of $`M`$ exceeds $`H(R(M))`$, the Borwein–Choi classification holds at every length $`2^t M`$, $`t\ge0`$. Equivalently, every polynomial with sign coefficients of that length and all roots of unity can be written

```math
 P(x)=\pm\prod_{j=1}^s G_{p_j}\!\left(\varepsilon_j x^{p_1\cdots p_{j-1}}\right),
 \qquad G_p(x)=1+x+\cdots+x^{p-1},
```

with primes of product $`2^t M`$ and signs $`\varepsilon_j`$. The empty product of strides is one. The converse follows by expansion in mixed-radix digits.

In particular, for each $`k`$ this holds whenever the odd part has at most $`k`$ prime factors counted with multiplicity, all above $`H(3^k)`$, since $`2e+1\le3^e`$. There is no absolute cap on $`k`$ or on the binary height.

The threshold is very large. The argument gives a more local obstruction. It limits the actual denominators of an exceptional configuration in terms of the number of remaining sine factors, independently of the primes elsewhere in the length. The unrestricted conjecture is open.

## Reducing a failure to an odd gcd class

Call the displayed products standard. Induct on length, with the constant polynomial as the initial case. The odd case follows from [Borwein and Choi](https://www.sfu.ca/~schoia/paper/cyclo1.pdf), powers of two from the digit classification in F, §1, and lengths twice an odd integer from F, Theorem 3.1. Normalize by changing the overall sign and replacing $`x`$ by $`-x`$ if needed, so the constant and linear coefficients are both one. These operations preserve standardness.

Suppose $`N=2^t M`$, $`t\ge2`$, and the normalized word is a counterexample with no shorter counterexample dividing its length. A constant first block of prime length $`p`$, meaning $`P(x)=G_p(x)B(x^p)`$, is impossible. The quotient is again a sign polynomial with roots of unity and the numerical hypothesis passes to divisors. This also explains how to use the next reduction for an arbitrary normalized word without such a block.

Here are the inputs from F with their roles. We give the details converting from jump positions to the pairs used in the proof.

* By Lemma 1.1, the boundary $`(1-x)P(x)`$ has the form $`(1-x^N)\prod_{j\mid N}((1-x^j)/(1+x^j))^{\lambda_j}`$. An index is active if $`\lambda_j`$ is odd. Let $`S`$ consist of the odd active indices. Write $`A`$ for **all** active indices, including $`N`$ if active.
* By Theorems 2.1 and 2.3 the case without a first block has nonempty odd support and even odd-index parity. Put $`w(k)=\sum_{a\in S,\ a\mid k}1\bmod 2`$ and $`U=\{e\mid M:w(e)=1\}`$. An odd jump occurs at each member of $`U`$. This set is nonempty since the first nonzero odd Euler exponent gives a jump. The lower boundary $`C(y)`$ is the square root normalized at zero defined by $`C(x^2)^2=D_0(x)D_0(-x)`$ for $`D_0=(1-x)P`$. Its Euler exponents are $`\lambda_{2j}`$. By Lemma 2.2 its interior coefficients have magnitude zero or two, with the latter occurring precisely when $`\sum_{j\mid k}\lambda_{2j}`$ is odd at the given position $`k`$.
* Let $`B`$ consist of these occupied interior positions of $`C`$ together with $`N/2`$. Put $`h=\min_{e\in U,\,k\in B}\gcd(e,k)`$. By Theorem 3.3 and normalization, $`h>1`$. Theorem 3.13 says either $`h\mid315`$ or some two members of $`U`$ have gcd less than $`h`$. In the second alternative their gcd divides $`2h-d`$ for an integer $`h<d<2h`$.

Assume at this step only that $`\gcd(M,105)=1`$, so the first alternative is impossible. Every member of $`U`$ is divisible by a member of $`S`$ and conversely, by divisor inversion over the field of two elements. Hence there are distinct $`a,b\in S`$ with $`\gcd(a,b)<h`$. Indeed, choose divisors from $`S`$ of the two members of $`U`$ above. No member of $`S`$ can be below $`h`$, by using the lower endpoint and a divisor in $`U`$.

Take the **numerically smallest** gcd $`g`$ of two distinct members of $`S`$. An odd active index and an even active index have gcd at least $`h`$. To see this, an odd active index contains a divisor from $`U`$. Each even active $`2j<N`$ has a member of $`B`$ dividing $`j`$, again by divisor inversion. The endpoint also has this property. Two even indices have even gcd. Thus the only pairs from $`A`$ with gcd dividing $`g`$ are the odd pairs of gcd exactly $`g`$. No member of $`A`$ divides $`g`$.

## How the parity equation supplies the phases

Form the nonempty set of unordered pairs

```math
 \mathcal E=\{\{a/g,b/g\}: a,b\in S,\ a\lt b,\ \gcd(a,b)=g\}.
```

These have coprime odd entries greater than one. Write $`r_{u,v}(k)`$ for the number of representations $`k=iu+jv`$ with positive integers $`i,j`$. The parity equation of F, Lemma I.21 and (I.9), gives

```math
 \sum_{\{u,v\}\in\mathcal E}r_{u,v}(k)\equiv0\pmod 2
 \quad\text{whenever }\gcd(k,2N/g)=1,\quad k>0.
```

Indeed the signed boundary jumps at $`gk`$ and $`g`$ are both zero, since the active indices are divisors of $`N`$ and none divides $`g`$. The lemma compares the two sums of pair counts modulo two. Only the indicated pairs can represent $`gk`$ and none represents $`g`$.

For an odd modulus $`u`$, let $`[z]_u`$ be the least nonnegative residue. For distinct coprime odd $`u,v>1`$ and odd $`k`$ coprime to both, F, Lemma I.22, gives

```math
 r_{u,v}(k)\equiv [v^{-1}k]_u+[u^{-1}k]_v\pmod 2.
```

In fact the positive residues $`i_0=[v^{-1}k]_u`$ and $`j_0=[u^{-1}k]_v`$ give the count $`1+(k-v i_0-u j_0)/(uv)`$ by taking all nonnegative increments of size $`u`$ and $`v`$ in the respective variables. The numerator in the quotient is a multiple of $`uv`$ strictly greater than $`-2uv`$, so the formula includes the zero case.

For every oriented pair $`(u,v)`$ introduce the phase

```math
 x_{u,v}=\frac{[(2v)^{-1}]_u}{u}\pmod1.
```

Its order is exactly $`u`$. The sign of $`\sin(2\pi kx_{u,v})`$ is $`(-1)^{[v^{-1}k]_u}`$. In fact division by two modulo $`u`$ takes an even nonzero residue to the lower half and an odd residue to the upper half. Thus the product of the signs over both orientations of all pairs is one.

Cancel phases in pairs whenever they agree up to sign, keeping track of the possible overall minus sign. **At least one phase survives.** Choose the largest entry $`u`$ occurring in any pair. Only the phases starting at $`u`$ have order $`u`$. Their other entries $`v`$ are distinct positive odd numbers below $`u`$, so no two are congruent up to sign modulo $`u`$. Indeed their sum is even, positive and below $`2u`$. The same holds for the inverses of $`2v`$.

## Local obstruction and conclusion

Let $`r`$ be the number of remaining phases, $`D`$ the least common multiple of their orders. We have $`D\mid M/g`$ and $`1\le r\le 2|\mathcal E|\le R(M/g)`$. The remaining product of signs is constant on **all** units modulo $`D`$. Every such unit lifts to an odd integer coprime to $`2N/g`$ by the Chinese remainder theorem.

It follows from the [sine lemma](sines.md) that any normalized cyclotomic sign word without a first block and with $`\gcd(M,105)=1`$ must satisfy

```math
 \text{some prime }p\mid D\text{ has }p\le 2^{16}r^2
 \qquad\text{or}\qquad D\le H(r).
```

For the theorem, $`D>1`$ and all its prime factors exceed $`H(R(M))\ge H(r)>2^{16}r^2`$, a contradiction. This completes the induction.

## Scope and checks

F, Theorem H.20, has the much smaller threshold $`8\omega(M)\tau(M)+3`$ under the additional condition (H.3) on divisors between $`h`$ and $`2h`$. The argument here uses no such condition. It also allows repeated odd primes. The [seven-factor result](README.md) in this directory includes small primes and uses different estimates.

The bounded search used the sources and repositories in the [existing audit](README.md#bounded-prior-resolution-check), the main Fathi PDF and [its technical companion](https://zenodo.org/records/24850536/files/Cyclotomic_Sign_Words_Technical_Companion.pdf), and searches on the least odd prime, large prime factors, signature rank, pair cancellations and cyclotomic units. It found no earlier statement of this large-prime result without an extra arithmetic restriction. This does not establish priority. The proof relies on the cited results of F as stated. It has had an author-side check only, with no independent review or Lean verification.
