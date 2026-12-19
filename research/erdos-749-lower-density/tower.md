# Repeated cyclic transitions with a single representation bound

**Partial theorem for [Erdős 749](README.md).** We allow the product at the next stage to depend on the preceding Sidon-type set. A random algebraic construction then chooses the new set to meet all earlier stages with a uniform bound. The result controls the **union**, including contributions from arbitrarily many earlier stages. The resulting cutoffs are still far apart.

## Statement

Take any sufficiently large odd prime power $`q_0`$ and set

```math
q_{i+1}=q_i^2,\qquad M_i=q_i^2-1,\qquad G_i=\mathbb Z/M_i\mathbb Z.
```

For every $`i`$ there exist $`C_i,P_i\subseteq G_i`$ with $`P_0=\varnothing`$ and $`|C_i|=q_i`$. Write $`\pi_i:G_i\to G_{i-1}`$ for reduction when $`i\ge1`$. Then

```math
\pi_i(P_i)=2\cdot C_{i-1},\quad
|P_i|\ge q_{i-1}(q_{i-1}-1)/4,\quad
\max_v |C_i\cap\pi_i^{-1}(v)|\le12.
```

Here $`2\cdot C`$ is the image under doubling. Each $`P_i`$ uses all the doubled old residues and many high digits over each. The new $`C_i`$ occupies at least $`q_i/12`$ residues. Both are present at this scale. Let $`[S]_m`$ denote least nonnegative representatives. The single set of positive integers

```math
A=\bigcup_{i\ge0}\big(M_i+[C_i\cup P_i]_{M_i}\big)
```

has a bounded ordered two-term representation function. The bound is absolute, independent of $`q_0`$ and the number of transitions.

For comparison, the elementary [one-step lemma](transition.md) has smaller explicit constants. Here the new curve has bounded degree at **every** step, independent of the accumulated history.

## Choosing one curve

Use $`k=\mathbb F_q\subset L=\mathbb F_{q^2}\subset F=\mathbb F_{q^4}`$ and $`\beta^2=\delta`$ as in the one-step lemma. Products in $`F^\times`$ represent sums in $`\mathbb Z/(q^4-1)\mathbb Z`$. Suppose we are given

- a set $`D\subset F^\times`$ of size at most $`8q`$,
- a polynomial $`b(X)\in L[X]`$ of degree at most six taking distinct nonzero values on $`k`$.

Put $`h(y)=(y+\beta)/(y-\beta)`$ for $`y\in k`$ and let $`V=\{b(x)h(y):x,y\in k\}`$. There is an absolute $`K`$ and a degree-six polynomial $`f\in L[Z]`$ with $`f(0)\ne0`$ such that $`C=\{z+\beta f(z):z\in L\}`$ satisfies the following. For each $`t\in F^\times`$, $`e\in\{1,2\}`$ and $`S\in\{D,V,C\}`$,

```math
\#\{(s,c)\in S\times C:s c^e=t\}\le K.
```

Counting by the input $`c`$ avoids any issue with the multiplicity of squaring. We may omit the $`V`$ test if no product is prescribed.

### Six-point interpolation

Choose a uniform polynomial of degree at most six over $`L`$. Its values on any six distinct inputs are independent and uniform by interpolation. For fixed $`S=D`$ or $`S=V`$, let $`Z_S`$ count the pairs in the last display, temporarily ignoring zero graph points. For a fixed target $`t`$ and exponent $`e`$, at most $`2|S|`$ candidate points $`c`$ arise by extracting roots of $`t/s`$. For each $`c`$ its partner $`s`$ is fixed. Writing $`c=u+\beta v`$, the test is $`f(u)=v`$. Two different candidates with the same $`u`$ cannot both pass. Thus the sixth falling factorial satisfies

```math
\mathbb E\big[(Z_S)_6\big]\le (2|S|)^6 q^{-12},
\qquad (z)_6=z(z-1)\cdots(z-5).
```

For $`D`$ the probability that $`Z_D\ge6`$ is $`O(q^{-6})`$. For $`V`$ the expectation is bounded absolutely, since $`|V|\le q^2`$. We need one more input in that case.

### The large-or-bounded alternative

We use [Bukh and Conlon, *Rational exponents in extremal graph theory*, Lemma 2.7](https://arxiv.org/pdf/1506.06406). A variety of bounded complexity defined over $`k`$, with a bounded complexity subvariety removed, has either boundedly many $`k`$-points or at least $`q/2`$ for sufficiently large $`q`$. The bounds depend only on the complexity. We use their random algebraic method with the polynomial sampled over $`L`$ and the point count taken over $`k`$.

Take $`x,y\in k`$ and write $`z\in L`$ in two scalar coordinates over $`k`$. The equation

```math
b(x)(y+\beta)(z+\beta f(z))^e=t(y-\beta)
```

gives four polynomial equations in four scalars by comparing in a $`k`$-basis of $`F`$. Their degrees are at most $`6+1+12=19`$. There is no denominator to exclude on $`k`$. The number of $`k`$-points is between $`Z_V`$ and $`2Z_V`$. Indeed the norm of $`b(x)h(y)`$ fixes $`b(x)^2`$, giving at most two choices for $`x`$. Each then fixes $`y`$ by injectivity of $`h`$.

Consequently $`Z_V`$ is bounded by an absolute constant or at least $`q/4`$. In the latter case $`(Z_V)_6\gg q^6`$ for large $`q`$, so the probability of that case is $`O(q^{-6})`$. Summing the failure probabilities over both exponents and fewer than $`q^4`$ targets gives $`O(q^{-2})`$. The probability that the leading or constant coefficient vanishes is at most $`2/q^2`$. Hence one polynomial works for all these tests simultaneously.

### Products with the same curve

Fix any such $`f`$ and write $`c(z)=z+\beta f(z)`$. It never vanishes on $`L`$. In the rational function field write

```math
t/c(Z)^e=U(Z)+\beta W(Z).
```

The coordinates have common denominator $`Q=(Z^2-\delta f(Z)^2)^e`$ of degree $`12e`$. Their numerators have degree at most $`6e`$, by multiplying by the conjugate to the power $`e`$. Thus both coordinates vanish at infinity. The condition that the quotient belong to $`C`$ is $`W=f(U)`$. This is not a rational identity since $`f(0)\ne0`$. Clearing $`Q^6`$ gives a nonzero polynomial of degree at most $`72e`$, so at most $`144`$ inputs are possible. This proves the remaining test. The norm $`z^2-\delta f(z)^2`$ has degree twelve, giving the claimed projection bound.

## Assembly and all earlier blocks

At step $`i\ge1`$ put $`q=q_{i-1}`$. Choose compatible generators of the tower of multiplicative groups, with each generator mapping to the preceding one by norm. This is possible because the norm is onto between cyclic groups and a generator of a cyclic quotient lifts to a generator. In exponents the latter assertion follows by choosing a lift coprime to all additional primes by the Chinese remainder theorem.

The preceding curve $`C_{i-1}`$ in $`L^\times`$ is parametrized by $`b(x)=x+\alpha f_{i-1}(x)`$ for $`x\in k`$ in a basis $`1,\alpha`$ over $`k`$. It is injective. Let

```math
P_i=\{b(x)h(y): x\in k,\ y\in Y\}\subseteq V
```

where $`Y`$ contains one element of each nonzero opposite pair in $`k`$. The norm sends $`b(x)`$ to $`b(x)^2`$ and kills $`h(y)`$. Each product has at most two preimages, giving the stated projection and size bounds. Each occupied residue contains at least $`(q-1)/2`$ high digits.

Let $`R_i`$ be the union of the integer blocks strictly before stage $`i`$. Its elements are below $`2M_{i-1}\lt M_i`$ and its size is at most $`2\sum_{j\lt i}q_j\le 4q`$. Use its image as $`D`$ in the curve construction. Take $`C_i`$ to be the resulting graph in exponent coordinates. At step zero simply take $`z+\alpha(1+z^6)`$ for $`z\in\mathbb F_{q_0}`$ using a quadratic generator $`\alpha`$. The same-curve proof applies directly there. Put $`R_0=\varnothing`$.

The following counts refer to any fixed target. Increase $`K`$ if necessary to include the base case.

1. Products from $`P_i`$ with itself have at most $`4K`$ ordered representations. Taking norms gives at most two possibilities for $`b(x)b(x')`$. Each admits at most $`K`$ ordered pairs by the preceding same-curve estimate. The remaining $`h(y)h(y')`$ has at most two representations by the one-step lemma.
2. The choice of $`C_i`$ bounds its self count by $`K`$ and each of its mixed counts with $`P_i`$ and $`R_i`$ by $`K`$. This also holds with the $`C_i`$ input doubled, counting original inputs.
3. For $`R_i+P_i`$, reduce an integer target modulo $`M_{i-1}`$. A pair must arise from a solution of $`r+2c`$ equal to that residue, with $`r\in R_i`$ and $`c\in C_{i-1}`$. The immediate preceding block reduces injectively into $`C_{i-1}\cup P_{i-1}`$, giving at most $`2K`$ choices by the doubled tests at step $`i-1`$. The older $`R_{i-1}`$ contributes at most $`K`$ more. Each choice fixes the integer $`r`$, hence the other integer summand exactly. In particular there is no factor for the width of a high digit fiber.

If the largest stage in a representation is $`i`$, its sum lies in $`[M_i,4M_i)`$. These intervals are disjoint. Within the stage the two self terms and both mixed orientations cost at most $`7K`$. Across stages the last two items cost at most $`2(K+3K)`$. Thus $`r_{A,A}\le15K`$ everywhere.

## Density check and limitation

At $`4M_i`$, the pairs from $`C_i`$ alone yield at least $`q_i^2/K`$ distinct sums. At $`M_{i+1}-1`$ all contributing elements lie in blocks through $`i`$, of total size at most $`4q_i`$. Their sums occupy at most $`16q_i^2`$ integers. Since $`M_{i+1}=q_i^4-1`$, the lower density of $`A+A`$ is **zero**.

This construction supplies compatible transitions, including the mixed counts across the entire earlier history. Merely taking a fixed number of integer translates still gives lower density zero. Filling the intervals between these scales requires another argument.
