# A quantitative multiplicity estimate

OpenAI Codex and Cinna Davis, 27 December 2026

We strengthen the lower bound in [Theorem 1](https://github.com/1337isnot1337/solved-conjectures/blob/645ded3b04f97e40016e0ed6d1199f6d3c9689e5/research/bukh-graph-multiplicity/PROOF.md) for a fixed totally real algebraic integer $`\lambda`$ of degree $`d>1`$. As there, $`E_s(n,\lambda)`$ denotes the largest multiplicity in a simple graph on $`n`$ vertices.

**Theorem.** As $`n`$ tends to infinity,
```math
 E_s(n,\lambda)\ge \frac nd-O_\lambda\left(\frac n{\log n}\right).
```

For this estimate we allow a rank-two correction to the rational model in §2 of the proof. We need to control the sizes of the resulting integers. The point of using just one extra coordinate is that reflections in different copies can then have nonzero pairings even modulo the primes dividing their norms.

## 1. The rational change of basis

Take the fixed symmetric rational matrix $`B_0`$ of order $`l=4d`$ constructed in §2. For each $`m\ge1`$ let $`B`$ be the direct sum of $`m`$ copies and one extra zero coordinate, of total order $`N=lm+1`$. We will produce an integer symmetric matrix of order $`N`$ with multiplicity at least $`4m-2`$ at $`\lambda`$ and entries bounded in absolute value by $`C^m`$ for some fixed $`C>1`$.

Let $`S`$ consist of 2 and the denominator primes of $`B_0`$. As in Lemma 3, choose for every $`p\in S`$ a sequence of $`2l`$ reflections, with columns in $`\mathbb Z_p^l`$ of nonzero norm, whose product makes $`B_0`$ integral at $`p`$ by conjugation. On the large space perform the first reflection on each block in turn, then the second on each block, and so on, leaving the extra coordinate alone. Call these the prescribed reflections.

The precision needed to approximate the prescribed columns can be chosen independently of $`m`$, even when we perturb the extra coordinate. Indeed, at each $`p\in S`$ let $`H_i`$ be the product after $`i`$ prescribed steps, with $`H_0=I`$. Use the maximum entry $`p`$-adic norm on matrices, submultiplicative by the ultrametric inequality. Both $`H_i`$ and $`H_i^{-1}`$ have norm bounded independently of $`i,m`$ since their blocks come from a fixed finite list. For an approximating reflection $`R_i`$, the matrix
```math
 H_i^{-1} R_i H_{i-1}
```
is as close to $`I`$ as desired at a fixed precision, by continuity in the single block and extra coordinate. Matrices within $`p^{-a}`$ of $`I`$ for $`a\ge1`$ stay within that distance under any number of products. The product of the displayed matrices in descending order is $`H_{2lm}^{-1}g`$, where $`g=R_{2lm}\cdots R_1`$. Thus $`g`$ is uniformly close to $`H_{2lm}`$. Since $`B`$ too has bounded norm at $`p`$, sufficiently high fixed precision makes $`gBg^{\mathsf T}`$ integral there.

Choose a fixed positive integer $`D`$ with prime factors in $`S`$ divisible by the required prime powers. For each position $`j=1,\ldots,2l`$ of the fixed list, choose a nonzero integer column $`v_j`$ of length $`l`$ approximating all its prescribed columns at that precision. Put $`C_j=v_j^{\mathsf T}v_j`$. In each of the $`m`$ steps of position $`j`$ use $`v_j`$ in the active block and $`Dt_j`$ in the extra coordinate, zero elsewhere. The norm is
```math
 P_j=C_j+D^2t_j^2.
```
Choose the integers $`t_j`$ successively so that outside $`S`$ the primes of $`P_j`$ divide neither $`C_j`$ nor any earlier $`P_i`$. Indeed, for each prime outside $`S`$ dividing $`C_j`$ or an earlier norm, avoid the at most two roots of $`P_j`$ as a polynomial in $`t_j`$ and use the Chinese remainder theorem. All these choices are fixed independently of $`m`$.

## 2. The correction

Let $`T`$ be the primes of the $`P_j`$ outside $`S`$. Fix $`q\in T`$, let $`j`$ be the unique position for which $`q\mid P_j`$, and put $`e=m\,v_q(P_j)`$, using the ordinary prime valuation. Then

* every entry and every two-row, two-column minor of $`g`$ has valuation at least $`-e`$,
* some entry has valuation exactly $`-e`$.

For the first assertion, each reflection at position $`j`$ differs from the identity by a rank-one term with denominator $`P_j`$. Its minors of order two therefore have denominator dividing $`P_j`$, by expansion. Now use matrix multiplication and Cauchy–Binet. For the second, multiply the product of those $`m`$ consecutive reflections by $`P_j^m`$ and reduce modulo $`q`$. Each scaled reflection reduces to $`-2ww^{\mathsf T}`$ for its reflecting column $`w`$. These columns are nonzero modulo $`q`$. The dot product of successive columns is $`D^2t_j^2\equiv-C_j\ne0\bmod q`$, so the product is nonzero modulo $`q`$. The other reflections are integral and invertible there. This proves both assertions.

Choose a pivot $`g_{rs}`$ of valuation $`-e`$. Let $`a`$ be column $`s`$ and $`u^{\mathsf T}`$ be row $`r`$ divided by the pivot. Then
```math
 g=h+au^{\mathsf T}
```
with $`h,u`$ integral at $`q`$, since the entries of $`h`$ are signed minors of order two divided by the pivot, or zero. It follows that
```math
 A=gBg^{\mathsf T}=hBh^{\mathsf T}+ab^{\mathsf T}+ba^{\mathsf T},
 \qquad b=hBu+\frac{u^{\mathsf T}Bu}{2}a.
```
The first term is integral at $`q`$ and both $`a,b`$ have entries of valuation at least $`-e`$, as $`q`$ is odd.

Write $`e_q=e`$ and $`a_q,b_q`$ for these local data. Put $`M=\prod_{q\in T}q^{e_q}`$. Choose integer columns $`x,y`$ with entries in $`[0,M^2)`$ agreeing respectively with $`M a_q,M b_q`$ modulo $`q^{2e_q}`$ at every $`q\in T`$. This uses the Chinese remainder theorem. If $`T`$ is empty, take $`M=1`$ and $`x=y=0`$. Then
```math
 H=A-\frac{xy^{\mathsf T}+yx^{\mathsf T}}{M^2}
```
is integral at every such $`q`$ and also everywhere else. The correction has rank at most two, proving the multiplicity assertion. Its entries are bounded by $`2M^2`$ in absolute value. The entries of $`A`$ are bounded by the real operator norm of $`B_0`$ by orthogonality, and $`M\le(\prod_j P_j)^m`$. This gives the claimed bound $`C^m`$.

## 3. Graphs

Choose $`m=\lfloor c\log n\rfloor`$ with a fixed $`c>0`$ small enough that $`C^m\le n^{1/10}`$, and use Bertrand’s postulate to take a prime $`q`$ between $`n^{1/4}`$ and $`3n^{1/4}`$ for large $`n`$. The construction in §3 of the proof gives a graph of order $`V=Nq^2`$ and multiplicity at least
```math
 (4m-2)q^2-N^2\big(1+(C^m+1)q\big).
```
The multiplicity divided by $`V`$ is at least $`1/d-O_\lambda(1/m)`$, since $`N(C^m+1)/q=O_\lambda((\log n)n^{-3/20})`$. Use $`\lfloor n/V\rfloor`$ disjoint copies and isolated vertices. As $`V=O_\lambda(\sqrt n\log n)`$, the unused vertices cost only $`O_\lambda((\log n)/\sqrt n)`$ of the total. The term $`1/m`$ gives the stated order $`1/\log n`$. This proves the theorem. $`\square`$
