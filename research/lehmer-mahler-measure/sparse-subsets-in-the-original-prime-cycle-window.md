# Sparse subsets in the original prime-cycle window

Fix $`C>0`$. Let $`n\le C\log p`$, and let $`x\in\mathbb F_p^\times`$ have multiplicative order at least $`n`$. Choose a uniform $`h`$-subset $`I`$ of $`\{0,\ldots,n-1\}`$. For all sufficiently large $`n`$ and some $`c_C>0`$,

```math
  2\le h\le c_C\left(\frac{\log n}{\log\log n}\right)^{1/4}
  \quad\Longrightarrow\quad
  \Pr\!\left(\sum_{i\in I}x^i\text{ has another representation by }h
           \text{ powers from the window}\right)\ll_C \frac{h^2}{n}.       \tag{1}
```

Here a representation is an unordered multiset, so the alternative may reuse positions. The estimate holds at every prime and every such multiplier. Consequently the exact-$`h`$ sums with repetitions occupy at least $`(1-O_C(h^2/n))\binom{n+h-1}{h}`$ residues. Indeed $`\binom nh/\binom{n+h-1}{h}=1-O(h^2/n)`$ in this range, and each subset counted as unique contributes its own residue. The same conclusion with $`\binom nh`$ holds if repetitions are forbidden.

## Counting signed relations, with repetitions

A minimal vanishing sum of signed powers is one with no nonempty proper vanishing subsum of its **labeled occurrences**. For $`s\ge2`$, the number of ordered signed $`s`$-tuples of this kind, with exponents in the window, is at most

```math
                      n\exp\!\big(A_C s^5\log(2s)\big).                  \tag{2}
```

We give the cell argument to track the dependence on $`s`$. Mark an occurrence at the least exponent, translate it to zero, and fix the signs. Restoring the translation costs at most $`n`$. Put $`B=s!s^s`$ and $`m=\min(n,\lfloor\log p/(4s\log B)\rfloor)`$. If the expression inside the floor is below two, then $`n\ll_C s^2\log(2s)`$, and directly counting all tuples proves (2). Otherwise split the window into consecutive cells of at most $`m`$ positions. There are at most $`(O_C(1+s^2\log(2s)))^{s-1}`$ assignments of labeled occurrences to cells after fixing the anchor. This also permits several occurrences at one site. [Short-cell lifting with arbitrary relative phases](how-much-two-minimal-signed-relations-can-overlap.md#a-prescribed-sum-of-powers).

Fix an assignment with occupied cell starts $`b_1,\ldots,b_v`$. For each solution form a row of polynomials in $`T`$ whose $`l`$th entry sums its signed monomials at offsets from $`b_l`$. All rows at $`x`$ annihilate the same column $`(x^{b_l})_l`$. Write $`r<v`$ for their rank there, and choose an $`r`$-row pivot minor $`D_0`$ with $`D_0(x)\ne0`$ (use one for rank zero). The minors of order $`r+1`$ vanish at $`x`$, have degrees below $`sm`$, and have coefficient one-norm at most $`B`$ by the determinant expansion. Combining repeated terms can only decrease this norm.

All nonzero such minors have a common complex root $`\beta`$ specializing to $`x`$. To see this let $`M`$ be their maximal degree and $`G`$ their primitive rational gcd, of degree $`g`$. A nonzero constant minor is excluded by $`B<p`$. The coefficient columns of all shifts through degree $`2M-1`$ span exactly the rational multiples of $`G`$ in that window. Indeed, reduce modulo a degree-$`M`$ minor. The other minors generate the ideal of $`G`$ in that quotient, with polynomial multipliers of degree below $`M`$ by division. Add back shifts of the degree-$`M`$ minor to obtain every required multiple. Some minor of this column matrix of order $`2M-g`$ is therefore nonzero, and its absolute value is at most $`B^{2M}<p`$ by Hadamard. The rank persists modulo $`p`$. The leading coefficient of $`G`$ divides a nonzero input leading coefficient, so it survives reduction. If $`G(x)\ne0`$, all reduced columns would be divisible by $`(T-x)G`$, contradicting their rank. Select a primitive irreducible factor of $`G`$ vanishing at $`x`$ and take $`\beta`$ to be a complex root of that factor. If every polynomial minor was identically zero, use a transcendental $`\beta`$ instead.

The rows at $`\beta`$ have rank $`r`$, because $`D_0(\beta)`$ specializes to a nonzero element. Lift the free coordinates of $`(x^{b_l})_l`$ to integers and solve the pivot equations. Cramer's rule gives a common kernel column $`(\gamma_l)_l`$ over $`\mathbb Z[\beta,D_0(\beta)^{-1}]`$ specializing to $`(x^{b_l})_l`$. All its coordinates are nonzero. Every solution of this assignment now gives a characteristic-zero vanishing sum with the original labeled occurrences. Any vanishing proper subsum would survive specialization, contrary to minimality. Divide by the negative of the anchor term. We obtain a single linear equation in $`s-1`$ variables, with fixed nonzero coefficients and variables in the product of $`s-1`$ copies of $`\langle\beta\rangle`$. The group has rank at most $`s-1`$. Distinct offsets give distinct powers of $`\beta`$, since $`x`$ has order at least $`n`$. The Amoroso–Viada theorem bounds the number of nondegenerate solutions in $`v'`$ variables and rank $`r'`$ by $`(8v')^{4(v')^4(v'+r'+1)}`$. This gives (2) after including cell assignments, signs and the choice of the anchor. [Amoroso–Viada, Theorem 6.2](https://iris.unito.it/retrieve/handle/2318/1944876/1212223/Duke5.pdf#page=27).

## From a collision to two prescribed positions

Subtract an alternative $`h`$-multiset from the chosen $`h`$-subset, cancel all common occurrences and decompose the nonempty remainder into minimal vanishing sums, preserving signs. The total positive and negative counts are equal. Thus one minimal sum of size $`s\le2h`$ has $`a\ge s/2`$ positive occurrences. Also $`a\ge2`$. A singleton cannot vanish, and a positive and a negative power at different sites cannot agree here. These $`a`$ positive sites are distinct because they came from a subset. The probability that a uniform $`h`$-subset contains any prescribed $`a`$ sites is at most $`(h/n)^a`$.

For $`2\le s\le6`$, (2) and a union bound cost $`O_C(n(h/n)^2)`$. Make $`c_C`$ small enough that $`A_C s^5\log(2s)\le (s/8)\log n`$ for $`7\le s\le2h`$. Since $`h\le n^{1/12}`$ for large $`n`$, these larger sizes cost at most

```math
                   \sum_{s=7}^{2h} n^{1+s/8}(h/n)^{s/2}
                     \le \sum_{s\ge7} n^{1-s/3}=O(n^{-4/3}).
```

Together these estimates give (1).

## Why the sparse error occurs

The plastic unit $`\alpha`$, the real root of $`T^3-T-1`$, satisfies $`1+\alpha^4=\alpha^2+\alpha^3`$. The same identity holds at every reduction $`x`$. Partition the window into disjoint blocks of five positions. Within one block any subset using positions $`0,4`$ and omitting $`2,3`$ can replace the former pair by the latter. The remaining position is unrestricted. Doing the replacement on each such block produces a representative of the same weight avoiding the pattern everywhere. The relative deficit in distinct subset sums is therefore at least the probability that a uniform $`h`$-subset contains the pattern in some block.

Write $`(a)_j=a(a-1)\cdots(a-j+1)`$. The single-block probability is $`(h)_2(n-h)_2/(n)_4`$; two disjoint blocks both realizing it have probability at most $`(h)_4/(n)_4`$. First-order inclusion–exclusion with the pair intersections subtracted gives a deficit $`\gg h(h-1)/n`$ uniformly for $`2\le h=o(\sqrt n)`$. Eligible examples occur at a positive density of primes even at $`n=\lfloor C\log p\rfloor`$. Chebotarev supplies a positive density of splitting primes for the fixed cubic. On $`X<p\le2X`$ primes supporting a root of order at most $`C\log(2X)`$ divide the product of the nonzero integers $`N(\alpha^j-1)`$ over those positive $`j`$. The logarithm of this product is $`O_C((\log X)^2)`$, excluding only $`O_C(\log X)`$ primes on the dyad.

At fixed density $`\theta=h/n\in(0,1)`$ the same replacements give a strict loss even in the logarithm. Bound the number of surviving words by evaluating their weight-generating polynomial at $`z=\theta/(1-\theta)`$ and dividing by $`z^h`$. Each complete block has polynomial $`(1+z)^5-z^2(1+z)`$, giving

```math
       \log |\{\text{weight-}h\text{ subset sums}\}|
       \le \log\binom nh + \lfloor n/5\rfloor
               \log(1-\theta^2(1-\theta)^2)+O(\log n).
```

This example fixes the order of the error in (1) and precludes a near-full binomial exponent at constant density. The theorem leaves open how far the near-uniqueness range extends between the fourth-root logarithmic scale and the square-root scale.
