# The upper bound by counting omissions

We include the known bound of [Cassaigne and Plagne](https://doi.org/10.1090/S0002-9939-04-07344-7), using the translation argument in [Bienvenu, Girard and Lê, Lemma 31 and Theorem 9](https://arxiv.org/pdf/2002.03919) specialized to integers.

Suppose $`G(A)\le h`$. Then $`hA`$ contains every sufficiently large integer, by padding representations with a fixed element and translating the threshold as necessary.

Call $`a\in A`$ bad if $`2h(A\setminus\{a\})`$ misses arbitrarily large integers. Write $`B=A\setminus\{a\}`$ and take any $`p\in B`$. For a bad element there can be no integer $`x`$ with

```math
x+i(a-p)\in hB \qquad (0\le i\le h-1).
```

Indeed, for every sufficiently large $`n`$, represent $`n-x`$ by $`h`$ terms of $`A`$. There are $`i\le h-1`$ copies of $`a`$ since $`n-x>ha`$. Retain the other $`h-i`$ terms and add $`i`$ copies of $`p`$ and the $`h`$ terms representing $`x+i(a-p)`$. This gives $`n\in 2hB`$, a contradiction.

Thus the complement of $`hB`$ has lower density at least $`1/h`$ on the positive integers. In fact its $`h`$ fixed translates cover the integers, and translating changes its count in $`[1,X]`$ by only $`O_{a,p,h}(1)`$.

For any finite list of distinct bad elements, a sufficiently large $`n`$ has an $`h`$-term representation using at least one element outside that list. Hence $`n`$ belongs to at most $`h-1`$ of the listed complements. Counting up to $`X`$ and letting $`X\to\infty`$ bounds the size of any such list by $`h(h-1)`$. Only finitely many deletion orders exceed $`2h`$. This proves $`S(h)\le 2h`$ with the [stated convention](README.md#definitions-and-quantitative-bounds).
