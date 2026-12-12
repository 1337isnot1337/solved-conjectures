# Erdős #425, second question: distinct r-fold products

Tracking issue: [#1163](https://github.com/1337isnot1337/solved-conjectures/issues/1163). Status: **open for higher orders**.

**12 December 2026.** [Localization of the crossed graph](localization.md) gives the requested error exponent at every even order from four for linear triples admitting a controlled number of label sums and controlled difference multiplicities. It includes arbitrary restrictions of abelian group tables. The [finite checker](check_localization.py) tests the counting identities. No general labeling result is known here.

**11 December 2026.** The [source update](sources.md) records an external proof package for triples. The [even-order reduction](even-reduction.md) confines any violation at even order at least four to a linear three-partite system. The [coset obstruction](coset-obstruction.md) excludes the quadratic-residue grid construction and a class of variants at order four. The remaining extremal bound is open. The notes below record the November argument.

## Question

Let $`r\ge 2`$ be fixed and let $`A\subseteq\{1,\dots,n\}`$ be such that all products $`a_1\cdots a_r`$ of $`r`$ distinct elements of $`A`$ are distinct. Is it true that

```math
|A|\le \pi(n)+O\!\left(n^{\frac{r+1}{2r}}\right)?
```

Source: [Erdős problem 425](https://www.erdosproblems.com/425) ([Er68], [ErGr80]). formal-conjectures `erdos_425` lists it as research open.

## Known results

- **Case $`r=2`$.** Erdős [Er68] proved $`\pi(n)+c_1n^{3/4}(\log n)^{-3/2}\le F(n)\le\pi(n)+c_2n^{3/4}(\log n)^{-3/2}`$.
- **Pach's weaker condition.** Pach studies multiplicative $`k`$-Sidon sets, which only forbid $`a_1\cdots a_k=b_1\cdots b_k`$ when all $`2k`$ elements are distinct. For $`k=3`$ he proves an upper bound of $`\pi(n)+\pi(n/2)+n^{2/3}(\log n)^{2^{1/3}-1/3+o(1)}`$ and a lower bound of $`\pi(n)+\pi(n/2)+c\,n^{2/3}(\log n)^{-4/3}`$ ([arXiv:1801.08733](https://arxiv.org/abs/1801.08733); J. Number Theory 157 (2015)).
- **Other related work.** Erdős–Sárközy–Sós (Europ. J. Combin. 16 (1995)) and Győri (Discrete Math. 165/166 (1997)) study a related square-product problem.
- **Literature gap.** For the overlapping-subset version the [later source update](sources.md) records an external triple proof. Orders four and above remain open here.

## Observations

1. **Padding.** If $`|A|\ge 2r`$ and two distinct $`j`$-subsets with $`j\le r`$ have equal products, add $`r-j`$ common elements to both, giving two distinct $`r`$-subsets with equal products. So distinct $`j`$-subsets have distinct products for every $`j\le r`$.
   - In particular $`A`$ is multiplicatively Sidon, and Erdős's $`r=2`$ bound holds.
   - The $`\pi(n/2)`$ family in Pach's setting is excluded, since $`p\cdot 2q=2p\cdot q`$.
2. **Graph model.** Write $`a=p\,v`$ with $`p=P(a)>\sqrt n`$ and $`v<\sqrt n`$. Join the prime $`p`$ to the cofactor $`v`$; the cofactor $`v=1`$ stands for the prime itself.
   - A cycle of length $`2j\le 2r`$ gives two disjoint $`j`$-sets with equal product. So this bipartite graph has girth at least $`2r+2`$.
   - Composite cofactors give further collisions through multiplicative relations such as $`v_1v_2v_3=v_1'v_2'v_3'`$.
3. **Excess as a graph.** The excess over $`\pi(n)`$ is $`\sum_p(|C_p|-1)^+`$, where $`C_p`$ is the cofactor set of $`p`$. Replace each $`C_p`$ by a star on its cofactors. Linearity and the absence of Berge cycles of length at most $`r`$ make the union a graph of girth at least $`r+1`$, with exactly the excess as its number of edges.
   - Primes $`p>n/(2W)`$ only use cofactors below $`2W`$, so their total excess is at most the extremal number for girth greater than $`r`$ on $`2W`$ vertices. This gives a nested bound across scales.
4. **Where log factors appear.**
   - Primes $`p\in(n/(2w),n/w]`$ have $`m\asymp n/(w\log n)`$ elements and fewer than $`2w`$ cofactors. Moore-type (Hoory) bounds give excess $`\lesssim\min\bigl(k^2,\ (mk)^{(r+1)/(2r)}+k\bigr)`$ with $`k\le 2w`$.
   - For $`r=2`$ the binding bound $`k\sqrt m`$ grows with $`w`$, so the top scale dominates and no log factor is lost.
   - For $`r=3`$ the quantity $`(mk)^{2/3}\asymp(n/\log n)^{2/3}`$ is constant over about $`\tfrac16\log_2 n`$ scales. That gives only $`n^{2/3}(\log n)^{1/3}`$.
   - If the cofactors are restricted to primes, $`k\asymp w/\log w`$ and the same count gives $`n^{2/3}(\log n)^{-1/3}=o(n^{2/3})`$. This matches the improved lower-bound construction Pach mentions.
   - So an upper-bound proof has to show that composite cofactors cannot be used much more efficiently than primes. A disproof would need cofactor families that are dense but multiplicatively nearly independent. A random-density count suggests that dense composite families produce far more collisions than edges.

[Er68]: P. Erdős, On some applications of graph theory to number theoretic problems, Publ. Ramanujan Inst. 1 (1968/69), 131–136. [ErGr80]: P. Erdős and R. Graham, Old and new problems and results in combinatorial number theory (1980).

## Status at release (2026-11-28)

Session `9d37ccc7` released the reservation in issue 1163 without a proof or counterexample. The open step is observation 4: showing that composite cofactors cannot beat prime cofactors by a power of $`\log n`$.
