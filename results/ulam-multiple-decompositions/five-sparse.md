# Sparse estimate for three five-uniform systems

Here we prove the deletion estimate needed for [three systems of five-sets](five.md). Use its notation, and parameterize the current count below $`m_*/L^{300}`$ by
```math
 m=n^{5-(16+x)/11},\qquad
 n^{x/11}\ge L^{300-4/11}.
```
For $`x\ge201/100`$ the [sunflower theorem](https://arxiv.org/pdf/2110.11319v2#page=2) gives a common piece of size $`\gg n^{1-(16+x)/33}`$, using single edges if needed. The cost exponent is $`4-2(16+x)/33`$, below $`32/11`$ by a fixed margin.

For $`0\le x\le201/100`$ put
```math
 H=7-99x/100,\qquad a=2-x/3,\qquad b=H-2a.
```
We claim a common size $`\gg n^{H/11}`$. This bounds m divided by the removal size by
```math
 O(n^{32/11} n^{-x/1100})=O(n^{32/11}L^{-(300-4/11)/100}).
```
Even summing over all $`O(L)`$ dyadic intervals gives smaller order than $`n^{32/11}/L^{8/11}`$.

## Finite ordering lemma

Let W be a nondecreasing supermodular function on the subsets of five positions, with empty value zero, total $`16+x`$ and increments at most 11. Write u for its largest singleton. In each line of the following table the hypothesis guarantees an order with the indicated rates.

| Case | Hypothesis | Successive rates |
| --- | --- | --- |
| Moderate | $`u\le11-a`$ | $`a,0,b,a,0`$ |
| Large | $`u\ge11-a`$ | $`0,a,b,a,0`$ |
| Small | $`u\le201x/100`$ | $`0,a,b,a,0`$ |

For the order of positions $`y_1,\ldots,y_5`$, prefixes $`S_i`$ and rates $`d_1,\ldots,d_5`$, the guarantee is
```math
 W(S_i+y_j)-W(S_i)+d_{i+1}+\cdots+d_j\le11
 \quad(0\le i\lt j\le5).
 \tag{1}
```

**Computer-assisted proof.** The [exact arithmetic verifier](five_order.py) excludes the negation in each of the three lines. There is one real variable x and one real weight for each of the 32 bit masks. Relabel positions so the five singleton weights are nonincreasing. Impose the stated interval, empty and total weights, the case hypothesis and the bounds on the initial and terminal increments. For each pair of distinct positions y,z and each set S disjoint from them impose
```math
 W(S+y)+W(S+z)\le W(S)+W(S+y+z).
```
These elementary squares are equivalent to increasing increments by successive inclusion, so the increment bounds hold over every prefix. For each of the 120 permutations impose a disjunction of the 15 strict reversals of (1). All coefficients are rational. Unsatisfiability of the conjunction proves (1) universally, without a mesh of sample parameters or rounding of the weights. The script rejects both satisfiable and unknown answers. See the [solver receipt](sources.md) for versions and reproduction commands.

## Choosing the same tree across the systems

In each host use the [partite sampling argument](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/embedding.md). For a constant fraction of tuples in the partite system, the corrected function F there is nondecreasing and supermodular with total $`(16+x)L/11+O(1)`$. The correction to each log density is bounded. Scaling F to total $`16+x`$ gives increments at most $`11+O(1/L)`$, by the point probability bound. Mix this function with the modular function $`(16+x)|S|/5`$, giving the modular term coefficient $`K/L`$ for a sufficiently large fixed K. Since its increments are below four, the result W satisfies the exact hypotheses of the lemma. Each W value differs by $`O(1/L)`$ from the corresponding log density times $`11/L`$. This ensures uniform constant factors when returning to probabilities.

If every host has at least half its good tuples of moderate type, take the first rate list. Otherwise one host has a positive proportion of large type. If each other host has at least half its good tuples of small type, take the second rate list, using the large case in the first host. In either situation, some order works for a constant fraction in each host. Equation (1) gives the conditional point probability bound
```math
 O(n^{-(d_{i+1}+\cdots+d_j)/11})
```
for every such tuple and every pair of indices. Trimming prefixes and sampling and pruning as in the linked embedding give the same injective path tree in each host, with branching numbers of orders $`n^{d_j/11}`$. The sum of the rates is H, proving the claim.

In the last situation two hosts have a constant proportion of good tuples with largest singleton weight at least $`201x/100`$, since $`11-a\ge201x/100`$. In each choose one position witnessing this for a constant proportion. It uses $`O(n^{1-201x/1100})`$ points by the lower degree bound and the degree sum. Identify these classes uniformly after padding to the same size, and otherwise use independent permutations on n points per class, including the third host. The expected overlap is at least a constant times
```math
 n^{201x/1100}n^5p^3=n^{(7-99x/100)/11}=n^{H/11}.
```
This proves the estimate in all cases.
