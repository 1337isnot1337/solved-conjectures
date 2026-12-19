# The size of the set and the largest endpoint so far

Write $`A(x)=|A\cap[1,x]|`$ and $`R(N)=\max_{1\le n\le N}a_n`$. For the set in [the construction](proof.md) we have

```math
A(x)\asymp x^{1/c},\qquad R(N)\asymp N^c,\qquad
A(R(N))\asymp N,\qquad c=2.9999.
```

In particular, for some fixed $`\eta\gt0`$ we have $`A(x)\ge x^{1/3+\eta}`$ at **every** large height. This answers the subsidiary existence question for class R1 in [Section 17, Question 16 of the notes on the exponent gap](https://github.com/schulzee/erdos1194-upper-bound/blob/842f739b928382850cbef7a839b9e4196d307247/notes/exponent-gap.md#17-open-questions). The question there asks simultaneously for this density and $`A(R(N))=N^{1+o(1)}`$. The best possible exponent for Erdős's original question remains open.

## Proof

Every endpoint of level $`k`$ has size comparable to $`p^{ck}`$ with constants depending on $`p,M`$, by its stage digit and height cap. There are $`O(p^k)`$ endpoints at level $`k`$. Summing a geometric series gives $`A(x)\ll x^{1/c}`$.

We claim that of the labels $`1,\ldots,N`$, all but $`O(N^{0.9999})`$ are measured by their designated rows in the final set. Consider a label omitted in the final selection because it was already measured. Its earlier representation must use two different rows, since the labels assigned to rows are distinct. We bound the number of such short differences.

Set $`s=\log_p N`$. Endpoints at levels $`k\le0.4s`$ yield $`O(N^{0.8})`$ pairs altogether. If the larger level is $`k\gt0.4s`$, a difference between different stages has magnitude at least a constant times $`p^{ck}`$, by the stage digit argument in Section 2 of the construction. This exceeds $`N`$ for all sufficiently large $`N`$.

It remains to count pairs of different rows in the same stage. If the stage has $`m`$ rows and every cross difference is at least $`D`$, there are $`O(mN/D)`$ such pairs of endpoints at distance at most $`N`$. For $`D\gt N`$ there are none. Otherwise, fixing one endpoint, choose one point from each other row meeting the interval of radius $`N`$ about it. These points are separated by $`D`$ and each row contributes at most two endpoints.

For the primary stage take $`m\le p^k`$ and $`D=p^{b(k)}-2p^k`$. For the replacement stage take $`m\le2p^{0.99975k}`$ and $`D=p^k`$. Summing over $`k\gt0.4s`$ gives

```math
O\left(N\sum_{k\gt0.4s}
 \left(p^{-0.01k}+p^{-0.00025k}\right)\right)
 =O(N^{0.9999}).
```

This proves the claim. Different retained rows have disjoint endpoints. Thus $`A(R(N))\gg N`$. Since $`R(N)\ll N^c`$ by the construction and $`A(x)\ll x^{1/c}`$ by the first paragraph, we obtain $`R(N)\asymp N^c`$ and $`A(R(N))\asymp N`$. Finally choose $`N=\lfloor(x/C)^{1/c}\rfloor`$ for a constant $`C`$ with $`R(N)\le CN^c`$. Then $`A(x)\gg x^{1/c}`$, as required.

The proof works for each fixed $`2.9999\le c\lt3`$. In [the construction](proof.md) use that value in the height cap and in the reserved digit positions. Increasing $`c`$ only increases the available free range, the minimum stage separation up to a constant, and the savings involving $`c(k-l)`$ in [the local count](counts.md). The layout bounds and the remaining exponents hold uniformly throughout this interval. Thus the counting exponent and endpoint exponent can also be chosen reciprocally throughout this range.
