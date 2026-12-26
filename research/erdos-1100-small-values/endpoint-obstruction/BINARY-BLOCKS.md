# Binary weight blocks in Erdős #1100

Let the score of a positive weight vector be the number of adjacent disjoint subsets in its strictly increasing subset-sum order. All weight vectors considered below have distinct subset sums. This model transfers to squarefree integers as explained in the [research note](../README.md). The full problem asks for the asymptotic growth of the maximum score.

## Statement

Fix $`m\ge1`$ and $`q\ge0`$. With $`m`$ weights equal to $`1,2,\ldots,2^{m-1}`$ and any $`q`$ further positive weights, the score is at most
```math
m+\frac{3^q-1}{2}F_{m+2}.
```
For one added weight the exact maximum is $`F_{m+2}+m-1`$.

More generally, let the first $`m`$ weights be $`2^i+e_i`$ for $`0\le i<m`$, and put $`E=\sum_i|e_i|`$. With any $`q`$ additional weights, the score is at most
```math
\left(\lfloor1+2E\rfloor+\frac{3^q-1}{2}(\lfloor2+4E\rfloor+1)\right)F_{m+1}.
```
The same results hold after a common positive rescaling. In particular, a construction with $`k=m+q`$, $`q=o(k)`$, and $`\log(1+E)=o(k)`$ cannot have exponential base larger than the golden ratio. The argument imposes no ordering condition on the perturbed binary block.

## Binary shifts and Stern’s sequence

For $`0\le d\le 2^m`$, let $`C_m(d)`$ count the integers $`x`$ with $`0\le x<2^m-d`$ whose bit sets are disjoint from those of $`x+d`$. Set $`C_m(d)=0`$ for $`d>2^m`$. For negative differences the count for the absolute value applies by interchanging the two integers.

Splitting on the low bit gives
```math
C_m(2j)=C_{m-1}(j),\qquad
C_m(2j+1)=C_{m-1}(j)+C_{m-1}(j+1).
```
For even offset, the input and output have the same low bit, so both must have low bit zero. For odd offset, input low bit zero produces output low bit one and no carry. Input low bit one produces output low bit zero and a carry, increasing the remaining offset by one. The initial row is $`(C_0(0),C_0(1))=(1,0)`$. This is a reversed row of Stern’s diatomic array. The Fibonacci extremum for the array is classical. [Lansing, *Largest Values for the Stern Sequence*](https://cs.uwaterloo.ca/journals/JIS/VOL17/Lansing/lansing2.pdf)

An adjacent pair $`(a,b)`$ at depth $`m-1`$ gives pairs $`(a,a+b)`$ and $`(a+b,b)`$ at depth $`m`$. Its larger and smaller coordinates at depth $`m`$ are at most $`F_{m+1}`$ and $`F_m`$, respectively, by induction from $`(1,0)`$. Updating the smaller entry at every stage attains both bounds. Consequently every shift contributes at most $`F_{m+1}`$, and the maximum sum of counts for two consecutive shifts is $`F_{m+2}`$.

## Exact binary block

A subset $`B`$ of the extra coordinates defines a translated copy of $`0,1,\ldots,2^m-1`$. Within a copy, disjoint adjacencies are possible only in the unshifted copy indexed by $`B=\varnothing`$. Its adjacent disjoint binary indices are precisely $`(2^j-1,2^j)`$ for $`0\le j<m`$. This follows by checking the bits that stay unchanged when adding one.

An adjacency between two copies in the full order must also be adjacent in their two-copy order. The two extra-coordinate subsets must be disjoint. There are $`(3^q-1)/2`$ unordered pairs of distinct disjoint extra-coordinate subsets, since each coordinate can belong to either subset or neither, and the all-neither choice gives the only equal pair.

For two copies with overlapping ranges and offset $`t>0`$, distinctness requires $`t`$ to be nonintegral. Put $`d=\lfloor t\rfloor`$. Their crossing neighbors have binary index difference $`d`$ or $`d+1`$, because the copies interleave on the common range. This accounts for at most $`C_m(d)+C_m(d+1)\le F_{m+2}`$ disjoint pairs. Disjoint ranges allow only one crossing adjacency, which satisfies the same bound. Summing yields the first assertion.

For one extra weight and $`0<t<2^m-1`$, the crossing count is exactly $`C_m(d)+C_m(d+1)`$, since there are just the two copies. The original copy contributes the disjoint edges ending at powers of two at most $`d`$. Its contribution is the bit length of $`d`$, with zero counted as length zero. Outside the overlap, the total is $`m+1`$.

For $`m\ge2`$, the adjacent-count pair for $`d`$ can be reached by applying the two pair updates along the $`m`$ bits of $`d`$, most significant bit first. When $`d<2^{m-1}`$, its bit length is at most $`m-1`$. When $`d\ge2^{m-1}`$, the first update is $`(a,b)\mapsto(a+b,b)`$, which leaves the initial pair $`(1,0)`$ unchanged, so the count sum is at most $`F_{m+1}`$. Thus the total is at most $`F_{m+2}+m-1`$ in either half. It is attained by taking the first two bits to be $`0,1`$ and subsequently updating the smaller coordinate. The count sum then attains $`F_{m+2}`$ and $`d`$ has bit length $`m-1`$. The $`m=1`$ case has maximum two directly.

## Perturbed binary block

Write $`s_x=x+\delta_x`$ for the sum indexed by the binary digits of $`x`$. For any indices $`x,y`$, we have $`|\delta_x-\delta_y|\le E`$, since each term in their difference has coefficient $`-1`$, zero, or one. Each step of the path $`s_0,s_1,\ldots,s_{2^m-1}`$ has size at most $`1+E`$. This path starts at the minimum and ends at the maximum, by positivity. Any gap in the sorted sums is crossed by some step of the path, so sorted consecutive sums also have gaps at most $`1+E`$.

For an adjacent pair from the empty-extra copy this gives $`|x-y|\le1+2E`$. Each positive integral difference gives at most $`F_{m+1}`$ disjoint pairs, including when the binary indices are in reverse order in the perturbed order. All other copies share at least one extra coordinate internally.

For different copies whose ranges overlap, the union also has maximum gap at most $`1+E`$. In fact an open gap between consecutive entries lies within at least one of the two ranges, as it cannot cross a range endpoint. If the offset between the copies is $`t`$, a crossing adjacency therefore requires $`|x-y-t|\le1+2E`$. There are at most $`\lfloor2+4E\rfloor+1`$ possible integral differences. Each contributes at most $`F_{m+1}`$ disjoint pairs. As above, disjoint ranges contribute at most one. Combining the cases gives the perturbed bound.

## What the bound rules out

Adding a fixed or sublinear number of arbitrary exceptional weights to a binary block cannot turn a strong finite example into an exponential improvement. Even allowing subexponential total error in the binary weights leaves this obstruction in place. This is a restriction on the proposed construction. It gives no general upper bound on $`g(k)`$ beyond what is already known.

The exact single-extra formula was checked by direct subset sorting for every shift chamber through $`m=10`$. The checker also compared the exact-block and perturbed-block bounds with direct sorting on 260 and 1,049 configurations, respectively. The proof above establishes the statements for all dimensions. The next lower-bound attempt should use a family whose order is governed by more than a binary block with sparse exceptions.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 binary_blocks.py
```
