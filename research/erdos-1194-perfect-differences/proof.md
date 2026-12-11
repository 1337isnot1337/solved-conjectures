# A power saving for endpoints in an integer perfect difference set

**Theorem.** There is a set $`A`$ of positive integers in which each $`n\ge 1`$ has exactly one representation $`n=a_n-b_n`$, with

```math
a_n\ll n^{2.9999}.
```

This concerns the upper bound in [Erdős problem 1194](https://www.erdosproblems.com/1194). It leaves the optimal exponent open. The [source audit](README.md) describes the earlier cubic bound with a logarithmic saving.

## 1. Outline

Call two proposed endpoints at distance $`n`$ a **row**, with label $`n`$. We want one row available for each label. Some rows will be omitted because their labels have already been measured by other endpoints.

We work at levels indexed by the digit length of the label. Within one stage, a **cross difference** will mean a positive difference between endpoints in *different rows of that stage*. Two devices allow us to deal only with these differences.

- Sparse digits identify the stages in an equality of sums. This reduces the problem to separating cross differences and omitting rows that would repeat a difference.
- We decide on all primary locations first, including those arbitrarily far in the future. After discarding a small fraction of rows, we count how many of the remaining cross differences lie in a given interval near zero. This makes it possible to place replacements for discarded rows without creating a problem at any later primary stage.

The main work is to get both a power saving on the number of discarded rows and a uniform bound on the short cross differences. For close levels, two of three quadratic tests are always common. For distant levels, random linear maps make coincidences rare. We use the following precise construction, proved in [the field tests](codes.md) and [the counting argument](counts.md).

## 2. The stages and their reserved digits

Fix a prime $`p\gt10^{10^{12}}`$ and put

```math
c=2.9999,\qquad H(k)=\lfloor ck\rfloor,\qquad
b(k)=\lceil1.01k\rceil,\qquad M=10^9.
```

A label is at level $`k`$ if it has $`k`$ digits in balanced base $`p`$. Thus $`(p^{k-1}+1)/2\le n\le(p^k-1)/2`$. Every level has a primary stage and a replacement stage, in that order. We order stages first by level.

An endpoint of a stage at level $`k`$ has a low part of absolute value below $`2p^k`$ plus a sum of digits times $`p^i`$ with $`k\le i\lt H(k)`$. All of the latter digits lie in $`[0,p/8)`$. The low part may be signed. The primary stage uses zero digits below position $`b(k)`$ in the latter sum.

We use the following elementary way of assigning distinct numbers to identifiers. For $`0\le i\le J`$ set

```math
v_i=(4J^2+1)i+i^2.
```

These form a Sidon set including zero. Equality of two sums forces equality of the sums of the indices, since the discrepancy of the quadratic terms has absolute value at most $`2J^2`$. Now the sums of the squares agree too, giving the same unordered pair of indices.

Divide the levels into consecutive blocks $`[jM,(j+1)M)`$. Reserve the digit at position $`r_j=H(jM)-1`$ for the block. A stage from that block writes its own $`v_i`$ there, where $`J=2M`$ and $`i`$ ranges from 1 to $`2M`$ in stage order. At the reserved positions of other blocks in its high part, it writes zero. These digits are less than $`p/8`$. For all sufficiently large $`k`$ the stage's own position exceeds $`b(k)`$. There are fewer than $`10^{-8}k`$ reserved positions through $`H(k)`$ for large $`k`$.

Here is the separation principle for these digits. In a four-term equality with maximum level $`k`$, the two sums agree digit by digit at every position $`i\ge k+2`$. Indeed the four low parts and all the digit contributions below $`k+2`$ have total absolute value bounded by

```math
8p^k + \frac{4p}{8}\frac{p^{k+2}-1}{p-1}\lt p^{k+2}.
```

Their signed combination is a multiple of $`p^{k+2}`$, hence zero. Successive reduction modulo $`p`$ proves the assertion. The same argument works for equality of two endpoints. At each visible reserved digit, the two multisets of stage identifiers from that block must therefore agree, filling missing places with zero.

In particular, endpoints from different stages are distinct. A difference between an endpoint at level $`k`$ and one from any earlier stage has magnitude greater than $`p^k`$ for large $`k`$, by the reserved digit of the block containing $`k`$. Indeed at the highest differing digit at or above that position the discrepancy is at least one unit, while the tail has absolute value less than half that unit. Conversely, if a stage's reserved position is below $`k+2`$, every endpoint of that stage is below $`p^{k+4M}`$. This follows from the block length and the upper bound $`p^{H(l)+1}`$ on the endpoints of level $`l`$.

## 3. Primary rows

**Primary construction lemma.** For some sufficiently large $`k_0`$, there are primary stages for all $`k\ge k_0`$ with these properties.

1. They give one row of difference $`n`$ for each level-$`k`$ label except at most $`p^{0.99975k}`$ omissions. The endpoints are positive, as in Section 2, and distinct within a stage.
2. All primary cross differences, taken together over all stages, are distinct. Each at level $`k`$ exceeds $`p^{k+10M}`$.
3. For every $`l\ge k_0`$, at most $`p^{2.00005l}`$ primary cross differences are below $`p^{cl+3}`$. This includes contributions from stages later than $`l`$.

The proof in [the field tests](codes.md) and [the counting argument](counts.md) is independent of the following use of the lemma. We can increase $`k_0`$ and drop early primary stages whenever necessary.

## 4. Replacements

At level $`l`$ make a replacement row for each omitted label. Assign all positive labels of levels below $`k_0`$ to the replacement stage at level $`3k_0`$ as well. Their number is at most $`p^{k_0}`$, so each replacement stage has at most $`2p^{0.99975l}`$ rows, always of label below $`p^l`$.

Choose these rows in order of increasing stage, after fixing all primary stages. For row $`n`$ choose $`y,y+n`$, where $`y`$ has a freely chosen low part in $`[0,p^l)`$, the required reserved digits, and free digits in $`[0,\lfloor p/16\rfloor)`$ at the other positions $`l\le i\lt H(l)`$. Adding $`n`$ is part of the low contribution in Section 2. These choices are distinct and give at least

```math
p^l\lfloor p/16\rfloor^{H(l)-l-10^{-8}l}
 \ge p^{2.99989l}
```

possible $`y`$ for all sufficiently large $`l`$. They are positive because of the stage digit.

Require the new cross differences with the earlier rows of this stage to exceed $`p^{l+10M}`$ and to avoid all previously used replacement cross differences and **all** primary cross differences. Only forbidden values below $`p^{cl+3}`$ need to be counted. By the lemma, the total number of forbidden values is

```math
O\left(p^{l+10M}+p^{2.00005l}
   +\sum_{j=k_0}^l p^{2(0.99975)j}\right)=O(p^{2.00005l}).
```

For each earlier endpoint of this stage and each forbidden value, at most four choices of $`y`$ are lost. We must also exclude equality of two new absolute differences. An equality with opposite signs fixes $`2y`$, at cost $`O(p^{2(0.99975)l})`$ choices in all. With equal signs it is either the same comparison or two earlier endpoints differ by $`n`$. This last case cannot occur. Earlier row labels in the stage are distinct from $`n`$, and earlier cross differences exceed $`p^{l+10M}`$.

Thus $`O(p^{2.99980l})`$ choices are excluded. This is smaller than the supply, including at the first stage by taking $`k_0`$ sufficiently large. Induction produces all replacement rows. Every cross difference now has a unique occurrence among cross differences and satisfies the size condition of Section 3.

## 5. Selecting the set

Go through the stages in order. At the start of a stage, omit a row exactly when its label is already a difference of selected endpoints in earlier stages. Include both endpoints of every other row in this stage. Every positive label is thereby measured, and deletion preserves all the separation properties just obtained.

Suppose there is a repeated positive difference. Write the equality as one of two sums of endpoints. Let the last stage present be of level $`k`$. Its reserved digit is visible. By Section 2 it occurs equally often on both sides.

If all four endpoints are in that stage, its positive differences are unique. Its row labels are distinct and below $`p^k`$, and all its cross differences exceed $`p^{k+10M}`$ and are distinct. Otherwise exactly one endpoint from the last stage occurs on each side. After rearranging, a difference within this stage equals a difference of two earlier endpoints. We may assume both differences are positive, since cancellation gives a trivial equality.

A row label would have caused the row to be omitted. A cross difference exceeds $`p^{k+10M}`$, so at least one earlier endpoint has its own block's reserved digit visible. The two earlier endpoints must then be from the same stage by the multiset equality there. Their difference is too large to be a row label. This would repeat a cross difference, which is impossible.

Finally, every label of level $`k\ge k_0`$ has been measured by the end of that level. Its larger endpoint is at most $`p^{H(k)+1}\ll n^c`$. The finitely many labels assigned to a later stage change only the constant. This completes the proof using the primary construction lemma. [Size of the set and the R1 question](density.md) · [Audit](audit.md)
