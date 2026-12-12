# A replicated five-flow contraction on three prescribed sets of ports

On a cyclic eleven-edge cut of a smallest cubic five-flow counterexample with no cyclic cut of size at most nine, some $`N\le222`$ normalized capped flows per shore have equal aggregate current at every cut edge. The caps can all be required to use a prescribed partition of the ports. At most ten different choices of shore and baseline together suffice. Two actual cyclic shores exhibit an obstruction to one-copy descent: all four residue histograms can agree with two copies while the full single-copy supports at a prescribed boundary parity are disjoint. [Normalization and the previous bound of 1,443](COMMON-MEAN-CURRENTS-ACROSS-ELEVEN-PORT-CAP-SECTIONS.md).

## Prescribe the three groups before selecting any flow

Partition the eleven labels into groups of sizes three, three and five. Require that the two ports of any leaf on either shore lie in different groups. Such a partition exists. The at most two forbidden pairs are disjoint, identical or meet at a vertex. Put one endpoint of each pair in the first group and its other endpoint in the second, using the common endpoint in the first group if necessary, then fill the vacant positions arbitrarily. Use one pair inside each three-element group and two inside the five-element group. The remaining label in each group belongs to the cap triple. These pairings avoid both forbidden pairs.

A normalized baseline $`f`$ has triple $`(1,1,3)`$ up to permutation and opposite residues on each pair. Write $`S`$ for the set of ports where its representative in $`[1,4]`$ is even. The distribution giving $`f,2f`$ weights $`1/3,2/3`$ has mean current $`5(\boldsymbol 1+\boldsymbol 1_S)/3`$. The set $`S`$ selects one endpoint of each pair and misses the triple. Every cap specified above has such a selection realized on each shore.

The two families of indicator vectors have intersecting convex hulls. In any group of size $`2k+1`$, sort the physical weights as $`w_1\ge\cdots\ge w_{2k+1}`$. On the first shore use consecutive pairs on the highest $`2k`$ labels. The contribution of every realized selection is at least $`w_2+w_4+\cdots+w_{2k}`$. On the second shore pair the lowest $`2k`$ consecutively. Every selection contributes at most the same sum. Add the three inequalities. No weight strictly separates the convex hulls. This holds for every permitted partition even when the realizing flows depend jointly on all four pairs.

## A bound for a common denominator

Express a point of intersection as convex combinations of the indicators from the two shores. Use two normalization rows and eleven coordinate rows, with opposite signs on the two shores' coordinate columns. In each group the sum of the coordinate rows is its number of pairs times the difference of the normalization rows. At an extreme feasible solution let $`r`$ be the number of positive columns and $`m`$ the least common denominator of their coefficients. These columns are independent, so $`2\le r\le2+(3-1)+(3-1)+(5-1)=10`$. The right-hand side is integral. Cramer's rule shows that every nonzero maximal minor on the positive columns is divisible by $`m`$.

Center each coordinate row of a group of size $`2k+1`$ by subtracting $`k/(2k+1)`$ times the difference of the two normalization rows, and multiply both normalization rows by $`t`$. Each transformed column has squared norm $`t^2+38/15`$, since the centered contributions are $`2/3,2/3,6/5`$. Let $`L_r`$ count the nonzero maximal minors that use both normalization rows. Centering preserves each of these determinants and scaling multiplies it by $`t^2`$. Cauchy–Binet and Hadamard give

```math
 L_r t^4m^2\le(t^2+38/15)^r.                                      \tag{OB1}
```

For $`r\le8`$ there are at least $`r-1`$ such minors. In the quotient by both normalization rows choose a coordinate basis of size $`r-2`$. All coordinate rows sum to zero there. Each basis element can therefore be replaced by some row outside the original basis, giving a distinct further basis. For ranks nine and ten delete one row from each group. The remaining rows still span with the two normalization rows, since within each group the deleted row is determined by the others. Each of the $`3\cdot3\cdot5=45`$ deletions consequently leaves a nonzero minor using both normalization rows. A rank-ten minor of this form omits exactly three coordinate rows and survives at most one deletion. A rank-nine minor omits four and survives at most two deletions, since at most two choices of one omitted row per group can be made from four rows. Thus $`L_{10}\ge45`$ and $`L_9\ge23`$.

Set $`t^2=19/30`$, so $`t^2+38/15=19/6`$. The bound on $`m^2`$ using $`L_r\ge r-1`$ increases up to $`r=8`$ and there it is below $`61^2`$. At rank nine it is below $`60^2`$ and at rank ten below $`75^2`$. Hence $`m\le74`$. Clearing denominators gives $`m`$ selections on either shore with equal indicator sums. For each selection take $`f,2f,2f`$. Their sums agree at every label using $`N=3m\le222`$ flows per shore.

## Two identical boundary histograms with disjoint one-copy supports

Give a cycle eleven distinct ports, one at each vertex. Use labels $`0,\ldots,10`$. Take the first cyclic order increasing and the second order
$`(2,3,0,8,9,1,5,4,7,6,10)`$. Join corresponding ports, oriented from the first cycle to the second. Fix the physical set of ports with even representative to be $`S=\{4,5,6,7\}`$. Every boundary trace of this parity is determined by the set $`T`$ of labels carrying three or four. Its positive representative is

```math
 x_i=1+\boldsymbol 1_S(i)+2\boldsymbol 1_T(i).                      \tag{OB2}
```

In either cycle the trace extends precisely when its total is zero modulo five and the cyclic partial sums, including zero, omit a residue modulo five. Indeed conservation fixes the cycle currents from a starting current by successively subtracting the outward port values. The omitted residue supplies a starting current avoiding zero throughout. Negating the port values on the second shore preserves the test.

At the stated $`S`$, on each shore exactly 61 sets $`T`$ extend, all of size five. The two families are disjoint. Yet on the first shore the sets

```math
 \{0,2,3,4,5\},\quad \{1,6,7,8,9\}
```

and on the second the sets

```math
 \{0,2,4,5,7\},\quad \{1,3,6,8,9\}
```

each give two actual traces. Within each pair the sets partition the same ten labels. By OB2 the two flows thus have exactly the same multiset of residues on both shores at every label. Each trace extends to a four-pair and one-triple cap, allowing the cap to vary: if $`k=|S\cap T|`$, the multiplicities of $`1,4,3,2`$ are $`k+2,k,5-k,4-k`$, permitting four opposite pairs after extracting $`(1,1,3)`$. Relabel the two sheet indices separately on each joining edge to match equal residues. This gives a nowhere-zero flow with that boundary parity on a two-sheeted graph cover. The cover is connected, since two disconnected one-sheeted copies would give a base-graph trace with that parity. On the base graph itself $`S=\{0,1,2,3\}`$ and $`T=\{0,1,4,5,7\}`$ give a common single-copy trace. The prescribed parity can therefore prevent descent even when all internal currents may vary.

The enumeration below checks the entire support, including traces of other possible totals. A cyclic cut of size below four cannot split both cycles since splitting each costs at least two edges. A shore disjoint from an unsplit cycle can contain a cycle only by containing the whole other cycle, and separating the two whole cycles costs eleven. The four-cycle on labels two and three has a boundary of size four and its complement contains a cycle (for instance the four-cycle on labels eight and nine). Hence the cyclic edge connectivity is exactly four. Single-copy gluing at a minimum cyclic eleven-cut of a smallest counterexample remains open.

```python
from itertools import combinations

first = tuple(range(11))
second = (2, 3, 0, 8, 9, 1, 5, 4, 7, 6, 10)
even = {4, 5, 6, 7}

def extends(order, even, high):
    current = 0
    partial = {current}
    for label in order:
        current = (current + 1 + (label in even) + 2 * (label in high)) % 5
        partial.add(current)
    return current == 0 and len(partial) < 5

def support(order):
    return {frozenset(high) for size in range(12)
            for high in combinations(first, size) if extends(order, even, high)}

a, b = support(first), support(second)
assert len(a) == len(b) == 61 and a.isdisjoint(b)
assert {len(high) for high in a | b} == {5}
a1, a2 = frozenset({0, 2, 3, 4, 5}), frozenset({1, 6, 7, 8, 9})
b1, b2 = frozenset({0, 2, 4, 5, 7}), frozenset({1, 3, 6, 8, 9})
assert {a1, a2} <= a and {b1, b2} <= b
assert a1 | a2 == b1 | b2 and a1 & a2 == b1 & b2
assert all(extends(order, {0, 1, 2, 3}, {0, 1, 4, 5, 7}) for order in (first, second))
```
