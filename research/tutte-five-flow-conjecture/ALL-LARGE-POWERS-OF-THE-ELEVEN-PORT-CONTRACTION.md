# All sufficiently large powers of the eleven-port contraction are positive

Consider a cyclic eleven-edge cut with two leafless shores in a smallest cubic five-flow counterexample with no cyclic cut of size at most nine. In particular this applies if its minimum cyclic cut has size eleven. For every sufficiently large integer $`N`$ there are $`N`$ normalized nowhere-zero capped flows on each shore whose total physical current agrees at every cut edge. The cutoff can be taken independent of the graph. The general one-copy conclusion remains open. A separate physical example below has exact residue agreement at every power from two onward and fails at one within its prescribed parity.

Let $`X_A,X_B\subset\{1,2,3,4\}^{11}`$ be the normalized trace sets. Use the same orientation from the first shore to the second. Every cap comprising four pairs and a triple extends on either shore. For each cap we can use the normalized baseline $`f`$ with triple a permutation of $`(1,1,3)`$ and its double $`[2f]_5`$ in positive representatives. Each sums to 25. If $`S`$ is the set of even entries of $`f`$, then

```math
 f+2[2f]_5=5(\boldsymbol 1+\boldsymbol 1_S).                           \tag{CP1}
```

The set $`S`$ contains exactly one endpoint of each pair. All pairs are allowed since both shores are leafless. At a minimum cyclic cut a leaf could be moved across to reduce its size while preserving both cycles. [Cap extension and normalization](COMMON-MEAN-CURRENTS-ACROSS-ELEVEN-PORT-CAP-SECTIONS.md). [A positive contraction with at most 222 copies](TWO-COPY-HISTOGRAMS-AND-ODD-BLOCK-CAPS.md).

## The face containing zero

Write $`C=X_A-X_B`$. Its convex hull contains zero by CP1 and the cap separation theorem. Choose $`w`$ exposing the smallest face containing zero, with $`\max_{c\in C}w\cdot c=0`$. Take $`w=0`$ if that face is the whole polytope. Write $`X'_A`$ for the maximizers and $`X'_B`$ for the minimizers on the respective trace sets. Their extremal weights are equal. The elements of $`C`$ on the face are exactly $`C'=X'_A-X'_B`$.

Order the ports so that $`w_1\ge\cdots\ge w_{11}`$. On the first shore pair consecutive labels among the highest eight, and on the second among the lowest eight. Every first selection has weight at least $`w_2+w_4+w_6+w_8`$ and every second selection at most $`w_4+w_6+w_8+w_{10}`$. The weight of the first mean in CP1 divided by three is at most the second by the exposed face. Thus $`w_2=w_{10}`$ and the middle nine weights are equal. Put $`u=1,v=11`$. Any cap with $`u,v`$ in its triple has every selection on the middle nine, all with equal weight. Taking such a cap on both shores attains the common extremum in CP1. Both $`f`$ and $`[2f]_5`$ therefore belong to their respective exposed sets for every realizing baseline on these caps.

If $`w`$ is nonconstant, both extreme labels must be repeated entries in every such baseline. Indeed, let $`a=w_u-w_2`$ and $`b=w_2-w_v`$. Equality of the weights of $`f`$ and $`[2f]_5`$, which also have the same total 25, gives $`a d_u=b d_v`$ for their increments at these labels. A repeated entry increments by one and an exceptional entry by minus two. Neither increment vanishes. Hence both gaps are positive, the increments have the same sign, and there is only one exceptional entry. Both increments are one and $`a=b`$.

## A circle test for choices of pair endpoints

Give $`2k+1`$ labels phases in $`\mathbb R/\mathbb Z`$. In each matching of $`k`$ pairs, a selection takes one endpoint of every pair. If a fixed phase sum occurs for every matching, exactly one phase class has odd multiplicity.

Fix pairs of identical phase until the remaining labels are all distinct. The fixed pairs have a known common contribution, so the smaller problem still admits a single prescribed sum for every matching. If at least three distinct phases remain, write their number as $`2j+1`$. Order real lifts as $`x_1<\cdots<x_{2j+1}<x_1+1`$ and extend by $`x_{i+2j+1}=x_i+1`$. Pair the next $`2j`$ labels starting at $`i`$ consecutively. Every possible phase sum for that matching lies on the projection of
```math
 [L_i,L_{i+1}],\qquad L_i=x_i+x_{i+2}+\cdots+x_{i+2j-2}.
```
Each interval has positive length. Each two consecutive intervals together have length strictly less than one, since they use only $`2j`$ of the $`2j+1`$ positive cyclic gaps. Their images meet only at their common endpoint. A phase present for every matching would have to coincide with every such endpoint, although consecutive endpoints differ. Thus a single label remains. Pairing all the others shows also that the prescribed sum is unique.

## Every additive character constant on each exposed set has the same value on both

Let the character be $`\chi(x)=\sum_i\theta_i x_i`$, with values in $`\mathbb R/\mathbb Z`$. Suppose its values on $`X'_A,X'_B`$ are the respective constants $`\alpha_A,\alpha_B`$. Put $`\gamma_i=5\theta_i`$ and $`\Delta=\alpha_A-\alpha_B`$. For any matching on the middle nine, CP1 gives a selection on each shore with phase sum, in phases $`\gamma_i`$, respectively $`3\alpha_A-\sum_i\gamma_i`$ and $`3\alpha_B-\sum_i\gamma_i`$. The circle test shows that just one of the middle nine phases has odd multiplicity. Pairing equals there forces the same selection sum on both shores, so $`3\Delta=0`$.

Suppose first that $`w`$ is nonconstant. Pair eight of the middle nine in pairs of equal phase and use the leftover label in the triple with $`u,v`$. A pair of phase $`g`$ contributes $`5g`$ to $`5\chi(f)`$, since its two representatives sum to five. On either shore the triple now carries one at both extremes and three at the leftover label. Consequently $`5\chi(f)`$ has the same value on both shores, so $`5\Delta=0`$.

If $`w`$ is constant, all caps lie on the face, and *any* two labels can be frozen in the triple. Removing any two phases from the eleven therefore leaves exactly one odd-multiplicity class. The eleven phases cannot all be distinct. Deleting a repeated pair shows that originally just one class has odd multiplicity. There cannot be two different even-multiplicity classes, since deleting one from each would leave three odd classes. If there are two classes and both contain a pair, make five equal-phase pairs and leave one label. Omit one of the five pairs and put it with the leftover label in the triple. The sum of the four selected phases is then forced. Omitting a pair from the other class gives a different forced sum, contradicting CP1's same prescribed sum on every cap. Thus all eleven phases are equal apart from at most one outlier.

If all are equal then the common total 25 gives $`5\Delta=0`$. Otherwise put the outlier of phase $`g'`$ and two labels of the common phase $`g`$ in the triple. The other four pairs have equal phases. The equality $`5\chi(f)=5\chi([2f]_5)`$ on each shore forces the exceptional value three onto the outlier. Indeed the triple increments are one, one and minus two, and hence three times its exceptional phase equals $`2g+g'`$. An exceptional common label would force $`g=g'`$. The triple contribution is again fixed on both shores and $`5\Delta=0`$. Since both three and five annihilate $`\Delta`$, we conclude $`\Delta=0`$.

## From characters to every sufficiently large integer

Fix $`c_0\in C'`$ and put $`\Lambda=\langle c-c_0:c\in C'\rangle_{\mathbb Z}`$. We claim $`c_0\in\Lambda`$. Otherwise the nonzero class of $`c_0`$ in the finitely generated abelian group $`\mathbb Z^{11}/\Lambda`$ is detected by a character to $`\mathbb R/\mathbb Z`$, by the cyclic decomposition of that group. The character is constant and nonzero on $`C'`$. Since every difference between the two exposed trace sets occurs in $`C'`$, it must be constant on each exposed trace set, with distinct constants. This contradicts the previous section.

It follows that there is a signed integer relation $`\sum_{c\in C'} n_cc=0`$ with $`\sum_c n_c=1`$. Write $`c_0`$ as an integer combination of $`c-c_0`$ and rearrange. There is also a relation $`\sum_c h_cc=0`$ with every $`h_c`$ a positive integer. Indeed zero lies in the relative interior of this face, so it is a convex combination positive on all its points of $`C'`$. One can choose the weights rationally since the constraints are rational, then clear denominators. Put $`L=\sum_c h_c`$. For sufficiently large $`k`$ the nonnegative relation with coefficients $`n_c+kh_c`$ has length $`1+kL`$. Nonnegative relations concatenate, so every sufficiently large length occurs by coprimality of $`L`$ and $`1+kL`$. Each summand $`c`$ is the difference of two actual normalized traces.

An explicit uniform cutoff follows by dropping the last coordinate of each difference in $`C'`$. Since the eleven coordinates sum to zero this preserves every relation. The resulting ten-dimensional integer vectors have maximum norm at most three. The Steinitz rearrangement lemma orders any zero-sum sequence of them so that its partial sums have maximum norm at most thirty. In a sequence having no proper nonempty zero-sum subsequence, the partial sums before the final return are therefore distinct points of $`[-30,30]^{10}\cap\mathbb Z^{10}`$, so its length is at most $`61^{10}`$. Such sequences generate all feasible lengths by successive splitting. [Eisenbrand and Weismantel, §1.2, Theorem 1 and its dimension bound](https://arxiv.org/pdf/1707.00481#page=3).

Some positive length $`n_0\le222`$ occurs by OB1. Every zero-sum sequence in $`C`$ lies entirely on the exposed face, so this length is available in $`C'`$. The generating lengths have greatest common divisor one. Modulo $`n_0`$ one can reach every residue by adding them, in at most $`n_0-1`$ steps by taking a shortest path in the directed residue graph. Each residue thus has a representative at most $`221\cdot61^{10}`$. Adding copies of the length-$`n_0`$ relation gives every $`N\ge221\cdot61^{10}`$.

## Full histograms can agree at every power above one

In the [two eleven-cycles](TWO-COPY-HISTOGRAMS-AND-ODD-BLOCK-CAPS.md#two-identical-boundary-histograms-with-disjoint-one-copy-supports) keep the same parity $`S=\{4,5,6,7\}`$. In that example's notation the following three sets $`T`$ extend on the first shore and the next three on the second:
```math
 \begin{aligned}
 &\{0,1,2,4,8\},\quad\{0,2,3,4,5\},\quad\{0,3,5,6,7\},
 \\ &\{0,1,2,3,6\},\quad\{0,2,4,5,7\},\quad\{0,3,4,5,8\}.
 \end{aligned}
```
In each cyclic order every listed trace omits a partial sum modulo five, as checked below. The two rows have equal membership counts label by label, hence equal residue histograms by OB2. Concatenating with the two-copy witnesses gives equality of the four residue counts at every label for **every** $`N\ge2`$. The exhaustive one-copy test rules out that parity on the base graph. Thus even positivity at every higher power does not imply one-copy descent for physical boundary supports. This example has cyclic connectivity four; the theorem above treats leafless cuts in the minimum-counterexample reduction.

```python
from collections import Counter

orders = (tuple(range(11)), (2, 3, 0, 8, 9, 1, 5, 4, 7, 6, 10))
rows = (
    ((0, 1, 2, 4, 8), (0, 2, 3, 4, 5), (0, 3, 5, 6, 7)),
    ((0, 1, 2, 3, 6), (0, 2, 4, 5, 7), (0, 3, 4, 5, 8)),
)
even = {4, 5, 6, 7}
for order, row in zip(orders, rows):
    for high in row:
        current, partial = 0, {0}
        for i in order:
            current = (current + 1 + (i in even) + 2 * (i in high)) % 5
            partial.add(current)
        assert current == 0 and len(partial) < 5
assert Counter(i for high in rows[0] for i in high) == Counter(i for high in rows[1] for i in high)
```
