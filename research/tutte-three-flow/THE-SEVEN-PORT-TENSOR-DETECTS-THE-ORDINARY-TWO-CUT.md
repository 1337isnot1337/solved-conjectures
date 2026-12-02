# The seven-port tensor detects the ordinary two-edge cut

Let H be a least nonfull four-pole with four-edge-connected cap, minimizing first ordinary order m and then ordinary edges. Suppose its two double port owners share a neighbor. Deleting the three vertices gives the seven-pole Z. Its old pairs are $`a,b`$ and $`c,d`$ at the former double owners, and $`T=\{r,s,t\}`$ leads to the common neighbor. Its seven port owners are distinct. Let M have these seven labels as vertices, joining two when the boundary trace with those two minority signs and five majority signs fails to extend. Simultaneous reversal preserves extension, and these twenty-one pairs specify all projective types.

**Theorem.** M has no four-cycle. The ordinary graph of Z has a two-edge cut if and only if M contains a star with four leaves and an edge on the other two labels. In the three-edge-connected case, at least ten of the twelve pairs from the four old labels to T extend. Each old pair accounts for at most one missing such type. At least twelve of the twenty-one types extend overall. Equality permits only one unlabelled missing graph: two disjoint triangles joined by a single edge and by a two-edge path, with different endpoints in each triangle.

The five forced edges of M are $`ab,cd,rs,rt,st`$. Every nonempty proper set of ordinary vertices has boundary at least five in the original cap. A five-edge shore inside Z with at least two vertices has order at least half of m and forbids exactly one of its five minority positions. There can be at most one such shore inside Z, since distinct ones are disjoint. Every proper split of Z crosses at least two ordinary edges. [Seven distinct owners and the forced missing pairs](SEVEN-DISTINCT-OWNERS-BEYOND-THE-COMMON-NEIGHBOR.md). [Sizes and supports of original five-shores](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#orders-defects-and-crossings-of-five-shores). [Classification of the two-edge cut](THE-ONLY-TWO-EDGE-CUT-IN-THE-SEVEN-PORT-REMAINDER.md).

## Two physical rewiring tests

Suppose M contains all four pairs between two disjoint label sets U and W of size two. Wire the two labels of W together, producing a five-pole with ordinary vertex set Z. Prescribing a minority at either label of U forces both ends of the wire to have opposite signs on lifting. The two minorities of Z must then be that label and one endpoint of W, so both prescribed five-types are missing. If the wired cap were four-edge-connected, the two-missing-minorities construction would give a nonfull four-pole of order at most $`|Z|+1=m-2`$. [Conversion from five ports to four](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#two-conversions-from-five-ports-to-four).

A deficient cut in the wired cap must enclose both labels of W in a proper ordinary subset with original boundary exactly five: wiring decreases a boundary by two precisely when it contains both endpoints. They have distinct owners, so this is a nonsingleton five-shore inside Z. Wiring U instead forces the same unique shore to contain both labels of U. But four distinct labels and at least two ordinary edges would already give boundary six. This proves that M is four-cycle-free in both alternatives.

Now suppose M contains a star with center p, four leaves, and an edge $`ij`$ on the remaining two vertices. Expose $`i,j,p`$, join the four leaves to one new quintic vertex and expose its last port. Prescribe plus at $`i,j`$ and minus at p and at the new exposed port. If the seven-port majority is minus, its two minorities must be $`i,j`$. If the majority is plus, its minorities must be p and a leaf. Every option is missing.

When Z is three-edge-connected, this new four-pole has four-edge-connected cap. A cut splitting Z and separating the root from the new vertex costs at least three ordinary edges plus their mutual edge. When the two vertices stay together the original ordinary cut bound applies. With Z intact the three contracted edge multiplicities are three, four and one, giving minimum cut four. The missing prescription on $`m-2`$ vertices is therefore impossible. Conversely the known two-cut classification gives, up to relabeling, the seven missing pairs $`ab,cd,st,rc,rd,rs,rt`$. The center r, its four leaves $`c,d,s,t`$ and the edge $`ab`$ give the required pattern. In this case the three labels on the large side are precisely the star center and the ends of the disjoint edge. [Exact fourteen-type response in the two-cut case](THE-ONLY-TWO-EDGE-CUT-IN-THE-SEVEN-PORT-REMAINDER.md#exactly-fourteen-seven-port-types-survive).

## How many minority types extend

Assume ordinary edge connectivity at least three. Any old label has at most one neighbor in T in the missing graph: two neighbors together with the third triangle vertex would give a four-cycle. If a and b both have neighbors in T and the neighbors differ, the edges of the triangle and $`ab`$ complete a four-cycle. If their common neighbor is q, then q is adjacent to a, b and the other two vertices of T, leaving the edge $`cd`$ outside its star. Thus only one of the six pairs between $`\{a,b\}`$ and T can be missing. The same proof applies to $`\{c,d\}`$. In particular at least one label from each old pair extends with **every** partner in T.

On the four old labels M has at most four edges, because every five-edge graph on four vertices contains a four-cycle. Together with the three in T and the two possible crossing edges this gives at most nine missing pairs. If equality holds, the four old edges form a triangle and one edge to a pendant vertex. Two old triangle vertices cannot both have neighbors in T: different neighbors give a four-cycle using their own joining edge, while a common neighbor gives a four-cycle through the third vertex of the old triangle. Thus the crossing edges start at the pendant vertex and a triangle vertex. The latter is not the pendant's neighbor, since their edge is one of the two compulsory old matching edges. The two crossing edges must go to different vertices of T, or their common endpoint and the two-edge path between their old endpoints give a four-cycle. This proves the claimed graph classification.

For example, take the triangle on T, the old edges $`ab,ad,bd,cd`$ and the two crossings $`as,cr`$. This abstract nine-edge graph has no four-cycle and no forbidden spanning star. Thus the numerical bound is sharp for these two tests. Realizability as a least four-pole remains open.

The number of labeled abstract candidates left by these two tests is **273**. The following exhaustive count fixes the two old edges and the triangle, and tests the sixteen optional edges. It reports $`1,16,88,120,48`$ candidates with five through nine missing types, respectively.

```python
from collections import Counter
from itertools import combinations

labels = set(range(7))
pairs = set(combinations(range(7), 2))
forced = {(0, 1), (2, 3), (4, 5), (4, 6), (5, 6)}
optional = sorted(pairs - forced)
counts = Counter()
for mask in range(1 << len(optional)):
    edges = forced | {e for j, e in enumerate(optional) if mask >> j & 1}
    neighbors = [{b if a == v else a for a, b in edges if v in (a, b)}
                 for v in range(7)]
    if any(len(neighbors[a] & neighbors[b]) >= 2 for a, b in pairs):
        continue
    if any(labels - {v, a, b} <= neighbors[v]
           for a, b in edges for v in labels - {a, b}):
        continue
    counts[len(edges)] += 1
assert sorted(counts.items()) == [(5, 1), (6, 16), (7, 88), (8, 120), (9, 48)]
```

All these candidates produce **exactly the same eight of eleven six-port types** when the common neighbor x is restored. In fact the five forced pairs and four-cycle exclusion alone suffice. With opposite signs on the two new external ports of x, the three incidences toward T must be monochromatic and the four old signs balanced. This extends if at least one of the complementary old pairs is available as minority. Only $`ab\mid cd`$ has both pairs absent, since two absent pairs of any other partition form a four-cycle together with $`ab,cd`$. This gives four of the six types with opposite new signs.

For equal new signs, normalize both to plus. The four old signs are then all plus or have just one plus. The signs at the T ports of Z have exactly one plus since their sum is two modulo three. Four old pluses require a minority pair inside T, and all three are absent. A unique old plus at h gives a minority pair consisting of h and the unique T plus. At least two of the three choices extend, since h has at most one missing partner in T. Thus four more types occur. The projection to six ports cannot distinguish the 273 abstract candidates. [The physical eight-type result](A-MISSING-SIX-PORT-EXCHANGE-REQUIRES-COINCIDENT-OWNERS.md).

## All tests with at most two added vertices

More generally, keep the seven ordinary incidences of Z and use free vertices and edges to make a four-pole with a four-edge-connected cap. No internal vertex or edge of Z may change, and each port is used once. If at most two ordinary vertices were added, any absent root type forces one of the two subgraphs above in M. This classifies what these tests alone can detect, regardless of the order inside Z.

Indeed, split off at newly added vertices, preserving all local edge connectivities among the other vertices, and lift flows back along the split paths. An even-degree vertex can be eliminated and an odd-degree vertex reduced to degree five. Remove loops as they arise, retaining its four labeled nonloop edges at the root: pairing two root incidences to a loop is inadmissible since the root would have fewer than four edges to Z. These are the same applications of Mader's splitting theorem used to obtain quintic ordinary vertices in the least four-pole. During the operation every lost degree is even. The sum of the new vertex degrees is odd, since the seven old boundary incidences and four root incidences total eleven and direct connections pair incidences. Thus exactly one odd vertex remains, of degree five. A missing root type survives all these splits. [Splitting at an ordinary vertex while retaining the four root labels](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#preserving-the-marked-vertex).

Let s old incidences go directly to the root. The free quintic consequently uses $`4-s`$ root incidences and $`1+s`$ old incidences. The remaining old incidences form $`3-s`$ wires. Separating all of Z from the root and free vertex costs $`1+2s`$, so $`s=2`$ or $`s=3`$.

* With three direct labels, the root prescribes two signs of one kind and a third of the other kind there. Reversing signs if necessary, the possible minority pairs are exactly the pair of prescribed pluses and the four pairs from the prescribed minus to the other labels. A missing type forces the spanning star and disjoint edge.
* With two direct labels, one wire must have opposite endpoint signs. For opposite prescribed signs at the direct labels the possible pairs are exactly the four between the two direct labels and the two wire ends. For equal prescribed signs they are the six between the two wire ends and the three remaining old labels. Either missing prescription forces a four-cycle.

In each enumeration every listed seven-trace satisfies the new vertex equation: the two wire incidences cancel and the external four-type and the seven-trace both sum to zero. Hence occurrence of even one listed minority pair suffices to lift. In the cut-free case both forbidden subgraphs have been excluded. No four-edge-connected test in this class can distinguish a candidate missing graph such as the nine-edge example from a full seven-port response by producing an absent root type.

## Minimality on the large side of a two-edge cut

In the two-cut case the large five-port shore D itself has **minimum order among all nonfull five-poles with a four-edge-connected cap**. Replacing it by any smaller such five-pole P would give a smaller four-pole: match some missing label of P to the unique missing label of D, then every trace offered by P extends on D. Five-edge splicing preserves four-edge connectivity, so the old missing root pattern would still be missing. This proves minimality. [Five-edge splice and the order comparison](FIVE-CUTS-IN-A-LEAST-NONFULL-FOUR-POLE.md#preserving-the-marked-vertex).

All five ports of D have different owners. Its one forbidden label cannot share an owner with an allowed label, since their transposition preserves the vertex equations. The four allowed labels can be permuted arbitrarily in the splice without changing the four-pole's root support, order, or ordinary edge count. If two shared an owner, attach them both to the original double owner to which D sends its two old labels. The resulting least four-pole would have parallel ordinary edges, contrary to simplicity. This reduces the two-cut alternative to an extremal five-pole with five distinct physical owners; its existence is still undecided.
