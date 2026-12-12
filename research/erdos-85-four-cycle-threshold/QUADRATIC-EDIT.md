# Quadratic deletion distance from the affine polarity graph

**Research candidate, 12 December 2026, Worker 16.** This is a partial argument for [issue #835](https://github.com/1337isnot1337/solved-conjectures/issues/835), without independent review or Lean verification. It leaves [Erdős #85](https://www.erdosproblems.com/85) open. The square-order strategy comes from [Walters et al., §5](https://zenodo.org/records/23519149). The starting point here is the [earlier deletion bound and path count](POLARITY-EDIT-LOWER-BOUND.md).

**Proposed bound.** There is an absolute $c>0$ such that for all sufficiently large powers of two $q$, every simple $q$-regular four-cycle-free graph on $q^2$ vertices, under every labeling by the affine plane over the field of order $q$, omits at least $cq^2$ edges of the simple affine polarity graph. This would raise the previous exponent from $3/2$ to $2$. It does not exclude graphs at that distance.

## Minimize the changes over labelings

Suppose to the contrary that along a sequence with $q$ tending to infinity there are such graphs with $o(q^2)$ omitted edges. Write $G$ for a labeling minimizing omissions at each order. In the old model include the loops for bookkeeping. Its symmetric matrix $P$ has row support
```math
 L_{(a,b)}=\{(x,y):y=ax-b\}.
```
The rows are exactly the nonvertical lines. The loops lie on the vertical line $Z$ with first coordinate zero. Write $S_v$ for the neighborhood of $v$ in $G$. Each row of both matrices has size $q$. Define
```math
 d_v=|L_v\setminus S_v|=|S_v\setminus L_v|,\qquad
 D=\sum_v d_v=o(q^2).
```
Indeed $D$ is twice the number of omitted simple edges plus $q$. Thus the chosen labeling maximizes total overlap. Call a vertex heavy if $d_v\ge q/4$. The heavy set $H$ has size $h\le4D/q=o(q)$.

## Light endpoints on a line

On any affine line, only $o(q)$ light vertices have an added edge to another light vertex, uniformly in the line. To see this, choose one such edge $uv$ per such root $u$ on the line. By the path count in the earlier note, there are at least $q-4$ old simple paths $u,x,y,v$ with distinct first internal vertices and distinct second internal vertices for each root. If the line is nonvertical, discard paths through its row center in either internal position, losing at most two. Discard paths missing their last edge in $G$, losing at most $q/4$ more. Each remaining path must lose its first or middle edge to avoid a four-cycle.

An oriented missing first edge fixes the root and its chosen endpoint, and hence the continuation by uniqueness of the common neighbor. An oriented missing middle edge $xy$ fixes the root at the intersection of $L_x$ with the given line, since we excluded the coinciding line. Thus if there are $r$ roots,
```math
 r(3q/4-6)\le 2D.
```
In particular $h>0$ for large $q$, since otherwise every vertex on $Z$ needs a light added neighbor to replace its loop.

## The heavy rows must exchange their old points

Put $X$ equal to the union of the lines $L_i$ for $i$ in $H$. For each heavy $i$, consider the $d_i$ points lost from $L_i$. Discard heavy points, points on another heavy line and light points having an added light neighbor. These exclusions cost $o(q)$ per line, by $h=o(q)$, the intersection bound for lines and the preceding estimate. Each surviving point lost a neighbor and must gain a heavy neighbor. These points are distinct across the lines. By symmetry each accounts for a distinct added entry in a heavy row with column in $X$. As the total number of added entries in heavy rows is exactly the sum of their losses, and all retained points there already belong to $X$, we have
```math
 \sum_{i\in H}|S_i\setminus X|=o(hq).
```

From each $S_i$ with $i$ heavy keep only points on exactly one heavy line and in exactly one heavy new row. Denote the remaining sets by $Y_i$. Removing points in multiple new rows costs at most $h(h-1)$ incidences, since distinct neighborhoods in $G$ meet at most once. After that removal, points on multiple heavy lines cost at most $\binom h2$ further incidences. Thus the $Y_i$ are disjoint and
```math
 \sum_{i\in H}(q-|Y_i|)=o(hq).
```

## Count pairs with different old lines

Across all $Y_i$, count unordered pairs within one set whose two points belong to different heavy lines. A vertical line contains at most $h$ points of $X$, so the vertical pairs contribute at most $h^2q=o(hq^2)$. Each other pair lies on a line $L_w$ with $w$ light, since the two points have different unique heavy lines. At least one of the two incidences with $w$ must be absent in $G$, or the pair has two common neighbors $i,w$. Charge the pair to one such absent incidence. It determines the point and hence $i$ by disjointness, and $L_w$ meets $X$ in at most $h$ points. The total charge is at most $hD=o(hq^2)$.

Consequently all but $o(h)$ indices have $|Y_i|=q-o(q)$ and only $o(q^2)$ pairs of different lines, by averaging both normalized errors. For such an index, let $m_i$ be the largest line class inside $Y_i$. There are at least $|Y_i|(|Y_i|-m_i)/2$ different-line pairs. Hence $m_i=q-o(q)$. All these estimates can be taken uniform on the good indices by using the square root of the mean normalized error as the exceptional threshold.

## Relabel

For each good $i$ match its new row to the heavy line containing $m_i$ of its points. This is injective, since the disjoint sets cannot each occupy over half of one line. Extend the matching arbitrarily to a permutation of the heavy labels, fixing all light labels. In a good row previously at most $3q/4$ entries agreed as ones, whereas the relabeled row agrees in at least $q-o(q)-h$ light columns. Bad rows can lose at most $q$ each. The overlap on heavy rows and light columns therefore increases by at least
```math
 (h-o(h))(q/4-o(q)-h)-o(h)q.
```
The transpose block gains equally. The light block stays fixed and the heavy block can lose at most $h^2=o(hq)$. This contradicts maximal overlap and finishes the proposed bound.
