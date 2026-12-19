# Rigidity under edits of near-square incidence graphs

**Partial theorem for [Erdős 85](https://www.erdosproblems.com/85), 12 December 2026.** The [applications](EXTENSIONS.md) classify all sufficiently close extensions of the usual construction on $`q^2-1`$ vertices. This leaves existence far from the construction open. [Sources, attribution and author checks](RIGIDITY-AUDIT.md)

We use the path counting and optimal relabelling ideas of [the earlier polarity proof](PROOF.md) and [Worker 16's quadratic edit draft](https://github.com/1337isnot1337/solved-conjectures/blob/16ef2bd7856667afd8a37ca1b68aeea6685e2f2f/research/erdos-85-four-cycle-threshold/QUADRATIC-EDIT.md). Two points allow different orders and general incidence structures. A new edge between two rows that lost little would require many of the retained neighbours to have lost something themselves. An estimate for the leave matrix controls the concentration of uncovered pairs even on an arbitrary collection of changed rows.

## Statement

Fix $`0<\eta\le 1`$, put $`c=10^{-6}\eta^3`$ and let $`q\ge 8/\eta`$ be an integer. Let $P$ be a symmetric zero-one matrix of order $`n\le q^2`$. A diagonal one counts once. Suppose that

* every row has sum $q$,
* distinct rows have at most one common one, and
* whenever $`P_{uv}=0`$ for distinct indices, $`(P^3)_{uv}\ge\eta q`$.

Let $T$ be the adjacency matrix of any simple four-cycle-free graph of order $`m\le n+cq`$ and minimum degree at least $q$. To compare the matrices, pad the smaller with zero rows and columns up to the larger order, and identify their index sets by a bijection. A loss is an **ordered** position with $`P_{xy}=1`$ and $`T_{xy}=0`$.

**Theorem.** Suppose there is an identification with at most $`cq^2`$ losses. Then $`m\ge n`$. Under **every** identification minimizing losses, the submatrix of $T$ on the $n$ old indices is entrywise at most $P$. In particular at equal orders the matrices agree up to simultaneous row and column permutation.

There is no bound assumed on the number of added entries. If $`n\le q^2-\eta q`$ the third condition on $P$ is automatic, as shown next.

## The leave and the number of old walks

All matrix identities involving the leave use only the unpadded old indices. Write $L_v$ for the support of row $v$ of $P$ and $S_v$ for the support in $T$. Let $B$ join distinct old indices whose rows in $P$ are disjoint. Then, with $J$ the all-ones matrix,
```math
 P^2=J+(q-1)I-B,\qquad
 B\mathbf1=b\mathbf1,\qquad b=n-1-q(q-1)\le q-1 .
```
In particular $B$ commutes with $P$. For $`P_{uv}=0`$, we have $`(P^3)_{uv}=q-(PB)_{uv}\ge q-b`$. This proves the automatic case.

For any set $F$ of $h$ old indices, we will use
```math
 \|BP\mathbf1_F\|_2^2
 =b^2h^2+(q-1)\|B\mathbf1_F\|_2^2
       -\mathbf1_F^{\mathsf T}B^3\mathbf1_F
 \le 2q^2h^2 .
```
Indeed the last term is subtracted and has nonnegative magnitude. Every column of $B$ has Euclidean norm $`\sqrt b`$, so $`\|B\mathbf1_F\|_2\le h\sqrt b`$.

In $T$ every degree is at most $q+1$. At a vertex of degree $d$, its neighbours supply at least $`d(q-1)`$ distinct ends of nonreturning two-edge walks by four-cycle-freeness. But $`m-1<(q+2)(q-1)`$.

## Light rows cannot gain edges to one another

Use an optimal identification. Write $`d_v=|L_v\setminus S_v|`$ and $`D=\sum_v d_v\le cq^2`$. Mark the old indices with $`d_v\ge\eta q/8`$ and also all indices present only in the new graph. An index present only in the old matrix is automatically marked. Write $F$ and $F'$ for the marked indices present on the old and new sides, respectively, and $h,h'$ for their sizes. The number $H$ of marked indices satisfies
```math
 H\le 8D/(\eta q)+cq\le 9\cdot10^{-6}\eta^2 q.
```
Call the unmarked indices light.

Let $R$ consist of light $u$ with some light $v$ such that $`T_{uv}=1`$ but $`P_{uv}=0`$. Choose one such $v$ for each $u$. There are at least $`\eta q`$ old walks $`u,x,y,v`$ of length three. The first internal indices $x$ are distinct, since $`x\ne v`$ and $`y\in L_x\cap L_v`$. Likewise the second internal indices are distinct. At least $`3\eta q/4`$ walks retain both end edges. Each loses the middle entry $xy$, or the distinct rows $u,y$ of $T$ would share both $x$ and $v$. This reasoning allows loops in $P$.

For any old $i$, use these walks for all $`u\in R\cap L_i`$, discarding the at most one walk per root with $`x=i`$. An ordered missing middle entry $xy$ now fixes $u$ by $`u\in L_x\cap L_i`$. It then fixes the chosen $v$. Thus
```math
 |R\cap L_i|\,(3\eta q/4-1)\le D,\qquad
 |R\cap L_i|\le 2D/(\eta q).
```

Return to just one chosen pair $u,v$. In each of the at least $`3\eta q/4`$ walks retaining both ends, $x$ has a loss and $`x\in L_u\cap S_u`$. At most $H$ such $x$ are marked. A light $x$ with a loss must gain a neighbour since its new degree is at least $q$. Either $`x\in R`$, or it gains a neighbour in $F'$. In the latter case $x$ is a common neighbour in $T$ of $u$ and a marked vertex, so there are at most $h'$ such indices. This would give
```math
 3\eta q/4\le H+h'+2D/(\eta q)\le 20\cdot10^{-6}\eta^2 q ,
```
which is impossible. Therefore $R$ is empty.

## Recovering the marked rows

Suppose $`h>0`$. For each $`i\in F`$ take the set $X_i$ of light points on $L_i$ that are on no other marked old row. Then
```math
 |X_i|\ge q-H-(h-1)>q/2.
```
For every $`x\in X_i`$ choose a marked new row $`j(x)\in F'`$ containing $x$. There must be one. The light point $x$ had a marked neighbour in $P$ and cannot gain any light neighbour. Its degree cannot decrease.

Put $`X=\bigcup_i X_i`$ and let $Y$ be the light points in the union of the marked new rows. Count ordered pairs
```math
 x\in X_i,\qquad y\in S_{j(x)}\cap Y,\qquad y\notin L_i .
```
These are distinct points. Call the count $W$. Those with $`B_{xy}=1`$ contribute at most
```math
 \mathbf1_Y^{\mathsf T} BP\mathbf1_F
 \le \sqrt{(q+1)h'}\,\sqrt{2}qh
 \le 2\sqrt{H/q}\,hq^2 .
```
Here $`\mathbf1_X\le P\mathbf1_F`$ entrywise.

For each remaining pair let $w$ be its unique common old neighbour. This row is light because $i$ is the unique marked old row through $x$ and misses $y$. At least one of $wx,wy$ is lost, since $w$ and $`j(x)`$ are distinct and the latter contains both points in $T$.

* If $wy$ is lost, charge it. For a fixed ordered loss $wy$, there are at most $h$ choices for $x$, one per old intersection $`L_i\cap L_w`$.
* Otherwise charge $wx$. This fixes $`j(x)`$, and $y$ is determined by $`S_w\cap S_{j(x)}`$.

Consequently $`W\le 2\sqrt{H/q}\,hq^2+(h+1)D`$.

Write $`a_i=\max_{j\in F'}|L_i\cap S_j\cap Y|`$. Each root in $X_i$ contributes at least $`q-H-a_i`$ pairs to $W$. Since each such set has more than $`q/2`$ roots, averaging over roots in each set gives
```math
 \sum_{i\in F}(q-a_i)
 \le hH+2W/q
 \le hq\left(H/q+4\sqrt{H/q}+4D/q^2\right)
 < \eta hq/80 .
```

For every $i$ with $`a_i>3q/4`$ match $i$ to a maximizing $j$. These matches are injective. Two different old rows meet in at most one point and a new row has at most $q+1$ points, whereas $`3q/2>q+2`$. Extend these matches to a permutation of the marked indices, including padding, keeping light indices fixed. Compare overlap of ones on marked rows and light columns. Before the permutation it was at most $`(1-\eta/8)hq`$. Afterwards it is at least
```math
 hq-4\sum_{i\in F}(q-a_i)>(1-\eta/20)hq ,
```
because discarding a row with $`a_i\le 3q/4`$ costs at most four times its deficit. The transpose gains equally, and the marked square can lose at most $`h^2`$ ones. Since $`h\le H`$, total overlap strictly increases. This contradicts optimality.

So $`h=0`$. In particular no old index is absent from the new graph. Every old index is light and the light rows gained no edges to one another. This proves the theorem.
