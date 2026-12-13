# A height-four bound and four intersecting triangle exteriors

**Partial theorem for [Conway’s problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352), 12 December 2026.** In any strongly regular graph with parameters $(99,14,1,2)$, choose four triangles with a common vertex. The graph on the twelve sites outside all four closed triangle neighborhoods is a **pseudoforest**. Each connected component has at most one cycle. The result holds with either possible minimum of the negative translated lattice.

We prove a stronger inequality for arbitrary integral weights on the 24 sites outside three such neighborhoods. It also applies to every integral extension of the underlying indefinite lattice. It gives a local obstruction and leaves existence open.

## The setup

Let $Q=3I-A$, use $Q[y]=y^{\mathsf T}Qy$, and call $a=\mathbf1^{\mathsf T}y$ the charge. Fix a vertex $o$. Its fourteen neighbors form seven mate pairs called axes. Each other site is labelled by the two neighbors it shares with $o$. They lie on different axes. Each such unordered pair labels exactly one site.

Take three axes with ends $L$ and let $O$ be the other eight ends. Use [Zhang’s windmill](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/plus20-unit-windmills.md) and the notation of [the three-exterior calculation](https://github.com/1337isnot1337/solved-conjectures/blob/eae418945a98cf326e0224bca27cf9ea3d3db958/research/conway-99-triangle/triple_kernel.md).
```math
u=2e_o+\mathbf1_L,\qquad h=-Qu,\qquad W=\{ij:i,j\in O\}.
```
Thus $u$ has charge eight and $Q[u]=0$. The height vector $h$ is zero at $o$, on $L$ and on $W$. It has value one on the 48 mixed labels and two on $O$ and the twelve labels with both ends in $L$.

**Claim.** If $y$ is real, $b=Qy$ is integral and $h^{\mathsf T}y=4$, then
```math
7(Q[y]+a)\ge30.
```
Consequently $Q[y]+a\ge6$ for integral $y$ by parity.

## Moving the charge

Since $Q\mathbf1=-11\mathbf1$ and $(A+4I)Q=-2J$, both $11a$ and $2a$ are integers, so $a$ is integral. Also
```math
\mathbf1^{\mathsf T} b=-11a,\qquad (A+4I)b=-2a\mathbf1,\qquad
t=b^{\mathsf T}b=7Q[y]+2a^2
```
by $Q^2=7Q+2J$. Put $\kappa=\mathbf1/11$. The maps $y\mapsto y+u$ and $y\mapsto\kappa-y$ preserve integrality of $b$, height four and $Q[y]+a$. Indeed $Q\kappa=-\mathbf1$ and $Q[\kappa]=-9$. They act on charges by $a\mapsto a+8$ and $a\mapsto9-a$. Thus we may assume $1\le a\le4$.

If $7(Q[y]+a)\lt30$, this integer is at most 28 since $t\equiv a\pmod 2$. Now $t\ge11a$ excludes three and four. At two we must have $t=22$, so $b$ is the negative indicator of a 22-set. The displayed neighbor equation makes this set independent. Its weight against $u$ must be four. If it contains $o$ the weight is two, and otherwise it contains at most one end per selected axis. This leaves charge one with $t\le23$.

## All charge-one cases

We give the details to cover the whole translate. The shortest possible costs are 21 and 23, corresponding to squared norms $178/9$ and $196/9$ after adding $\mathbf1/9$. See [the two-shell analysis](https://github.com/1337isnot1337/solved-conjectures/blob/d8b05ebfdbf2bbbbca90a1f69844b0cddbf6bc36/research/conway-99-rooted/SECOND.md) for the known short-field descriptions. We need to exclude precisely $-u^{\mathsf T}b=4$.

Let $d_i=Qe_i$. The difference $f=b-d_i$ satisfies $Af=-4f$ and
```math
\|f\|^2=t+19-14b_i .
```
A nonzero integral negative eigenvector has squared norm at least fourteen. Indeed a coordinate of magnitude two or more needs at least eight opposite units of mass and the total sum is zero. With only unit magnitudes, each sign side has size $m$ and each vertex there has at least four opposite neighbors. Counting pairs on one side sharing a marked neighbor on the other gives $6m\le m(m-1)$. At equality the two sign sides are independent, every signed site has four opposite neighbors and all pairs in one side share both their common neighbors on the other.

* An entry of at least three forces $b=d_i$. Its height is $h_i\le2$.
* An entry two forces $t=23$ and a norm-fourteen difference with $f_i=-1$. There are four positive sites of $f$ in the neighborhood of $i$. The negative entries of $b$ occur on the other ten sites there and on the other six negative sites of $f$. These six are isolated within the negative set. Indeed their two common neighbors with $i$ are positive sites of $f$. Every negative edge consequently has third vertex $i$. If $o=i$ the height is at most two. If $b_o=-1$ it is at most three since negative edges are matched. Otherwise height four needs at least four negatives in three axes, hence a negative edge with third vertex $o$, impossible.
* If no entry exceeds one, a coordinate at most $-2$ would require at least six positive neighbors. It also spends at least one of the at most six units in $\sum_i b_i(b_i+1)/2$, impossible. Thus the remaining entries are signed units or zero.

Write $P,N$ for the positive and negative sites in this last case and $p=|P|\le6$. Then $|N|=p+11$. At a negative site there are two more positive than negative neighbors. At a positive site there are six more negative than positive neighbors. Counting the cross edges gives $e(N)=e(P)+2p-11$, with $e$ counting internal edges. Counting common neighbors of positive pairs on $N$ gives
```math
p+11+4e(N)\le p(p-1)-e(P).
```
These imply $p\ge5$, with $e(N)=0$ for five and $e(N)\le2$ for six. In the latter case the negative edges form a matching. Otherwise their central vertex sees four positives. Each of its two negative neighbors sees three positives and shares at most one with the center. Those two neighbors then share both remaining positives as well as the center. Moreover if the third point of any negative edge is zero, it sees no positive. Indeed the two endpoints see disjoint positive triples exhausting all six, and adjacency to any of those positives would give a second common neighbor with one endpoint.

If $b_o=-1$ the height is at most three. If $b_o=1$, height four requires all six selected ends negative, hence three negative edges. Finally if $b_o=0$ let $j$ be its number of positive neighbors. It has $j+2$ negative neighbors. Two-step walks into $P$ give $2p-j\ge 2(j+2)$, so $j\le2$. Height four requires four negatives on the three selected axes. Thus $j=2$ and $o$ is the zero third point of a negative edge, a contradiction. This proves the claim.

## Consequences for the shared exterior

For any adjacent pair $D$ of height-two sites and any integral $z$ supported on $W$ we have
```math
z^{\mathsf T}Qz\ \ge\ \left|(\mathbf1-2A\mathbf1_D)^{\mathsf T}z\right|.
```
In fact $y=\mathbf1_D\pm z$ has height four, and $Q[\mathbf1_D]+2=6$. The same bound works on the full set of 31 height-zero sites. For a subset $T$ of those sites, with $d$ edges to $D$, it says
```math
e(T)\le\min\{|T|+d,\ 2|T|-d\}.
```
Take for $D$ a fourth axis. Among the 24 sites of $W$ the twelve avoiding both ends of that axis have $d=0$ on every subset. They form exactly the common exterior of the four triangles. Every connected component has at most as many edges as vertices, as claimed.

## The rank-43 quotient

Take $\Gamma$ to be the free integral quotient by the kernel of $Q$, with form $Q$. Its signature is $(44,1)$ and its determinant has odd absolute value $7^{44-r}$ in the [earlier notation](WINGS.md#the-indices-and-the-grid-factor). The dual consists precisely of the rational classes with $Qy$ integral. Integrality of charge on this dual shows that $\kappa\in\Gamma$. It is characteristic since $(\kappa,y)=-a\equiv Q[y]\pmod2$ on $\Gamma$.

A site of height one and $u$ span a unimodular plane of Gram matrix
```math
\begin{pmatrix}0&-1\\-1&3\end{pmatrix}.
```
Its orthogonal complement, isometric to $u^\perp/\mathbb Zu$, is positive of rank 43. In any integral extension of $\Gamma$ in the same rational space the same plane splits off and $\kappa$ remains characteristic by odd index. Every characteristic vector of the complement lifts to a characteristic vector $\chi$ by adding $u$ on the plane. Since the determinant is odd, $\chi=\kappa-2y$ for some $y$ of the extension. Now $(u,\chi)=0$ means $y$ has height four. Consequently
```math
Q[\chi]=-9+4(Q[y]+a)\ge15
```
by the claim and parity. Equality occurs for $y$ the indicator of any of the four remaining axes. Thus the characteristic minimum of every such complement is exactly fifteen.

[Sources and scope](SOURCES.md)
