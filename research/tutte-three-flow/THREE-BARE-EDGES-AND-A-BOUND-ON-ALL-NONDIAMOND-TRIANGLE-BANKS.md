# Three bare edges and a bound on all nondiamond triangle banks

The subsequent [four-bare-edge theorem](FOUR-BARE-EDGES-IN-A-MINIMUM-QUINTIC-THREE-FLOW-OBSTRUCTION.md) excludes the three-edge equality case analyzed below.

In a globally vertex-minimum simple quintic four-edge-connected counterexample to the three-flow conjecture, let a **bare edge** be one in no triangle, and let $q$ count these edges. The remaining edges partition into triangle-trees by following triangles across shared edges. Call the resulting subgraphs banks and write $k$ for the number of connected components of their union, omitting sites incident only with bare edges. A diamond is a four-clique with one edge deleted. [Triangle-bank decomposition in a minimum](ROUTING-THE-EDGES-IN-NO-TRIANGLE-THROUGH-A-BOUNDED-TRANSFER-TREE.md).

**There are at least three bare edges, and $q\ge 3k$.** If there are exactly three, they form a matching. The bank union is connected and consists of exactly four single-triangle banks and possibly additional diamond banks. Distinct banks can meet at vertices. At arbitrary $q$, the sum of the orders of all banks other than diamonds is at most $18q-42k$. The number of diamonds and the value of $q$ can still grow.

## A rank condition that gives every physical demand

Let $B$ be a triangle-tree with $t$ faces. Work over the ternary field. Its vertex space of balanced demands has dimension $t+1$. The colour moment is the dot product with the proper three-colouring, assigning the values zero, one and two to its colours. In its kernel the face-incidence columns form a basis. A balanced demand is missed precisely when it is in that kernel and every face coordinate is nonzero. [Exact triangle-tree boundary theorem](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md).

For each face extend its coordinate functional linearly from the colour kernel to the balanced space. Take the three sums of this extension with multiples of the colour moment. Vanishing of any one of the resulting forms certifies that the bank realizes the demand. Conversely, every realized demand annihilates at least one form. On the kernel this is the face-coordinate test, and off the kernel there is a unique multiplier for each face giving zero. Together the forms span the entire dual space since their differences give the colour moment and their restrictions give the coordinate basis on the kernel.

For a collection $A$ of edge-disjoint banks form the bipartite incidence graph on its banks and their physical sites. Write $h(A)$ for the dimension of its cycle space, with $h(\varnothing)=0$. If $h(A)\ge |A|$ for some nonempty collection, choose an inclusion-minimal such collection $S$. Its incidence graph is connected by additivity over components. **The physical union of the banks in $S$ realizes every balanced demand.**

Indeed, orient all incidence edges from a bank to a physical site. For a prescribed balanced demand on the union, assign ternary values on the incidence edges summing to that demand at the sites and to zero at each bank. Such an assignment exists by connectedness, for example by solving along a spanning tree. The space of adjustments is the cycle space $C$ of the incidence graph. For $X\subseteq S$, the rank on $C$ of all the certificate forms from banks in $X$ is
```math
h(S)-h(S\setminus X).
```
Their local spans are full, so their common kernel consists exactly of adjustments zero on all incidences at $X$. Those are precisely the cycles of the remaining incidence graph. Minimality gives rank at least $|X|$ for every $X$, including the whole collection. Rado's independent-transversal theorem selects one actual certificate form per bank whose restrictions to $C$ are independent. Evaluation on these forms maps $C$ onto the whole space of $|S|$ ternary coordinates. One adjustment therefore sets every selected form to zero simultaneously. Realize the resulting demands on the edge-disjoint banks and combine their flows. [Rado's theorem, Theorem 11.2.2 in Oxley](https://www.math.ens.psl.eu/~benoist/refs/Oxley.pdf#page=425).

In the putative minimum this union cannot occur. If the union is proper on vertices, contract it, discard loops and use the smaller four-edge-connected graph's flow. Orient any remaining internal edges and prescribe the residual demand on the union. In the spanning case orient the other edges directly and again realize the residual demand. Thus every nonempty connected bank collection has cycle rank strictly below its number of banks. In particular, if there are $c$ banks in all, then $h\le c-k$.

## Counting the banks and the bare edges

Let $n$ be the native order and $n_0$ count the sites in no bank. A bank on $v$ vertices has $2v-3$ edges. Count edges of the physical graph and then edges minus vertices plus components of the incidence graph. These counts give
```math
\sum_B(2|V(B)|-3)=5n/2-q,\qquad
h=n/4-q/2+c/2+n_0+k .
```
Consequently $n+4n_0+8k\le2c+2q$.

Write $n_j(B)$ for the number of vertices of degree $j$ in a bank. All its degrees lie between two and five. Each bank has at least two degree-two vertices, called ears. This follows by induction in the construction of a triangle-tree. After the first attachment there are two nonadjacent ears. Later attachment to an edge consumes at most one member of a nonadjacent pair of ears, and the new ear is nonadjacent to every retained ear of that pair. Put
```math
\Delta=\sum_B(n_2(B)-n_3(B)),\qquad
s_B=2n_2(B)-4+n_4(B)+n_5(B),\qquad S=\sum_B s_B.
```
At an ordinary site the local degree contributions are either five or two plus three. Either way its contribution to $\Delta$ is zero. At a site with $r\ge1$ bare incidences the contribution is at most $2r$. Equality requires one bare incidence and two degree-two bank incidences. Thus $\Delta\le4q$.

The bank degree sum gives $2n_2(B)+n_3(B)-n_5(B)=6$. In particular
```math
5n/2-q=5c-2\Delta+2S,\qquad
2\Delta=3S-3N_4-5N_5,
```
where $N_j=\sum_B n_j(B)$. Combining with the upper bound on $n$ gives
```math
2S+10n_0+20k\le4q+2\Delta,\qquad
60k+30n_0+6N_4+10N_5\le12q+2\Delta\le20q.
```
If there is a bank, $k\ge1$ gives $q\ge3$. If there are no banks, every edge of the simple quintic graph is bare and the same lower bound holds directly. When $q=3$, equality gives $k=1$, $n_0=N_4=N_5=0$ and $\Delta=12$. The six bare ends are distinct and all split two plus two between banks. The only possible bank degree counts are three ears on a triangle, or two ears and two degree-three vertices on a diamond. Each triangle contributes three to $\Delta$ and each diamond contributes zero, so there are exactly four triangle banks. The incidence cycle rank then equals $c-1$.

Finally, $s_B$ is nonnegative. It vanishes precisely on diamonds. The order of each bank is $6-n_2(B)+n_4(B)+2n_5(B)\le4+2s_B$. A nondiamond has $s_B\ge1$ and contributes at most $6s_B$ vertices. Their orders therefore sum to at most $6S\le36q-30n_0-60k$. Shared sites are counted in each incident bank in this estimate. This proof gives a size bound for every nondiamond bank together even when their incidence graph has arbitrarily many cycles.

## Counting by the number of banks at a physical site

A shorter identity gives a stronger order bound. Let $P_i$ count the physical sites belonging to exactly $i$ banks. Only $i=0,1,2$ occur, with $P_0=n_0$. The incidence graph has $P_1+2P_2$ edges, and the physical edge sum over all banks is $2(P_1+2P_2)-3c$. Thus
```math
h=P_2-c+k,\qquad
2q=5P_0+P_1+3(c-h+k)\ge5P_0+P_1+6k .
```
In particular the number of sites belonging to just one bank is at most $2q-5P_0-6k$.

Every bank of order at least five has an internal site of degree at least four, since a triangle-tree of maximum degree three is a triangle or a diamond by the degree sum. Every such high-degree site belongs to just one bank. The number of banks of order at least five is therefore at most $P_1$. Each has order at most $4+n_4(B)+2n_5(B)$, so their total order is at most $6P_1$. If $T$ is the number of single-triangle banks, the identity $n_2(B)-n_3(B)=3(n_2(B)-2)-n_5(B)$ gives $3T\le\Delta+N_5\le4q+P_1$. The sum of the orders of **all nondiamond banks** is consequently at most
```math
4q+7P_1\le18q-35P_0-42k .
```

At the first remaining value $q=4$, the identity and its congruence modulo three force $k=1$, $P_0=0$, $P_1=2$ and $h=c-1$. The no-bank case is impossible since a simple quintic graph has at least six sites. Thus exactly two sites belong to just one bank, and every other site is shared. There are at most six single-triangle banks and at most two banks of order at least five. The latter have at most twelve sites in total, and each has at most eight. Every remaining bank is a diamond. This restriction follows from counts on the full graph and leaves the number of diamonds unrestricted.

## An exact response on the bare currents

Fix an orientation of the $q$ bare edges and allow ternary currents on them, including zeros. Require every bank edge to be nonzero. The set of bare current vectors that extend is a union of linear subspaces. **Every vector that extends belongs to such a subspace cut out by at most $\lfloor 2q/3\rfloor-1$ homogeneous equations.** This bound is independent of the total number and arrangement of diamonds. Here each subspace is obtained by imposing one of the linear certificates described above at each bank.

To see this, let $C$ be the full incidence cycle space and put $d=c-h$. There is a choice of certificates from $h$ distinct banks forming a basis of the dual of $C$. For a subset $X$ the rank of the available forms is $h-h(\overline X)$. The latter cycle rank $h(\overline X)$ is at most the number of banks in $\overline X$, by the dense-collection exclusion. Thus the rank is at least $|X|-d$. Adjoin $d$ auxiliary independent vectors in complementary dimensions to every set of available forms. Rado's theorem gives an independent representative from every bank in this enlarged space. At most $d$ of the representatives can be auxiliary, and at most $h$ can be original. The $h$ original ones are the desired basis. The same reasoning works with no banks and an empty basis.

Start with any choice of one certificate per bank. A physical solution is represented by some such choice by the exact local test. If the chosen forms have rank below $h$ on $C$, take a basis form outside their span from the fixed representatives just constructed, and replace the form at its bank. Every previously admitted bare vector is still admitted. In fact there is an incidence cycle on which all old forms vanish and the new form is nonzero. Add a suitable multiple of this cycle to the old solution so the new form vanishes, preserving every other prescribed zero. Each change installs a new member of the fixed basis, and none already installed can be chosen for replacement. After at most $h$ changes the rank equals $h$. This proves that the union of the full-rank choices gives the exact original response.

For any choice of full rank, the component balance conditions impose at most $k+n_0-1$ equations on the bare currents, one per connected component or isolated site with one global dependency. On their common kernel pick a linear particular incidence assignment by a spanning forest. The $h$ independent certificate equations uniquely determine its cycle adjustment. The other $c-h$ certificate equations each give at most one further homogeneous constraint. In particular each subspace uses at most
```math
k+n_0-1+c-h
= (2q+\Delta-S)/5-1
\le 2q/3-1
```
equations, since $3S\ge2\Delta$ and $\Delta\le4q$. By the physical-site identity the same equation count is exactly $(2q-P_1-2P_0)/3-1$ before taking any further linear dependencies. A three-flow requires a vector with every bare coordinate nonzero in at least one of these subspaces.

## The complete failed response for three or four bare edges

For $q=3$ or $q=4$ the codimension bound is one. An equation with at least two nonzero coefficients has an all-nonzero solution. For even support choose pairs of opposite nonzero terms; for odd support choose three equal nonzero terms and pair the rest. Coordinates outside the support are free. In a minimum, every full-rank choice must therefore silence exactly one bare coordinate. Conversely, contract any specified bare edge. Every other edge is nonzero in a flow of the smaller four-edge-connected graph. On reopening the two ends there is a unique ternary value on the contracted edge giving conservation, and it must be zero in a counterexample. Thus every bare coordinate occurs as the silent one for some full-rank choice. **The exact bare response consists of every vector with at least one zero coordinate.**

## When there are exactly three bare edges

In the equality configuration the bank incidence graph is connected and $h=c-1$. Any full-rank choice of certificates therefore leaves at most one homogeneous equation on the three bare currents. An equation with two nonzero coefficients admits a vector with all coordinates nonzero by choosing the two terms opposite. With three nonzero coefficients choose the three terms equal. Thus failure forces **every full-rank choice to set just one bare current to zero**.

There is a further restriction on how that coordinate can change. Fix one face at each bank and vary all the ternary multipliers of the colour moments. Write the resulting certificate equations as $A(z)y+D(z)b=0$, where $y$ are the $h$ incidence cycle coordinates and $b$ are the three bare currents. Use the same linear particular incidence assignment for all $z$. Each row is affine in its own parameter. Let $w_i(z)$ be the determinant adjoining column $i$ of $D(z)$ to $A(z)$. If $A(z)$ has rank $h$, elimination gives the single condition $\sum_i w_i(z)b_i=0$ up to a common sign. If the rank is smaller every $w_i(z)$ vanishes. Under failure we thus have $w_i(z)w_j(z)=0$ at all ternary tuples $z$ whenever $i\ne j$. This product has degree at most two in each variable. Interpolation over the ternary field makes it the zero polynomial; the polynomial ring is an integral domain. At most one of the three determinants can therefore be a nonzero polynomial for these fixed faces. If any full-rank choices exist here, they all silence the same bare edge. The coefficient of the product of all slope variables in each determinant is the minor formed by using the colour moment at every bank. These three coefficients are common to all face choices. Any nonzero one would force the same silent coordinate for every full-rank choice, contradicting the contraction argument above. Hence all three all-moment augmented minors vanish in a putative equality example. Other face coefficients still have to be controlled to exclude it.

[Exact checks of the rank criterion, response and degree counts](verify_bare_edge_rank_bound.py).
