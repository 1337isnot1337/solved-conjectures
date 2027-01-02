# Protecting triangle banks by unused ears on a physical spanning forest

For a globally minimum simple quintic four-edge-connected three-flow counterexample, consider any connected component of the union of its triangle banks. Let $`c`$ count its banks, $`h`$ be the cycle rank of its bank–site incidence graph, and $`N_5`$ count the sites of degree five inside one bank. **There is an incidence spanning tree reserving an unused ear at at least $`h-\lfloor N_5/2\rfloor`$ distinct banks.** Arbitrarily prescribed balanced transfers routed on that tree are physically realizable at every such bank. With at most one degree-five bank site the tree protects at least $`h`$ distinct banks at once. [Bank decomposition and incidence rank sparsity](THREE-BARE-EDGES-AND-A-BOUND-ON-ALL-NONDIAMOND-TRIANGLE-BANKS.md).

When just one bank is unprotected, failure across every signing has an exact criterion in terms of its faces. In particular its face adjacency graph must have a perfect matching. If two banks are unprotected and their colour moments are both nonzero linear forms on the bare currents, just one type of sign conflict can prevent a simultaneous repair.

## How many ear incidences a physical tree can reserve

For each bank $`B`$ write $`n_j(B)`$ for its number of degree-$`j`$ sites and put
```math
s_B=n_2(B)-2,\qquad g_B=n_4(B)+2n_5(B).
```
A triangle-tree has at least two ears (degree-two sites). Its degree sum gives $`2n_2(B)+n_3(B)-n_5(B)=6`$. Thus it has $`2+s_B`$ ears and $`2-2s_B+g_B`$ other sites.

Orient the incidence network away from ears and toward non-ear bank contacts. Suppress each shared site of type two plus three, retaining the identity of that physical site on the resulting arc. A shared site of type two plus two is a terminal with two incoming arcs. A private ear is a terminal with one incoming arc, and a private non-ear is a source leaf delivering one arc to its bank. Bare edges are kept aside. These are all the possibilities by quinticity. Write $`L`$ for the number of terminal sinks (including private ears) and $`s=\sum_B s_B`$. Counting outgoing arcs at the banks gives $`h=c+s-L+1`$; the source leaves contribute equally to the vertex and arc counts. Incidence rank sparsity in a minimum gives $`h\le c-1`$, so $`L\ge s+2`$.

For a bank set $`W`$, let $`E_W`$ be its outgoing arcs. Delete those arcs and put aside the isolated selected single-triangle banks, of which there are $`t`$. In any remaining component let $`m`$ count terminal sinks and selected banks in that component. Let $`s_I,s_D`$ sum the values $`s_B`$ of its intact and selected banks, respectively, and let $`p`$ count its private sites. Its number of incoming deleted arcs is
```math
e=2m-3s_I-2s_D+\sum_B g_B-p .
```
A selected bank still receives $`2-2s_B+g_B`$ arcs and sends none. An intact bank has outgoing minus incoming degree $`3s_B-g_B`$. A private ear accepts only one arc and a private non-ear supplies one. Every degree-four or degree-five bank site is private. A degree-four or degree-five site's source arc remains attached to its bank even if that bank is selected. Hence the correction $`\sum_B g_B-p`$ is at most the number $`z`$ of degree-five bank sites in this component.

For a remaining component with $`r>0`$ banks, write $`d`$ for its number of selected banks and $`l=m-d`$ for its terminal sinks. Its internal arcs count $`2(r-d)+s_I`$ plus one for every private source leaf. Subtracting its vertices and adding one gives cycle rank $`r-2d-l+s_I+1`$. The full physical incidence graph of those $`r`$ banks contains all these cycles: expand the suppressed ordinary arcs and reinstate missing incidences. This bank collection is connected, so incidence sparsity bounds its rank by $`r-1`$. Hence $`m+d\ge s_I+2`$. A component with no banks is a single terminal sink and has $`m=1,s_I=0`$.

The positive shortfall $`u=s_I-m+1>0`$ in any one component requires $`d\ge u+1`$ and $`m\ge u+1`$. Nonnegativity of $`e`$ in the degree sum therefore gives
```math
z\ge 3s_I+2s_D-2m=m+3u-3+2s_D\ge4u-2 .
```
In particular $`z\ge2u`$. Summing over the disjoint components bounds the total positive shortfall by $`\lfloor N_5/2\rfloor`$. Across the remaining components $`\sum m=L+|W|-t`$, while $`\sum s_I=s-\sum_{B\in W}s_B`$. Restoring the $`t`$ isolated nodes to the component count and using the cographic rank formula gives
```math
r^*(E_W)\ge |W|-(c-h)-\lfloor N_5/2\rfloor .
```

If an incidence component contains exactly two saturated sites and the tree cannot protect $`h`$ banks, take a bank subset failing the independent-transversal test at that rank. Some deletion component has $`u=1`$. Then $`z=2,m=d=s_I=2,l=s_D=e=0`$ by the same inequalities; there are no private degree-two or degree-three sites there. Two selected two-ear banks send four arcs out of this region. At four bare edges the two saturated sites account for all private sites, so the region contains no physical bare endpoint. With only one saturated site no such loss of rank can occur.

The independent-transversal theorem with deficiency gives at least $`h-\lfloor N_5/2\rfloor`$ distinct banks whose representative outgoing arcs can be deleted together without disconnecting the network. Extend this cographically independent set to a basis; deleting that basis leaves a spanning tree. Each represented bank has zero demand at the selected ear for every transfer routed on the tree. A missed demand at a triangle-tree must have every face coefficient nonzero in the kernel of the colour moment, whereas an ear belongs to just one face. Its zero demand therefore suffices for all transfers through that bank. The tree need not realize arbitrary prescribed demands at the unprotected banks. [Exact local boundary and face coordinates](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md).

## Exact failure at one unprotected bank

For the signing conclusions assume the bank union is connected, contains every bare endpoint and covers the graph apart from the bare edges. Thus the currents on the bare edges are independent sign choices and their demands on the incidence network always sum to zero. Use any incidence spanning tree reserving an ear at every bank except possibly $`B`$. Each bare edge induces either zero or a signed unit dipole at $`B`$ along its fundamental path. The superposition of these dipoles is the demand to realize there.

If some individual dipole has nonzero colour moment, the moment is a nonzero linear form on the bare currents. Some sign assignment makes it nonzero and realizes the demand. Otherwise every nonzero dipole has like-coloured ends. For ends of colour $`i`$ its face coordinates are alternating signs on the path in the bipartite tree $`D_i`$ joining those ends, and zero off that path. Vertices of $`D_i`$ are the colour-$`i`$ sites and the edges of the other two colours; its edges are the triangular faces. [Dipole path representation](ROUTING-THE-EDGES-IN-NO-TRIANGLE-THROUGH-A-BOUNDED-TRANSFER-TREE.md).

**Every signing fails on the tree exactly when all dipoles have zero colour moment and their nonempty face paths partition the faces of $`B`$.** Indeed each face coefficient is a linear form on the independent bare signs, with support precisely the bare paths using that face. Such a form stays nonzero on every signing exactly when its support has size one. With zero or at least two terms one can make the sum zero, pairing opposite terms and using three equal terms if necessary. The physical triangle-tree boundary test now gives both directions.

In particular the face adjacency graph of $`B`$ has a perfect matching: pair consecutive faces at the opposite-colour edge nodes along each dipole path. Its ends are colour-$`i`$ sites, so its length is even. Each pair shares a physical edge and each face is paired exactly once. Any unprotected bank without such a matching therefore admits a successful choice of bare signs on this tree, including every bank of odd order.

## Two simultaneous colour moments

Suppose the tree reserves an unused ear at all but two banks, and each exceptional bank has a nonzero colour-moment form on the independent bare currents. For a form supported on $`j`$ coordinates, the fraction of bare sign vectors making the form zero is
```math
\frac{1+2(-1/2)^j}{3}.
```
This follows by averaging the two nontrivial ternary additive characters, each contributing $`(-1/2)^j`$. For $`j\ge1`$ the fraction is at most one half, with equality only for $`j=2`$. If the union of the two zero sets is not the full sign cube, a choice outside both makes both demands realizable. Thus failure requires two supports of size two with disjoint zero sets. With different supports the two pairwise sign equations can be imposed together. For the same support their zero sets are disjoint exactly when the sign ratios are opposite. This proves the asserted simultaneous repair except for the two opposite equations on one common pair. Even then other face certificates may work.

## The first four-edge case with bank degree at most four

With exactly four bare edges the bank union is connected, all bare endpoints belong to it and $`h=c-1`$. Suppose all bank degrees are at most four. The all-ear theorem yields a cographic independent transversal missing at most one bank, hence the induced matroid on banks has a unique circuit $`C`$. Any bank in that circuit can be left unprotected while reserving an ear at each of the other $`c-1`$ banks. The face partition just proved implies that every bank in $`C`$ has even order.

Only two sites of the whole graph are private. In a bank of maximum degree four, $`2n_2+n_3=6`$ and $`|B|=6-n_2+n_4`$. With two ears the order is $`4+n_4`$, so an even nondiamond bank must contain both private sites at degree four and have order six. With three ears one has $`n_3=0`$ and order $`3+n_4`$; an order-four bank with $`n_4=1`$ is impossible in a simple graph. Thus $`C`$ contains diamonds and at most one other bank, which has exactly two ears. If the two private sites belong to different banks, $`C`$ consists entirely of diamonds. [The native four-edge restrictions](FOUR-BARE-EDGES-REQUIRE-A-TRIANGLE-BANK-LARGER-THAN-A-DIAMOND.md).

Delete all outgoing ears of the banks in $`C`$. In a minimum, **at most two original bare edges join distinct surviving components, and at most one does so when $`C`$ consists of diamonds**. Indeed the cographic rank on the arcs of $`C`$ is $`|C|-1`$ by minimal dependence, and the all-ear rank gives $`r^*(E_W)\ge |W|-1`$ on every bank set. The [two-forest construction](FOUR-BARE-EDGES-IN-A-MINIMUM-QUINTIC-THREE-FLOW-OBSTRUCTION.md#all-ear-forests-must-split-the-same-bare-edge) applies since every bank of $`C`$ has two outgoing arcs. Each surviving component has a fixed internal tree reserving the necessary ears outside $`C`$. In the quotient one can separate any pair of vertices by a two-forest selecting one of the two arcs at each bank of $`C`$. Every such forest splits precisely one bare edge, for otherwise its two shores can balance with all bare coordinates nonzero.

Fix either choice at the possible six-site bank. All remaining single-choice exchanges between forests preserve the split bare edge. At an exchanged diamond the extra arc temporarily leaves only that diamond unprotected, so the face partition forces exactly one bare path to traverse it, using both ears. Two differently labelled forests respecting the fixed choice cannot exist: at minimum Hamming distance any differing choice crossing the first forest's cut would switch at a diamond and reduce that distance, whereas a forest contained inside the first cut has exactly its partition. Thus there is at most one label per fixed exceptional choice. Since any two distinct quotient vertices are separable, at most two bare edges can join distinct components. This bounds the number of possible labels independently of the number of diamonds, while leaving the order-six bank's two choices and its physical wiring to be resolved.

[Exact checks of the face partitions and ear-transversal ranks](verify_reserved_ear_forests.py).
