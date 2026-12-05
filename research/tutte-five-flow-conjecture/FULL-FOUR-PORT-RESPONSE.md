# The full four-port response of the actual pole deletion

At the original joint allocation minimum with **both poles reversed**, delete the two pole edges while retaining their four distinct endpoints. The resulting fragment has positive flow counts at the zero boundary and on both pairwise axes, but no extension when both axis values are nonzero. Its full boundary tensor has flattening rank at least six, although its restriction to four nonzero ports is a multiple of the familiar bridge channel.

The proof also identifies all two-edge cuts of the actual fragment and gives an affine hyperplane-cover formulation in its physical flow space. Every internal edge is essential in at least one of four mixed-ratio covers. These are source-specific restrictions, not a small-separator theorem or a bound on original graph order. No ordinary replacement by the bridge representative is justified.

Use the [full GI12 minimum](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum), the [negative-shore identity GI6](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#5-saturated-cycles-force-interface-edges-to-be-bridges), the [PT2 pole profiles](POLE-TRANSPORT-AND-TWO-CHAIN-ROUTING.md#2-the-two-pole-components-are-explicit), and the original-minimum connectivity and girth scope in the [research source statement](README.md#target-and-sources). The tensor classification used below is the [integral four-boundary theorem](ARITHMETIC-CHANNELS.md#complete-classification-of-nonnegative-orthogonal-pairs).

## 1. Actual source and deletion guards

Let G be the original smallest cubic bridgeless nonflow graph used by GI12 and PT2: G is simple, cyclically six-edge-connected and has girth at least eleven. Use a full GI12 minimum with both poles reversed, and write $`S=A`$, $`U=V(G)\setminus A`$. Its two pole flexible components are separate edges $`e_p=pp'`$ and $`e_q=qq'`$. The vertices $`p,p'`$ lie in U and $`q,q'`$ in S. Their allocation profiles are

```math
p:(3,3,2),\qquad p':(3,3,1),\qquad q:(0,0,1),\qquad q':(0,0,2).
```

All saturated edges join U at allocation three to S at allocation zero. Every old negative shore contains both $`p,p'`$ and omits both $`q,q'`$, because no flexible edge crosses such a shore. The negative family is nonempty.

There is no physical edge between $`\{p,p'\}`$ and $`\{q,q'\}`$. Such an edge would be saturated and its U-tail allocation three would leave every old negative shore, contrary to GI6. This uses the complete source, not an arbitrary pair of disjoint edges.

Every G cut of size three is a vertex star. Every G cut of size four has a shore consisting of two adjacent vertices. Indeed, cyclic six connectivity forces one shore of either cut to be a forest. If that forest has v vertices and c components, cubic degree summation gives cut size $`v+2c`$; nonempty components give $`v\ge c`$. The two assertions follow.

Put $`H=G-\{e_p,e_q\}`$, retaining all four distinct degree-two vertices. H is connected because G is three-edge-connected. If an H edge were a bridge, its cut, restored in G, would have size at most three and contain both deleted edges; otherwise G would have a cut below three. It would therefore be a G vertex star containing two disjoint edges, impossible. Thus H is bridgeless. The same argument, or three-edge-connectivity, shows that $`G-e_p`$ and $`G-e_q`$ are connected and bridgeless.

Suppress the four degree-two vertices of H. A loop in the resulting cubic graph would lift to a G cycle with at most four suppressed vertices and one retained vertex, of length at most five. Parallel edges would lift to a cycle with at most four suppressed vertices and two retained vertices, of length at most six. Both contradict girth. There is a retained vertex: the girth assumption and cubic degree already exclude an original graph on four vertices. Connectivity and bridgelessness survive suppression. Thus the result is a smaller simple bridgeless cubic graph, on $`|V(G)|-4`$ vertices, and original minimality gives it an NZ5 flow. Subdivision lifts this to H. Suppressing the two degree-two vertices after deleting only one pole edge works in exactly the same way, producing a smaller simple bridgeless cubic graph on $`|V(G)|-2`$ vertices. No loop, multigraph, degree-two or terminal-identification exception is imported into the original minimum.

In fact every H two-edge cut isolates one of its four degree-two terminals. Restore the deleted edges in such a cut. If just one crosses, the restored cut is a G three-cut, hence a terminal star. If both cross, the restored four-cut has a two-adjacent-vertex shore. Those vertices must be one endpoint of $`e_p`$ and one endpoint of $`e_q`$, contradicting the absence of an edge between the two pole pairs. Neither restored edge crossing would violate G three-edge-connectivity. Consequently

```math
\begin{gathered}
\text{Every two-edge cut of }H\text{ isolates one terminal;}
\\ \text{the suppressed }H\text{ is three-edge-connected.}
\end{gathered}\tag{ZT1}
```

## 2. Full response, including zero boundary values

Give the four terminals named outward half-edges in order $`p,p',q,q'`$. For $`x\in\mathbb F_5^4`$, let $`T_H(x)`$ count assignments of nonzero currents to every physical internal H edge satisfying conservation with these outward half-edge currents. The named half-edge currents are allowed to be zero. Thus zero means no external current at the actual degree-two terminal; it does not delete or identify that terminal. Necessarily $`\sum_i x_i=0`$. Multiplication of every current by a nonzero field element is a bijection.

The suppressed graphs in Section 1 give positive integers A, B, C such that

```math
\begin{aligned}
T_H(0,0,0,0)&=A>0,
\\ T_H(a,-a,0,0)&=C>0&&\text{for every }a\ne0,
\\ T_H(0,0,b,-b)&=B>0&&\text{for every }b\ne0.
\end{aligned}\tag{ZT2}
```

For the first axis, lift an NZ5 flow on $`G-e_q`$ and cut its still-nonzero edge $`e_p`$; rescale its value to a. The other axis is symmetric. The zero sector uses the NZ5 flow on H. This verifies positivity at every required axis value, not merely at an unspecified boundary tuple.

In contrast,

```math
T_H(a,-a,b,-b)=0\qquad(a,b\ne0).\tag{ZT3}
```

Otherwise restoring the two original edges with those nonzero currents would give an NZ5 flow on G. Every orientation choice is absorbed into the named outward signs.

Restrict $`T_H`$ to all four half-edge values nonzero and call it X. The actual old allocation makes X nonzero. For current $`f=2x-3`$, the old internal divergence is $`+2`$ at p, $`-2`$ at q and zero elsewhere. Removing $`e_p`$ with currents $`+1`$ at p, $`-1`$ at $`p'`$, and $`e_q`$ with currents $`-1`$ at q, $`+1`$ at $`q'`$, leaves internal divergences $`(1,1,-1,-1)`$. The outward tuple $`(-1,-1,1,1)`$ therefore has an actual extension, all H edge currents nonzero. The saved four-port theorem applies to X, and ZT3 is its zero contraction against $`D_1=12|34`$. Here the tensor notation $`S(x)=\mathbf1[\sum_i x_i=0]`$ is that of the channel theorem. Hence

```math
X=c(S-D_1),\qquad c\in\mathbb Z,\quad c\ge1.\tag{ZT4}
```

This uses the already proved four-port theorem; it is not a new proof of its arithmetic-channel classification.

## 3. The full tensor cannot be replaced by the bridge channel

Flatten $`T_H`$ with rows indexed by $`(x_1,x_2)`$ and columns by $`(x_3,x_4)`$. After permuting rows and columns it is block diagonal by their opposite sums. The pair-sum-zero block, indexed by $`a,b\in\mathbb F_5`$, is

```math
\begin{pmatrix}
A&B\mathbf1^{\mathsf T}
\\ C\mathbf1&0_{4\times4}
\end{pmatrix}.\tag{ZT5}
```

It has rank exactly two over the reals: its rows span the first coordinate row and a row with nonzero last four entries. Its two-by-two axis minor is $`-BC\lt0`$. For each nonzero pair sum s, restrict its block to the three rows with both entries nonzero and the three columns with both entries nonzero. By ZT4 this is the constant three-by-three matrix with value c, so that block has rank at least one. Therefore

```math
\mathop{\mathrm{rank}}_{\mathbb R}(T_H\text{ flattened as }12|34)\ge2+4=6.\tag{ZT6}
```

The two-vertex bridge tensor $`E_1`$ has, even when zero boundary values are allowed, response $`S-D_1`$: conservation uniquely fixes its internal edge, which must be nonzero. Its pair-sum-zero block is zero, and each of the other four blocks has rank one; its full flattening rank is four. Thus that representative does not retain the actual full ordinary feasibility response. ZT6 is not a positive-semidefiniteness assertion: ZT5 already has a negative two-by-two minor. A connection-matrix Gram positivity theorem cannot be silently applied to this individual fragment flattening.

## 4. The exact physical affine-cover problem

Orient H once and use its incidence matrix. Let V be its $`\mathbb F_5`$ flow space, of dimension

```math
r=|E(H)|-|V(H)|+1=\frac{|V(G)|}{2}-1.
```

Choose actual everywhere-nonzero H current assignments f, g witnessing the two normalized axis tuples in ZT2. If the sign convention for boundary divergence is reversed, reverse both named boundary maps. The full affine space with boundary $`(a,-a,b,-b)`$ is

```math
af+bg+V.\tag{ZT7}
```

This equality is linear algebra: its differences are exactly the kernel of the incidence matrix; connectedness gives all balanced boundary data. For $`e\in E(H)`$, write $`\ell_e(v)=v_e`$ on V. Since H is bridgeless, $`\ell_e`$ is nonzero, as witnessed by a cycle containing e. Thus

```math
Z_e(a,b)=\{v\in V:\ell_e(v)=-af_e-bg_e\}\tag{ZT8}
```

is a proper affine hyperplane. ZT2--ZT3 say precisely that these physical hyperplanes cover V for every a, b nonzero, but do not cover V when either or both of a, b vanish. Only four distinct mixed ratios need testing, since common nonzero scaling is a bijection. This is not an arbitrary hyperplane representation: its normals are the coordinate functionals of the actual cographic flow space.

Its parallel-direction multiplicities are particularly restricted. In a connected bridgeless graph, $`\ell_e`$ and $`\ell_f`$ are proportional for distinct edges exactly when $`\{e,f\}`$ is a two-edge cut. To see the reverse implication without a matroid theorem, if removing e, f keeps the graph connected then there is a cycle containing e but not f, and also a cycle containing f but not e. Their evaluations exclude proportionality. For a two-cut, conservation on either shore gives $`\ell_e=\pm\ell_f`$. By ZT1 the only parallel-direction classes are the four pairs of edges incident with the four terminals. These pairs are disjoint: no two terminals are adjacent in H. All other directions occur once. On a mixed fiber each terminal has a nonzero prescribed boundary current, so its two edge coordinates cannot simultaneously vanish. Consequently the two affine hyperplanes from each terminal pair are parallel and distinct.

Any application of a cover or rigidity theorem must retain these specific normals, four translated pairs, actual affine offsets, and the positive zero/axis complements. None of ZT1--ZT8 forces a small bond, bounds r, or establishes simultaneous nonvanishing on a mixed fiber.

## 5. Every physical edge is essential in some mixed-ratio cover

For each internal edge e of H, consider $`G-e`$. It is connected and bridgeless by three-edge-connectivity of G. Suppress its two distinct degree-two endpoints. The same girth argument in Section 1 excludes loops and parallel edges in the resulting cubic graph, and suppression preserves connectivity and bridgelessness. It has two fewer vertices than G, so original minimality gives an NZ5 flow. Subdivision lifts it to $`G-e`$. Set the missing current on e to zero, retaining all original vertex conservation equations. Every other edge of G is nonzero; in particular both $`e_p`$ and $`e_q`$ are nonzero because e belongs to H.

Cut $`e_p`$ and $`e_q`$ in this assignment. Its H boundary is $`(a,-a,b,-b)`$ with a, b nonzero. Its internal assignment therefore belongs to the affine fiber ZT7 and lies on exactly one zero-coordinate hyperplane: $`Z_e(a,b)`$. It lies on no $`Z_f(a,b)`$ for f distinct from e. Thus removing $`Z_e`$ from this particular cover leaves a point uncovered. Rescale all currents by $`a^{-1}`$; the same statement holds in the cover indexed by $`(a,b)=(1,b/a)`$. Consequently

```math
\text{Every physical }e\in E(H)\text{ is essential in at least one cover }
\{Z_f(1,t):f\in E(H)\},\quad t\in\mathbb F_5^\times.\tag{ZT9}
```

In particular, if for each of the four ratios one chooses any irredundant subcover, the union of their physical index sets is all of $`E(H)`$: an essential member of a cover belongs to every subcover. This does not say that every cover is irredundant or that an edge is essential for all ratios. It does not bound the size or span rank of any chosen subcover. The witness uses the actual deletion minimum for each edge; it cannot be supplied by an arbitrary finite tensor with only the same restricted nonzero boundary support.

The [coupled private-flow continuation](COUPLED-PRIVATE-FLOW-SUPPORTS.md) patches actual currents across agreement boundaries. It chooses two compatible private flows whose six projective states all have connected bridgeless support. The physical component normalization does not yet supply a separator, a GI12 primary-objective comparison or an order bound.

## Written-proof review

The author wrote and read the complete ZT1--ZT9 argument. The coordinating reviewer read the full ZT1--ZT8 proof, reopened the actual four-port classification and GI/PT source, and then read and passed ZT9. The independent three-flow reviewer read the full ZT1--ZT9 proof and the actual arithmetic-channel, GI/PT and original-minimum dependencies, and passed it. No new external hyperplane-cover theorem is used, and no numerical test or formal verification is claimed.

The author, coordinating reviewer and independent three-flow reviewer each read the complete saved proof and both navigation diffs and passed the final package. The result retains a physical boundary-response obstruction; it does not prove a finite core, a small separating cut, or the five-flow conjecture.
