# Representative five-slot groups for the physical five-flow tensor

In any loopless cubic graph, prescribe a signing with $`2r`$ more positive than negative vertices, and let $`P`$ be any pool of its positive vertices. The question is whether switching $`r`$ vertices of $`P`$ gives the signs of a nowhere-zero five-flow. When $`r\ge1`$, at most $`\binom{5r}{5}`$ actual vertices of $`P`$ suffice to preserve the answer, regardless of order, defect count or cut crossings. The construction uses a transversal matroid on the slots of the vertices and an exterior tensor with a sum-of-squares top coefficient.

## From physical currents to slots

Replace every original edge by three labelled copies. Point each copy away from the endpoint to which it is allocated. Relative to an arbitrary reference orientation the original edge then has net current in $`\{-3,-1,1,3\}`$. These are exactly the odd representatives of the nonzero residues modulo five. At a cubic vertex, a modular five-flow has odd divergence of absolute value at most nine, hence its divergence in these representatives is $`+5`$ or $`-5`$. Conversely either divergence gives conservation modulo five. The outdegree on the nine incident copies must therefore be seven at a positive vertex and two at a negative vertex. Every physical flow lifts by allocating the indicated number of copies to each endpoint.

Start with seven slots at each positive vertex and two at each negative vertex. Designate five of the seven as the optional group $`D_v`$, leaving two mandatory slots at every vertex. Let $`L`$ be all slots and $`N=3|E|`$ the number of edge copies. Then $`|L|=N+5r`$. In the slot-copy bipartite graph, each slot sees every copy of each edge incident with its owner. The transversal matroid $`T`$ on the slots declares a subset independent when its slots match to distinct copies. Removing $`D_v`$ switches the required outdegree from seven to two. Consequently a choice $`J\subseteq P`$ of size $`r`$ realizes a physical flow if and only if the $`N`$ remaining slots match perfectly to the copies.

If $`\mathop{\mathrm{rk}}T<N`$, deleting slots cannot yield such a matching. If $`\mathop{\mathrm{rk}}T=N`$, its dual $`T^*`$ has rank $`5r`$ and a choice works precisely when the union of its five-slot groups is a basis of $`T^*`$. At $`r=0`$ the original signing requires just the full-rank test. These statements apply for arbitrary spacing and monochromatic components.

## Exact identity with the physical cut projection

For a shore $`S`$ let $`d(S)`$ count boundary edges, $`\chi(S)`$ be its signed vertex sum, and $`L(S)`$ its original slots. Put $`g(S)=(5\chi(S)+3d(S))/2`$. For any subset $`D`$ of individual slots,
```math
 \mathop{\mathrm{rk}}_T(L\setminus D)
 =N+\min_{S\subseteq V}\{g(S)-|D\cap L(S)|\}.
```
Indeed maximum matching leaves a deficiency equal to the maximum, over subsets of copies, of their cardinality minus their available slot neighbors. For a given copy subset take all its incident vertices as $`S`$. Adding every internal copy of $`S`$ leaves the neighbor set unchanged. Conversely for any $`S`$, every copy internal to $`S`$ can reach only slots in $`S`$. These two bounds give equality even when some vertices in $`S`$ are internally isolated. The original surplus of slots over internal copies is $`|L(S)|-3|E(S)|=g(S)`$ by cubic degree counting.

By the dual-rank identity it follows that
```math
 \mathop{\mathrm{rk}}_{T^*}(D)
  =\min_S\{g(S)+|D\setminus L(S)|\}-\min_Sg(S).
```
For $`D`$ the union of all $`D_v`$ with $`v\in X`$, this is exactly $`m(X)-m(\varnothing)`$ from the [cut projection](A-BOUNDED-PHYSICAL-WITNESS-FOR-POLYMATROID-ROUNDING-AT-A-MAXIMUM-CUT.md). In particular the two fractional feasibility tests have the direct meaning that the copies can all be matched initially and the groups of the entire pool span the dual. The remaining question is whether some $`r`$ whole groups form a basis.

## A nonnegative top tensor and bounded representative family

Represent $`T`$ by the matrix with rows indexed by copies and columns indexed by slots, giving every allowed entry its own independent indeterminate and all other entries value zero. Each square minor is nonzero precisely when its rows and columns admit a perfect matching, since distinct matching terms have distinct monomials. The coefficient field embeds in the reals by taking algebraically independent real values for the entries. Equivalently use the formally real field of rational functions over $`\mathbb Q`$. In the full-rank case take as rows of a second matrix a basis of the kernel of the first matrix. Complementary maximal minors, or elimination against any column basis, show that its columns represent $`T^*`$ in a space $`H`$ of dimension $`5r`$.

For each $`v\in P`$ wedge its five dual columns in fixed order to get $`z_v\in\bigwedge^5 H`$. The wedge over $`r`$ selected vertices is nonzero exactly when the deleted slots form a dual basis. Put
```math
 K_P=\sum_{v\in P}z_v\otimes z_v.
```
Use componentwise exterior multiplication $`(a\otimes b)(c\otimes d)=(a\wedge c)\otimes(b\wedge d)`$. The signs from exchanging two distinct five-slot factors cancel between the components; repeated vertices contribute zero. In any volume coordinate on $`H`$ the top coefficient is
```math
 [K_P^r]_{\rm top}=r!\sum_{\substack{J\subseteq P\\ |J|=r}}
           \det\bigl(D_v:v\in J\bigr)^2.
```
The determinant is taken on the concatenated dual columns in any chosen group order. Formal reality means that this coefficient vanishes if and only if every determinant vanishes. A nonzero coefficient therefore gives an actual flow.

Retain an actual subset $`P_0\subseteq P`$ whose $`z_v`$ form a linear basis of the span of all pool blades. Then
```math
                    |P_0|\le\min\{|P|,\binom{5r}{5}\}.
```
Multilinearity shows that a nonzero product of $`r`$ original blades expands into terms of which at least one is a nonzero product of retained blades. The terms with repeated blades vanish. The converse follows from $`P_0\subseteq P`$. The same argument preserves whether any fixed exterior factor admits a nonzero product with a specified number of pool choices. A witness can be recovered by testing the retained choices and matching the selected complement. For fixed $`r`$ this gives finitely many abstract feasibility descriptions, since the matroid on at most $`5\binom{5r}{5}`$ representative slots has a finite rank table. No bounded physical graph realizing that table has been established.

There is a sufficient rank threshold. If the blade span has dimension greater than $`\binom{5r-1}{5}`$, some $`r`$ groups form a basis. To see this, put a basis of the blade span into echelon form under a multiplicative monomial ordering of coordinate exterior monomials. A partition of the $`5r`$ coordinates into $`r`$ uniform five-sets meets the nonpivot monomials in expectation $`r`$ times their fraction. This expectation is below one by the strict dimension inequality. Therefore some partition consists entirely of pivots. The corresponding echelon vectors have nonzero product by multiplicativity of leading terms with disjoint supports. Multilinearity then gives original candidates with nonzero product. The [equality case for exterior forms](https://github.com/sashakolpakov/solved-conjectures/blob/review/issue-375-three-flow/research/tutte-three-flow/exterior-forms-at-the-perfect-matching-threshold.md) also establishes the conclusion at equality for $`r\ge3`$ when the columns of the individually viable groups span $`H`$. Here viability means that all five columns of that group are independent.

## Using every five-slot choice at a positive vertex

The seven slots at a positive vertex have identical neighbor sets. Switching that vertex can delete any five of its seven slots. If $H_v$ is the span of all seven dual columns, the 21 possible wedges span $\bigwedge^5 H_v$. Use all these labelled blades in the doubled tensor and take a basis of their combined span. Two blades from the same vertex wedge to zero, since they use ten columns inside a space of dimension at most seven. Nonzero products therefore still select distinct physical vertices. The representative bound counts basis blades and hence also bounds the number of distinct retained vertices. The strict and equality rank tests apply to this larger span, which can have higher dimension than the span from one fixed five-slot choice.

When every initial positive vertex is eligible, their complete seven-slot spaces together span the dual. Indeed the complementary set consists of just two slots per negative vertex, which are jointly independent by assigning distinct edge copies to the two ends of each edge. The dual-rank identity then gives full rank for the positive slots. The equality test uses only groups with a nonzero five-fold blade. A vertex whose seven columns have rank below five may contribute to the total column span while contributing no such blade.

Individual and collective viability in this stronger test have physical cut formulas. At full initial rank one has $g(S)\ge0$ and $g(\varnothing)=0$. Applying the dual-rank identity to all seven slots of $v$ shows

```math
  \dim H_v=\min\left(7,\min_{S\ni v}g(S)\right).
```

Thus an ineligible blade at an otherwise eligible vertex is explained exactly by a shore through it of signed slot surplus at most four. Let $A$ be the eligible vertices for which the displayed dimension is at least five. For each such vertex the spans of its nonzero five-slot groups together span $H_v$, since any nonzero column extends to an independent five-set in its spanning column family. The viable columns collectively span the dual precisely when $\min_S(g(S)+7|A\setminus S|)=5r$. This gives a physical minimum cut test for the extra hypothesis at equality.

## Failure of every one-vertex repair at arbitrarily large girth

There are simple three-edge-connected bipartite cubic graphs of arbitrarily large girth with a signing of excess two in which the copies match to the initial slots and the seven-slot spaces of all positives together span the five-dimensional dual, yet each of those spaces has dimension at most four. Thus even permitting all positive vertices to switch does not ensure a solution from an arbitrary initial signing.

Take the hexagonal prism with cyclic top row $`0,\ldots,5`$, bottom row $`6,\ldots,11`$ and rungs $`i(i+6)`$. Give positive signs to $`0,1,2,3,4,6,10`$. Orient the row edges in cyclic order and the rungs top to bottom. The numbers of edge copies allocated to the initial endpoint of the six top edges, six bottom edges and six rungs are
```math
 (1,2,3,3,3,0),\quad(3,2,1,0,3,0),\quad(3,3,3,3,3,2).
```
The resulting vertex loads in numerical order are $`7,7,7,6,6,2,6,2,2,2,6,1`$, within every initial quota. The shores
```math
  \{2,7,8,9\},\quad \{0,1,5,6,7,8,9,11\},\quad
  \{3,4,5,7,8,9,10,11\}
```
cover every positive. Each has width six and sign sum minus two, hence surplus four. No positive vertex has five independently deletable slots.

This obstruction persists under substitution by arbitrary simple three-edge-connected bipartite cubic graphs punctured at a vertex. Use one such piece per base vertex, taking its three ports as the old incidences. Color the piece properly with every port owner having its old vertex sign $`s`$. Its total sign is $`s`$, so the excess is unchanged. A union of complete pieces preserves the original width and surplus. A negative base vertex's whole piece has width three and surplus two, blocking every positive candidate inside it. Therefore the lifted shores and negative pieces cover every positive with a shore of surplus at most four.

To see that all initial copies still match, keep the old allocations of the three incident seams. Denote their outcounts at a piece by $`t_i\in\{0,1,2,3\}`$, of sum at most seven for $`s=+1`$ and at most two for $`s=-1`$. For any internal shore $`S`$, let $`d`$ be its internal boundary width, $`h`$ its number of ports, and $`t`$ the associated sum of seam outcounts. Assigning all internal copies requires the available slots in $`S`$ to dominate the internal copies with both ends there. Twice that surplus is $`5\chi(S)+3d+3h-2t`$. Proper coloring gives $`3\chi(S)\ge sh-d`$. Thus nonnegativity follows from
```math
                     4d+(9+5s)h\ge6t.
```
For $`h=0`$ it is immediate, and for $`h=3`$ it follows from the total seam bound. For $`h=1,2`$ one has $`d\ge2`$. Indeed a bridge of the punctured piece would have a side with at most one port, giving width at most two in the original three-edge-connected graph. Disconnection is excluded by the same argument. For $`s=+1`$ use $`t\le3h`$ in these two intermediate cases, and for $`s=-1`$ use $`t\le2`$. The matching deficiency formula now supplies the internal allocation. The individual available slot capacities are nonnegative, since a negative port has at most two allocated seam copies and a positive port at most three.

The underlying graph stays bipartite by assigning the three ports in each piece their base vertex's proper color, independently of the prescribed signing. The [punctured cubic substitution](CHANGING-BOTH-MATCHINGS-ACROSS-THREE-EDGE-CUTS.md) preserves three-edge connectivity and supplies bipartite pieces of any prescribed girth. A path between distinct ports of a piece from a graph of girth at least $`g`$ has length at least $`g-2`$. Thus both internal cycles and cycles using seams can have arbitrarily large girth. The substituted graphs have cyclic edge connectivity exactly three, since each whole piece and its complement contain cycles. The prescribed signing is never a global maximum cut: the proper bipartition cuts every edge, whereas the prescribed signs retain the positive-positive seam from the original vertices zero and one. The proper bipartitions provide five-flows with different signs.

## The test for all five-flows

Start instead with all $`n`$ vertices positive. The matroid on all seven slots at every vertex has rank $`N=9n/2`$, since $`g(S)=(5|S|+3d(S))/2\ge0`$ and the empty shore gives equality. The two mandatory slots per vertex are jointly independent. Assign a distinct copy of each edge to each of its two ends, then match the two mandatory slots at each vertex to two of its three assigned copies. Contract these $`2n`$ mandatory elements in $`T`$. The resulting representation on the five optional slots per vertex has rank $`N-2n=5n/2`$. A set of $`n/2`$ whole groups forms its basis exactly when a five-flow exists with those vertices positive. Its doubled exterior tensor is thus an unrestricted five-flow existence test. The dimension in this version grows with order. Bounding the sign excess needed in a universal sign construction, or proving nonvanishing directly, remains open.

The [exact checker](verify_five_slot_group_representation.py) compares physical flow signings with slot matchings, verifies the dual-rank formula on individual and grouped slots, and checks candidate compression on a physical signed graph.
