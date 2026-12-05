# Every minimum five-flow counterexample has a punctured space of matching divergences

Let $`G`$ be a cubic five-flow counterexample of least order $`n`$. Fix **any** perfect matching. If its complementary two-factor has $`t`$ circuits, one can delete $`r=n/2-2(t-1)`$ matching edges and suppress their ends to obtain a connected bridgeless cubic graph on exactly $`4(t-1)`$ vertices. Reinsert any proper subset of those wires at their original subdivision sites and the resulting graph has a five-flow. On the **whole original graph**, with every edge current nonzero, every nonzero combination of the $`r`$ pairwise disjoint endpoint demands of the deleted wires is attainable. Their zero combination is the missing five-flow. At girth $`g`$ the smaller graph has at most $`4n/g-4`$ vertices. The known $`g\ge12`$ gives $`r\ge n/3+2`$. [Korcsok, Theorem 2.10](https://dspace.cuni.cz/bitstream/handle/20.500.11956/62557/DPTX_2013_2_11320_0_392261_0_148932.pdf?isAllowed=y&sequence=1#page=20).

## Keeping two spanning trees of the factor circuits

Use the standard minimum over connected bridgeless cubic multigraphs, whose minimizer is simple and has cyclic edge connectivity at least six. Every bridgeless cubic graph has a perfect matching. Here $`t\ge2`$, since a Hamilton circuit would have even length and could be colored alternately to give a three-edge-coloring with the matching. [Minimum-order reductions and sources](README.md#target-and-sources).

Contract each factor circuit to a vertex, keeping the labels of the matching edges. Every nontrivial cut in the resulting multigraph lifts to a cut with a factor circuit on each bank. Thus the quotient has two edge-disjoint spanning trees by the tree-packing theorem. Keep the $`2(t-1)`$ matching edges in those trees and call the remaining matching edges $`A`$. Their number is $`r`$. After deleting $`A`$, the factor circuits remain intact. Each retained matching wire lies on a cycle because the other tree connects its two factor circuits. Consequently $`G-A`$ is connected and bridgeless, and so is $`G-R`$ for every $`R\subseteq A`$. The $`2|R|`$ endpoints of these edges are distinct and are precisely its degree-two vertices. After suppression its order is $`n-2|R|`$, at least $`4(t-1)>0`$. For every nonempty $`R`$ minimality supplies a nowhere-zero five-flow on this smaller graph. Extend along the suppressed paths and fill the omitted edges with zeros to obtain a circulation on $`G`$ whose exact zero set is $`R`$. The girth estimate follows from $`tg\le n`$. [Nash-Williams, *Edge-disjoint spanning trees of finite graphs*](https://doi.org/10.1112/jlms/s1-36.1.445). [Earlier removable-matching and partial-reconnection theorem](A-LARGE-MATCHING-CAN-BE-REMOVED-FROM-THE-PHYSICAL-GRAPH.md).

## Prescribing all matched divergences

Orient $`G`$, take outward minus inward divergence $`\partial`$ over $`\mathbb F_5`$ and let $`D`$ contain the incidence columns of $`A`$. Since these edges form a matching, $`D`$ has rank $`r`$. For $`b\in\mathbb F_5^A`$ with nonempty support $`R`$, start from the circulation with exact zero set $`R`$ and give the previously zero edge $`e`$ its prescribed value $`b_e`$. Every edge of the original graph is now nonzero, with divergence $`Db`$. At $`b=0`$ a successful assignment would be a five-flow of $`G`$. Thus

```math
        \bigl\{b:\exists\,x\in(\mathbb F_5^\times)^{E(G)},
                       \ \partial x=Db\bigr\}
                   =\mathbb F_5^r\setminus\{0\}.
```

For fixed $`b\ne0`$ this construction gives at least $`4^{(n-2|R|+8)/6}`$ distinct assignments. Apply the grid bound to the smaller connected cubic graph on $`n-2|R|`$ sites. Its nowhere-zero flows lift injectively. [Counting all lifts of an attained boundary](INDEPENDENT-BISECTION-SIGNS-AT-A-PRIVATE-ZERO.md#counting-all-lifts-of-an-attained-boundary).

Three further edge demands can be prescribed at the same time. Let $`J`$ be any set of at most three other edges. Assign coefficients $`c_e`$ there. If $`b\ne0`$, take the circulation with zeros precisely on $`R`$ as above. Before adding the coefficients on $`A\cup J`$, scale the circulation by a nonzero field element. Each edge of $`J`$ rules out at most one of the four choices. Thus the prescribed divergence is attained. If $`b=0`$ and some $`c_e\ne0`$, use a circulation with a single zero at one such edge and scale to avoid the other forbidden values. This single-edge circulation exists by the same suppression argument, since deleting one edge of a three-edge-connected graph leaves it connected and bridgeless. For instance one can extend the independent incidence columns of $`A`$ by three more to obtain a punctured space of dimension $`r+3`$. Such columns exist because the connected graph has incidence rank $`n-1`$ and $`r\le n/2-2`$. In this application the three extra columns can share endpoints with the matching. These extra scalings do not change the order of the smaller cubic graph.

## What an exact reduction has to preserve

Suppose a reduction identifies vertices, pushes each demand forward by summing at each new vertex, and recovers feasibility for every $`Db`$ from the pushed demand. The resulting map on $`b`$ must be injective, since any nonzero element of its kernel has the same image as zero. The images of the marked wires therefore form a forest in the quotient, by linear independence of their incidence columns. At least $`r+1`$ quotient vertices are required. This bound applies to methods preserving all matched demands. A reduction testing only zero has a different requirement.

There is a sharp polynomial degree bound over $`\mathbb F_5`$. If polynomials $`P_j(b)`$ have common zero set exactly the missing origin, then $`\sum_j\deg P_j\ge r`$, after discarding identically zero polynomials. Indeed the following expressions agree at every field point.

```math
          \prod_j(1-P_j(b)^4)=\prod_{i=1}^{r}(1-b_i^4).
```

Reduction modulo $`b_i^5-b_i`$ never raises total degree. The right side already has individual degrees at most four and total degree $`4r`$. Reduced representatives are unique by the one-variable root bound applied successively. For a single polynomial the bound $`r`$ is attained by the field norm from $`\mathbb F_{5^r}`$, expressed as the determinant of multiplication by $`b`$ in a field basis. In the opposite direction a polynomial supported only at the missing point has reduced degree exactly $`4r`$ if it is nonzero there. Consequently any cover of the feasible demands by affine subspaces avoiding zero uses at least $`4r`$ subspaces. Enlarge each to an affine hyperplane avoiding zero and multiply the affine equations. The $`4r`$ slices $`b_i=a`$ for $`a\ne0`$ attain the bound.

For a weighted contraction of the actual edge currents, let $`L_e(u)`$ be the edge forms in a basis of the cycle space, of dimension $`d=n/2+1`$. Set $`b_e=0`$ outside $`A`$. For integers $`1\le a_e\le4`$ form the field-valued contraction

```math
         P(b)=\sum_{u\in\mathbb F_5^d}
                     \prod_{e\in E(G)}(L_e(u)+b_e)^{a_e}.
```

Each nonzero summand comes from a physical full assignment with the required divergence. Summation kills a monomial unless each of the $`d`$ cycle variables appears to positive degree divisible by four. Thus $`P`$ vanishes identically or has degree at most $`\sum_e a_e-4d`$ in the demand variables. If this contraction is nonzero at every feasible matched demand, then $`\sum_e a_e\ge4d+r`$. For several contractions detecting the feasible demands jointly, the sum of their positive degree budgets $`\max(0,\sum_e a_e-4d)`$ is at least $`r`$. Positive integer flow counts can vanish after reduction modulo five.

All three bounds on vertex identifications, polynomials and affine covers also apply on the extended demand space with $`r+3`$ in place of $`r`$. For the field-valued contraction use the same edge forms with the additional three demand variables on their respective edges.

## An exact rank test with ordinary wires

Replace each wire of $`A`$ by two segments in series. For $`S,T\subseteq A`$ double the first segment in parallel on $`S`$, and the second on $`T`$. Let $`H_{ST}`$ be the number of nowhere-zero five-flows of the resulting ordinary graph divided by $`3^{|S|+|T|}`$. Let $`N_R`$ count circulations on $`G`$ with exact zero set $`R`$. A nonzero net current has three ordered decompositions as two nonzero currents, while zero has four. A zero on a series wire therefore requires both segments doubled. Grouping by the original net currents gives

```math
 H_{ST}=\sum_{R\subseteq S\cap T}(16/9)^{|R|}N_R.
```

Writing $`Z_{S,R}=\mathbf1_{R\subseteq S}`$, the matrix is $`Z\mathop{\mathrm{diag}}((16/9)^{|R|}N_R)Z^\top`$. The subset incidence matrix $`Z`$ is unit triangular in inclusion order. Exactly the empty diagonal coefficient vanishes, giving real rank $`2^r-1`$. Any exact separated linear contraction for these two independently chosen wire operations needs at least that dimension. Establishing a full circulation would require positivity of the original coefficient $`N_\varnothing`$. [Exact finite replay](verify_critical_matching_dipoles.py).
