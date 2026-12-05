# Crossing tight bicircular quotas and an exact third

For a connected loopless four-edge-connected quintic graph write $`f(S)=e(S)-|S|`$, where $`e(S)`$ counts induced edges, and set $`p(S)=\lceil f(S)/3\rceil`$. Consider the polytope
```math
        x(V)=|V|/2,\qquad x(S)\ge p(S)\quad(S\subseteq V).
```
Its integer points are exactly the positive classes of nowhere-zero three-flow orientations. Singletons and their complements bound each coordinate between zero and one. The identity $`p(V\setminus S)=|V|/2-|S|+p(S)`$ gives the other color's quotas. The all-half vector is feasible since $`f(S)/3=|S|/2-|\delta S|/6`$, and every nontrivial cut has width at least four. [Bicircular nullity and the orientation criterion](BICIRCULAR-NULLITY-AND-WIDER-CUTS-BETWEEN-TWO-ANCHORS.md#the-exact-all-width-criterion).

At **every fractional vertex**, two connected tight shores $`S,T`$ have all the following properties.

- A fractional site occurs in each of $`S\cap T,S\setminus T,T\setminus S`$.
- Each shore and each of their complements contains a component with at least two independent cycles.
- At most one physical edge joins $`S\setminus T`$ to $`T\setminus S`$. The quotas satisfy $`p(S)+p(T)=1+p(S\cap T)+p(S\cup T)`$.
- If that single edge exists, $`f(S),f(T)`$ are both one modulo three, and $`f(S\cap T), f(S\cup T)`$ are both zero modulo three.

Thus absence of such a crossing at a vertex suffices to obtain an integral signing there. Even the five-edge-connected bipartite graph $`K_{5,5}`$ has vertices whose coordinates are exact thirds, as shown below.

## Locating the crossing on fractional sites

Fix a fractional vertex $`x`$ and let $`F=\{v:0<x_v<1\}`$. A tight shore splits into tight connected components. The function $`f`$ adds over components and the sum of their ceilings is at least the ceiling of the sum, while feasibility and tightness give the reverse inequality. After fixing the integral coordinates, the indicators of tight connected shores restricted to $`F`$, including the full shore, span $`\mathbb R^F`$. Otherwise a nonzero vector orthogonal to those rows gives sufficiently small feasible perturbations in both directions.

Take a positive linear combination of all nonzero rows of this kind that belongs to no proper subspace spanned by a subfamily. Such a choice exists since the rows span and there are only finitely many subfamilies. Among all its representations by nonnegative combinations of these rows, successively maximize the total coefficient at each restricted size, starting with the largest size. A maximizer exists since every included row is nonnegative with at least one nonzero entry, so the sum of all coefficients is bounded.

If the chosen support is laminar after restriction to $`F`$, its rows span all of $`\mathbb R^F`$ by the choice of the combination. The tight right sides after restriction are integers. A spanning laminar family would determine only integer coordinates. Subtract the sums on the maximal proper children from each set sum. The resulting disjoint differences span all the individual coordinates, so each nonempty difference consists of one site. This contradicts the definition of $`F`$.

Choose two positive-coefficient connected shores with overlapping nonnested restrictions, giving all three fractional regions asserted above. If $`p(S\cap T)+p(S\cup T)\ge p(S)+p(T)`$, feasibility and tightness force equality and make both new shores tight. The union is connected and strictly larger in restricted size than either old shore. Transfer the smaller coefficient of the two to the union and each connected component of the intersection, ignoring components with empty restriction. The indicator sum stays unchanged and the lexicographic choice improves, a contradiction. Hence the uncrossing strictly fails.

Put $`d_Z=3p(Z)-f(Z)`$, in $`\{0,1,2\}`$, and let $`m`$ count the edges joining the two exclusive parts. The integer difference of the two quota sums, with the union and intersection first, is
```math
           \frac{m+d_{S\cap T}+d_{S\cup T}-d_S-d_T}{3}.
```
Its numerator is at least $`m-4`$. Strict negativity forces the difference to be exactly minus one and $`m\le1`$. At $`m=1`$ equality requires $`d_S=d_T=2`$ and both other residues zero.

Each tight $`S`$ in the chosen pair contains a positive fractional site, so $`p(S)=x(S)>0`$ and $`e(S)>|S|`$. The reflected vector $`1-x`$ is feasible by the complement identity and is tight on $`V\setminus S`$. That complement contains another fractional site, so it too has positive surplus. The same argument applies to $`T`$.

## A fractional vertex of a flowable graph

On the two shores of $`K_{5,5}`$ take the coordinate multisets
```math
        (1/3,1/3,1/3,1/3,1),\qquad(0,0,2/3,1,1).
```
For a subset taking $`a`$ left and $`b`$ right sites the quota is $`\lceil(ab-a-b)/3\rceil`$. The smallest possible left sums for $`a=0,\ldots,5`$ are $`L_a=0,1/3,2/3,1,4/3,7/3`$. At $`b=0,\ldots,5`$ the six values of $`\max_{0\le a\le5}(\lceil(ab-a-b)/3\rceil-L_a)`$ are respectively $`0,0,0,2/3,5/3,8/3`$, exactly the smallest possible right sums. The total is five, proving feasibility.

The three coordinates equal to one and the two equal to zero are pinned by coordinate bounds. The two right-hand zeros and any three fractional left sites give a tight quota of one. The four triple sums force all four left values to equal one third. The total fixes the last right value at two thirds. Thus the point is a vertex. The graph itself has a three-flow: orient a perfect matching from one side to the other and all remaining edges in the reverse direction. A fractional vertex therefore identifies a failure of this relaxation to be integral, while the existence of another integral vertex remains possible.

## Unbounded changes to the integral coordinates of a fractional vertex

There are simple **five-edge-connected** bipartite quintics on $`10k`$ vertices, for every prime $`k\ge5`$, with a fractional vertex from which exactly $`k`$ already-integral sites must change to reach the closest physical three-flow signing, counting only those fixed sites. Thus even a bounded repair of fixed coordinates fails in this class.

Use $`k`$ copies of the example indexed modulo $`k`$. Write $`u_i`$ for the left site fixed at one, $`a_i,b_i`$ for the two right sites fixed at zero, and $`w_i`$ for the right site at two thirds. Replace the three edges from $`u_i`$ to $`a_i,b_i,w_i`$ by edges to $`a_{i+1},b_{i+2},w_{i+3}`$. This is still simple, quintic and bipartite. The nine sites other than $`u_i`$ in each block induce a $`K_{4,5}`$, with one attachment to a site of type $`u`$ at each of the five right sites.

First contract each nine-site core to a vertex. A shore containing centers of indices $`U`$ and cores of indices $`D`$ has width
```math
             2|U\mathbin\triangle D|+
                 \sum_{j=1}^3|(U+j)\mathbin\triangle D|.
```
Unequal cardinalities give width at least five. At equal cardinalities with distinct sets, the first term alone is at least four and the three shifted terms cannot all vanish. That would make $`U+1=U+2`$, forcing the empty set or the whole cyclic group. At $`U=D`$ nonempty and proper, each of the three shifts changes at least two elements by primality. Thus the contraction has edge connectivity five.

Any physical cut splitting a core spends at least four edges internally, and equality inside a $`K_{4,5}`$ occurs only when it isolates a single right site. Indeed a shore with $`a`$ of the four left sites and $`b`$ of the five right sites has internal width $`5a+4b-2ab`$. For a physical cut of width four there could be just one split core and the other eight sites there would all agree. In the contracted graph delete the edge attached at its exceptional right site. Every remaining attachment would connect equal sides, taking the side of the eight sites for that core. The contraction remains connected after this deletion, so even the exceptional site's external neighbor is on that same side. Its attachment must cross, a contradiction. The original graph therefore has edge connectivity five as well.

Repeat the fractional coordinates in every block. For a global set $`S`$ write $`S_i`$ for its old block trace. Write $`f_0`$ for the original single-block function, $`z_i=|S_i\cap\{a_i,b_i\}|`$, $`h_i=\mathbf1_{w_i\in S_i}`$ and $`U_i=\mathbf1_{u_i\in S_i}`$. Charging each new edge to its center gives
```math
                  f_G(S)\le\sum_i\bigl(f_0(S_i)+U_i(3-z_i-h_i)\bigr).
```
Each summand is at most $`3\lfloor x(S_i)\rfloor`$. For $`U_i=0`$ this is the single-block feasibility already proved. Otherwise write $`a`$ for the number of left sites selected, $`h=h_i`$, and $`t`$ for the number of right-hand ones selected. Substituting $`f_0=a(z_i+h+t)-a-z_i-h-t`$ reduces the claim to
```math
 (a-2)z_i+(a-2)h+(a-4)t-a+3
          \le 3\left\lfloor(a+2+2h)/3\right\rfloor .
```
For $`a=1,\ldots,5`$ the maximum of the left side over $`0\le z_i,t\le2`$ is respectively $`2,1,2,3,6`$ plus $`(a-2)h`$. These values satisfy the inequality for both $`h=0,1`$. Summing the local floors proves every global quota.

The coordinate bounds and local triple equalities pin the four left thirds in each block as before. The four thirds together with $`a_i,b_i,w_i`$ induce a $`K_{4,3}`$ with quota two. This pins $`w_i`$ by a tight equation since none of those edges was rewired. Thus the repeated point is a vertex.

Suppose an integral flow signing retained every fixed coordinate in one block. If it had two positive right sites, all edges to both from any positive left site are present. There could be at most two positive left sites, to avoid a monochromatic $`K_{3,2}`$. But the at least three negative left sites, all distinct from $`u_i`$, meet all three negative right sites. If it had three positive right sites, its two negative right sites would force at most two negative left sites for the same reason. The at least three positive left sites and the three positive right sites then contain a $`K_{3,3}`$ missing at most the edge $`u_i w_i`$. Each case gives a monochromatic component with more edges than vertices, violating the bicircular criterion. At least one fixed site must change per block.

One change per block suffices. In the original $`K_{5,5}`$ choose four left positives including $`u_i`$ and one of the two fixed positive right sites as the only right positive. The monochromatic positive and negative subgraphs are two stars. Choose a crossing edge, direct it from the negative star into the positive one, and direct all other crossing edges from positive to negative. Orient the positive tree away from its endpoint of the chosen edge and the negative tree toward its corresponding endpoint. This gives outdegrees four on positives and one on negatives. Use this identical orientation in every block and carry the three rewired edges with their original directions between the corresponding sites. All degrees and local signs persist. Exactly one of the five previously integral coordinates of each block has changed.
