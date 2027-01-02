# How many vertex counts can have a small cut?

Let $`G`$ be a smallest bridgeless cubic counterexample to the five-flow conjecture, with $`n`$ vertices. Define its edge-isoperimetric profile by $`b_G(s)=\min_{|U|=s}|\delta_G U|`$. For an integer $`w\ge1`$, put
```math
 m_p=\frac{4^p+4(-1)^p}{20}\quad(p\ge1),\qquad
 L(w)=\sum_{p=1}^{w}\binom{p+4}{4}2^{m_p}.
```
Then
```math
 \big|\{s:1\le s\lt n,\ b_G(s)\le w\}\big|\le L(w).                     \tag{IP1}
```
Thus a bound $`w`$ on the **edge-isoperimetric peak** $`\max_s b_G(s)`$ would give $`n\le L(w)+1`$. It suffices to find one small cut for each size. The chosen shores may overlap in any fashion. The earlier finite-core criterion assumed one vertex ordering whose every prefix had a small cut. [Ordered-prefix criterion](TENSOR-SECTIONS.md#two-flow-groups-give-finite-cores-at-bounded-cutwidth).

## Splicing two arbitrary shores of different sizes

Fix one nowhere-zero $`\mathbb Z_6`$-flow of $`G`$, supplied by Seymour's theorem. For each nonempty proper shore $`U`$, label its ports in increasing order of their outward six-flow values in $`\{1,2,3,4,5\}`$, choosing a fixed order within ties. Its histogram consists of the five counts of those values. Define $`P_U`$ as the projective set of nowhere-zero $`\mathbb F_5`$ boundary tuples that extend over $`U`$. Define $`Q_U`$ by extension over the exterior, expressed in the same order and sign convention, by negating its outward values. Projectivizing identifies nonzero scalar multiples of a tuple. A local five-flow may be multiplied by any nonzero scalar, so an intersection of the projective supports is precisely the condition for gluing two local flows. [Seymour's six-flow theorem](https://doi.org/10.1016/0095-8956(81)90058-7).

Suppose $`|U_i|\lt|U_j|`$ and the histograms agree. Take a fresh copy of $`U_i`$ and glue it to a fresh copy of the exterior of $`U_j`$, matching the sorted ports. More generally one may use **any** permutation $`\pi`$ within the five histogram classes. Every vertex keeps its physical degree, and the restricted six-flow glues to a nowhere-zero six-flow. In particular the resulting cubic multigraph is bridgeless, since the sum of the divergences on a bridge shore would give a zero bridge value. It has exactly $`n-|U_j|+|U_i|<n`$ vertices. Each component therefore admits a five-flow by minimality. Restricting that flow to the two pieces proves
```math
 P_{U_i}\cap\pi Q_{U_j}\ne\varnothing\quad(i\lt j),\qquad
 P_{U_j}\cap Q_{U_j}=\varnothing.                                  \tag{IP2}
```
Here indices are in strictly increasing vertex count. The second relation uses the actual original wiring. This replacement applies also to disconnected shores and to shores chosen independently of all previous ones.

In particular the $`P_{U_i}`$ are distinct within one histogram. Every port tuple sums to zero. The number $`t_p`$ of ordered tuples with nonzero coordinates and sum zero satisfies $`t_1=0`$ and $`t_{p+1}=4^p-t_p`$, since the last nonzero coordinate must cancel the partial sum. Solving and dividing by the free four-element scalar action gives $`t_p/4=m_p`$. At most $`2^{m_p}`$ possible near supports and at most $`\binom{p+4}{4}`$ histograms occur. For each size with profile at most $`w`$, choose one witnessing shore and sum the bound over $`1\le p\le w`$. Connectedness of a smallest counterexample excludes arity zero for these shores. This proves IP1.

For instance, if $`4^w\le10\log_2 n`$, the number of inexpensive sizes in IP1 is at most $`2^{1/5}\binom{w+5}{5}\sqrt n`$. Indeed $`m_p\le4^w/20+1/5`$ for $`p\le w`$, and the histogram counts sum to at most $`\binom{w+5}{5}`$. This bounds the entire set of exceptional cardinalities.

The distinction between peak and cutwidth can already be seen for simple bridgeless cubic graphs. Start with any such connected $`H`$. Remove one edge of $`H`$ and one rung of a prism $`C_l\mathbin{\square}K_2`$ with $`2l\ge|V(H)|`$, $`l\ge3`$. Join the exposed pairs of ends crosswise using two edges between the pieces. This graph is cubic and bridgeless. A cycle through either removed edge can be rerouted through the other piece, and the two new edges lie on such a cycle. Every size up to half the new order is a prefix of the prism in cyclic column order. In the original prism such prefixes have at most five boundary edges, including a possible partial column. The two new edges raise the bound by at most two. Taking complements covers the remaining sizes, so the peak is at most seven for every choice of $`H`$. Yet the resulting graph contains $`H-e`$ as a subgraph, so its cutwidth is at least $`\mathop{\rm cw}(H)-1`$. This example illustrates the difference between the hypotheses and imposes no criticality.

## A sharper bound for small boundary supports

Within one histogram suppose all chosen $`P_i`$ have cardinality at most $`a`$ and all $`Q_i`$ at most $`b`$. The number of different sizes represented there is at most
```math
 \min\left\{2^{m_p},\binom{a+b}{a}\right\}.                           \tag{IP3}
```
This is the skew Bollobás set-pairs inequality applied to the identity permutation in IP2. For completeness, pad each set to its required size with globally distinct new elements. Assign the elements distinct rational points of the moment curve $`(1,t,\ldots,t^{a+b-1})`$ in $`\mathbb Q^{a+b}`$. The wedge of any $`a+b`$ distinct vectors is nonzero by Vandermonde. Write $`u_i,v_i`$ for the respective exterior products. Now $`u_i\wedge v_i\ne0`$ and $`u_i\wedge v_j=0`$ for $`i\lt j`$. Any linear relation on the $`u_i`$ can be wedged with $`v_j`$ for the largest index with nonzero coefficient. This gives a contradiction. The $`u_i`$ are independent in an exterior power of dimension $`\binom{a+b}{a}`$. If either support bound is zero, IP2 directly gives at most one size. [Babai and Frankl, Theorem 5.6](https://people.cs.uchicago.edu/~laci/babai-frankl-book2022.pdf).

The freedom to permute within each histogram gives a numerical test as well. Let $`C`$ range over the orbits of these permutations on the projective boundary tuples. For $`i\lt j`$, uniform averaging in IP2 yields
```math
 \sum_C\frac{|P_i\cap C|\,|Q_j\cap C|}{|C|}\ge1.                    \tag{IP4}
```
The left side is the expected intersection size. It retains the correlation between the five-flow boundary and the fixed six-flow witness.

## Transferring the criterion to the actual smoothing

Let $`K`$ be either actual cross smoothing obtained by removing adjacent $`u,v`$ and adding two edges between their four former neighbors. For an arbitrary set $`A\subseteq V(K)`$, restore both $`u,v`$ on its inside. Edges outside the four attachments keep their cut status. The restored pair has four outside incidences, so the new cut has at most $`|\delta_K A|+4`$ edges. In particular
```math
 b_G(s+2)\le b_K(s)+4\qquad(0\le s\le n-3).                         \tag{IP5}
```
The singleton size in $`G`$ has boundary three. Thus a universal peak bound $`w`$ for **one** actual smoothing of every smallest counterexample would give $`n\le L(w+4)+1`$. IP1 even applies when only some sizes have inexpensive separators. The resulting bounds are finite and large. Neither a uniform peak bound for the required smoothing nor a verification excluding all sizes up to the bound has been established. [Actual smoothing and the four restored attachments](MAGNITUDE-WIDTH.md#3-direct-restoration-bounds-the-original-counterexample).

## Written-proof review

Two independent readers checked all of IP1–IP5 at SHA-256 b223d522f4157cfe91ee16e044a6512f1a84341a52fbb65af0083a569fda92f9 and reopened the original smoothing and bounded-cutwidth arguments. One reader checked the additional multiplicity estimate and the prism comparison at SHA-256 ba1030ca8375a9432e4d1598380c2b1617837e190cb071287bdeea651e19872a.
