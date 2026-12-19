# A positive interval up to the five-flow endpoint

Let $`G`$ be a finite connected loopless cubic multigraph, and let $`n=|V(G)|`$. In the [branching polynomial](FOURIER-LOOPS.md), sum over all flows $`b`$ in the Klein four-group, allowing zeros. Write $`Z(b)`$ for the vertices seeing only zeros and $`h(b)`$ for those seeing three nonzero currents. The polynomial and its physical endpoint are

```math
        P_G(t)=\sum_b(-3)^{|Z(b)|}t^{h(b)/2},
        \qquad P_G(5)=2^nF_G(5).
\tag{1}
```

Then $`P_G(t)>0`$ on the entire real interval $`1\le t\lt5`$. At $`t=1`$ it counts proper edge-colorings with four labeled colors. At $`t=5`$ it satisfies $`16P'_G(5)=nP_G(5)`$, whether or not the graph is flowable. The endpoint is the one at issue in Tutte's conjecture. The open interval result applies even to graphs with bridges.

## Positive coefficients in a different coordinate

Orient each edge for reading its current, and use opposite outward residues at its ends. Assign every edge a nonzero value modulo five. At a vertex allow either of the following outward triples, in any order.

* an ordinary triple $`(a,a,-2a)`$, which has sum zero.
* a reciprocal triple $`(a,a,2a)`$, whose componentwise inverses have sum zero.

The two types are disjoint. Call a row using these two types a hybrid row. Write $`N_j`$ for the number with exactly $`j`$ reciprocal vertices. For $`p=(2+s)/4`$ one has the polynomial identity

```math
     2^{-n}P_G(1+s^2)=
           \sum_{j=0}^n N_j\,p^{n-j}(1-p)^j .
\tag{2}
```

In particular all the coefficients in this expression are nonnegative integers, $`N_0=F_G(5)`$, and $`N_j=N_{n-j}`$ by inverting every edge current.

To prove (2), take the multiplicative character $`\chi(3)=i`$ on the nonzero residues. The ordinary gate has normalized Fourier coefficient $`(i^j+i^k+i^l)/3`$ if $`j+k+l=0`$ modulo four, and zero otherwise. The reciprocal gate has complex conjugate coefficients since it inverts the three currents. The normalization extracts a factor $`3/16`$ at each vertex. For two odd indices and a two-index, the original numerator is $`-1+2i`$ or its conjugate. All other allowed patterns have real coefficients. The convex interpolation of the two gates thus replaces these two numerators by $`-1+is`$ and $`-1-is`$, respectively, and preserves all the real coefficients. In the [character expansion of the Klein sum](COUNTING-FIVE-FLOWS-FROM-THE-ZERO-STARS-OF-KLEIN-FLOWS.md), conjugate factors alternate around every odd-index circuit. Their product on each successive pair is now $`1+s^2`$. Grouping by Klein support gives the left side of (2), while expanding in actual edge assignments gives the right side. For real $`s`$ outside the convex range the identity follows by polynomial continuation.

Every loopless cubic multigraph admits a proper edge-coloring with four colors, by Shannon's multigraph edge-color bound. Group the four colors into two fixed pairs and assign magnitudes one and two to the two pairs. Each magnitude subgraph consists of paths and even circuits, and the two degrees at every vertex are one and two. On each component choose the sign of one edge. Transport signs so that the two outward currents of this magnitude agree at each internal vertex. Each successive edge reverses the outward sign seen at the next vertex, so even circuits close. Every vertex now has one of the two allowed triples. This produces at least one hybrid row. [Shannon, *A theorem on coloring the lines of a network*](https://doi.org/10.1002/sapm1949281148).

In fact, for any fixed magnitude assignment admitting a hybrid row, its components are paths and even circuits by the same sign condition. Each component has two choices of current signs. It also has two choices of alternating the two edge colors in its assigned pair. Thus the sum of the $`N_j`$ equals the number of proper four-edge-colorings. Substituting $`s=0`$ in (2) gives the assertion about $`P_G(1)`$. For $`0\le s\lt2`$ both gate weights are strictly positive, proving strict positivity on $`[1,5)`$.

Pairing the terms at $`j`$ and $`n-j`$ by the arithmetic–geometric mean inequality also gives the uniform lower bound
```math
                P_G(t)\ge P_G(1)\left(\frac{5-t}{4}\right)^{n/2}
                \qquad(1\le t\lt5).
```

## What endpoint cancellation requires

A reciprocal vertex has nonzero divergence $`4a=-a`$. Since the sum of all divergences is zero, a hybrid row cannot have just one reciprocal vertex. In particular $`N_1=0`$. Differentiate (2) at $`s=2`$ to obtain

```math
               16 P'_G(5)= n P_G(5).
\tag{3}
```

More precisely the multiplicity of a zero at five, taking multiplicity zero for a nonzero value, is the smallest $`j`$ with $`N_j>0`$. This follows from (2) near $`p=1`$, where all terms are nonnegative and $`1-p`$ vanishes to first order in $`5-t`$. Therefore a failure of Tutte's conjecture would give an endpoint root of multiplicity at least two in the original branching variable.

The first-order identity also holds separately at each physical vertex. Let $`w(b)=(-3)^{|Z(b)|}5^{h(b)/2}`$. Then

```math
           \sum_{b:\,v\text{ has three occupied incidences}} w(b)
                   =\tfrac58\sum_b w(b).
\tag{4}
```

Vary $`s`$ at the single vertex $`v`$, keeping $`s=2`$ elsewhere. On the physical side only ordinary rows contribute, as a single reciprocal site is impossible. The derivative is one quarter of the original contraction in the normalization of (1). In the Fourier expansion only a trivalent site varies. At such a site, the ratio of the derivative to its old factor is $`(2+i)/5`$ or $`(2-i)/5`$. The two conjugate choices on its circuit have equal old weight and yield average $`2/5`$. This proves (4). Combining it with the [zero-star derivative](COUNTING-FIVE-FLOWS-FROM-THE-ZERO-STARS-OF-KLEIN-FLOWS.md) shows that at each specified vertex the signed masses with zero, two and three occupied incidences are respectively $`3/16,3/16,10/16`$ times the full signed mass.

In particular the strictly positive circuit sum alone determines the full five-flow count modulo 25. Put $`W_0=P_G(0)`$, the sum of $`3^{c(J)}(-3)^{n-|V(J)|}`$ over disjoint circuit packings (including the empty one). Taylor expansion in integral coefficients and (3) give

```math
        16 W_0\equiv (16-5n)P_G(5)
                    =(16-5n)2^n F_G(5)\pmod{25}.
\tag{5}
```

The factor $`16-5n`$ is invertible modulo five. Thus $`25\nmid W_0`$ proves a five-flow on the original graph. On a snark the established congruence of Agol and Krushkal gives $`5\mid W_0`$, so the next circuit digit is the first possible one. Equation (3) also shows that the coefficient of $`t`$ in $`P_G(t)`$, coming from one theta and disjoint circuits, vanishes modulo five on every snark. For the Petersen graph the circuit sum $`53010`$ is divisible by five exactly once. [Earlier constant-term integral and valuation calculations](FOURIER-LOOPS.md). [Agol and Krushkal, Theorem 1.2](https://arxiv.org/abs/1801.00502).

At higher precision write $`P_G(t)=\sum_j w_jt^j`$. Equation (3) gives the following congruence whenever $`k\ge2`$ and $`5\nmid k-1`$.

```math
 (16(k-1)-5n)P_G(5)\equiv
      16\sum_{j=0}^{k-2}(k-1-j)w_j5^j\pmod{5^k}.
\tag{6}
```

The coefficient on the left is a unit at this precision. Indeed the full sum on the right before truncation is $`16(k-1)P_G(5)-80P'_G(5)`$. Its term at $`j=k-1`$ vanishes and its later terms are multiples of $`5^k`$.

## Moving nearby defects back to ordinary vertices

Let a hybrid row have reciprocal vertices $`u,v`$ of repeated values $`a,-a`$, respectively. Suppose there is a path from $`u`$ to $`v`$ with ordinary internal vertices and with current different from $`-a`$ when each edge is read in path order. Adding $`a`$ along the path keeps all currents nonzero, cancels both endpoint divergences and leaves every internal divergence zero. The resulting row has exactly these two fewer reciprocal sites. Every path of length one or two between these sites through ordinary internal vertices automatically satisfies the current condition since both its first current and its last current lie in $`\{a,2a\}`$. Consequently a hybrid row with exactly two reciprocal vertices at distance at most two proves a five-flow on the original graph.

More generally a hybrid row whose reciprocal set lies in a single closed neighborhood always repairs. Fix its center $`w`$. For each reciprocal neighbor $`v`$ with repeated value $`a_v`$, add $`a_v`$ from $`v`$ to $`w`$ along one incident edge. Its original outward current is $`a_v`$ or $`2a_v`$, so no zero is introduced. All those neighbors now conserve, and all other sites outside $`w`$ already conserve. Conservation at $`w`$ follows by summing over the graph. This works for any number of reciprocal vertices in the neighborhood. Softening both gates with positive weights on this whole neighborhood, while asking for ordinary gates everywhere else, therefore gives a strictly positive count exactly when the original graph has a five-flow.

There is also an exact local count. On a specified edge $`e=uv`$ in a simple cubic graph, rows whose reciprocal set is exactly $`\{u,v\}`$ are in bijection with full five-flows in which $`e`$ has the same role at both ends. This includes both doubly exceptional and doubly repeated edges. In the forward repair add $`a`$ from $`u`$ to $`v`$. If the old outward current at $`u`$ was $`2a`$, its new value is $`-2a`$, exceptional in the ordinary triple. If it was $`a`$, its new value is $`2a`$, repeated in the ordinary triple $`(a,2a,2a)`$. At both sites these steps reverse uniquely once the role and the flow are known. Since every vertex has a single exceptional incidence, at least $`|E|-n=n/2`$ edges of any full five-flow are ordinary repeated incidences at both ends.

Let $`\rho`$ be the smallest number of reciprocal sites. The multiplicity statement gives $`(t-5)^\rho\mid P_G(t)`$ in $`\mathbb Z[t]`$, including when $`\rho=0`$. Since $`W_0>0`$, this bounds $`\rho`$ above by the exponent of five dividing $`W_0`$. In particular, if $`25\mid W_0`$ but $`125\nmid W_0`$, a graph without a five-flow must have a hybrid row with exactly two reciprocal sites. Its two repeated values are opposite, and their graph distance is at least three.

For such a row with no repair, the set reachable from $`u`$ by permissible directed edges contains $`u`$ and excludes $`v`$. Every edge leaving it has outward current $`-a`$. Enlarge the set by all complementary components except the one containing $`v`$. The resulting banks are connected and all remaining outgoing currents still equal $`-a`$. Summing divergences gives a bond of width congruent to one modulo five. All neighbors of $`u`$ are on its bank and all neighbors of $`v`$ are on the opposite bank, by the automatic first and last step of the path test.

On a bridgeless simple cubic graph this bond has width at least six. If its width is six, both banks are cyclic. Indeed a tree bank would have four sites and its defect and three neighbors would form the entire tree. On the $`u`$ side each leaf would see two boundary currents $`-a`$ and send $`2a`$ to the center. The center would then see three copies of $`-2a`$ in place of its reciprocal triple. The opposite bank follows by changing signs. Consequently cyclic edge connectivity at least seven forces a bond of width at least eleven in this case. These widths are compatible with high cyclic connectivity, so excluding the multiple root still requires further information.

## Restoring a whole reciprocal bank across a cut

Let $`U`$ be exactly the set of reciprocal sites and let $`b`$ be the word of currents on its cut, measured outward from $`U`$. Inverting every incidence on the $`U`$ side gives an ordinary flow fragment with boundary $`b^{-1}`$, where inversion is entrywise. The complement is an ordinary fragment with boundary $`-b`$. In particular both $`b`$ and $`b^{-1}`$ sum to zero. Write $`h_U(w)`$ for the number of ordinary extensions of word $`w`$ into the bank.

For any fragment $`h_U(w)`$ depends only on which labeled subsets of $`w`$ sum to zero. Indeed, inclusion–exclusion on internal edges with zero current gives a sum over internal subgraphs. On any such subgraph, the boundary extends if and only if its total on each connected component is zero. In that event the number of extensions is the size of its unrestricted cycle space. This proof works for disconnected banks and repeated port owners.

A word and its inverse have the same zero-sum subsets exactly when all entries have the same magnitude, or no signed entry repeats. In the first case inversion acts by a common scalar. In the second, a word contains at most the four different nonzero residues. Singletons and three distinct residues never sum to zero, and inverse preserves opposite pairs and the full set of four. Conversely, a repeat $`a,a`$ together with an entry $`c`$ of the other magnitude gives $`c=2a`$ or $`-2a`$. The triple sums to zero in exactly one of the two words.

If the cut has at most five edges, the total sum conditions guarantee one of the two favorable cases. Write $`u,v`$ for the differences of the positive and negative counts in the two magnitudes. Then $`u+2v`$ and $`u-2v`$ both vanish modulo five, so $`u,v`$ are separately multiples of five. At odd width at most five the only possibility is five identical entries. At even width at most four, the magnitudes occur in opposite pairs. A mixed word of length four consists of the four distinct residues.

It follows that a hybrid row with $`|\delta(U)|\le5`$ certifies a five-flow on the original graph, regardless of the size of $`U`$. More precisely the number of rows whose reciprocal set is exactly $`U`$ equals the number of ordinary flows whose boundary across this cut also has zero inverse sum. For the words satisfying both sum conditions, replace $`h_U(b^{-1})`$ by $`h_U(b)`$ in the sum of $`h_U(b^{-1})h_{V\setminus U}(-b)`$ over boundary words. The same transfer works at every cut width for a hybrid row with a single boundary magnitude.

At width six the new possibility, apart from one magnitude, is the word $`(a,a,-a,-a,2a,-2a)`$ up to scaling and reordering. The only zero-sum subset tests that change under inversion are the two complementary triples and their alternatives obtained by exchanging the last two labels. Hence any failure of this transfer at width six must distinguish those two ways to split the same six physical ports into zero-sum triples. The two sum conditions alone do not settle that case.

The [exact verifier](verify_klein_zero_star_transform.py) checks the hybrid polynomial, its four-edge-coloring value, its first derivative, the adjacent-site counts and the transfer across every bank of width at most five on six test graphs.
