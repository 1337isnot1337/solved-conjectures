# Ordinary flow counts detect deterministic six-port transfers

Consider a graph with two marked nonadjacent cubic vertices $`p,q`$ and at least one nowhere-zero $`\mathbb F_5`$-flow. Opening both vertices gives a six-port fragment. In the sector where each triple sums to zero its transfer counts are exactly the ordinary flows of the capped graph. Such a triple is a permutation of $`(a,a,-2a)`$; its category consists of the exceptional label and the magnitude $`\{a,-a\}`$ of its repeated value. The two possible magnitudes are $`\{\pm1\}`$ and $`\{\pm2\}`$.

Nine comparisons of two marked edges, each computed from ordinary flow counts on four small reconnections, determine the signed difference of the two magnitude responses at every input-output label pair. This yields a sufficient condition for a [ring with one separated cap pair](A-FINITE-TRANSFER-CORE-AND-NONVANISHING-FOR-RINGS-OF-SIX-PORT-GRAPHS.md) to have a five-flow. It also tests exactly whether the categorical transfer is deterministic. A physical example with deterministic magnitude reversal would give a counterexample to the oriented five-cycle double cover conjecture.

## Four ordinary flow counts

Choose distinct physical edges $`e,f`$ in any graph, cut them open, and label the three pairings of their four ports by $`0,1,2`$, with pairing zero the original reconnection. Let $`F_i`$ be the nowhere-zero five-flow counts of the resulting graphs. Let $`F_*`$ count the graph attaching all four ports to a common new conservation vertex. The number $`E`$ of flows in the original graph with equal magnitudes on $`e,f`$ satisfies
```math
 E=\frac{8F_0+3F_1+3F_2-2F_*}{15}
 \ \ge\ \frac{|F_1-F_2|}{3}.
```
If $`E=0`$, necessarily $`F_1=F_2\ge F_0`$ and $`F_*=4F_0+3F_1`$.

Indeed the four-port count on a balanced word is $`A+\sum_i B_iP_i`$, where $`P_i`$ indicates that both pairs of pairing $`i`$ sum to zero. This follows by inclusion–exclusion on the internal edges: every connected component must have zero port sum, and the partitions without a singleton are the one-block partition and the three pairings. On the thirteen projective balanced words each pairing selects four words. Each pair of distinct pairings selects one common word and no word selects all three. Summing gives
```math
 F_i/4=4A+\sum_j B_j+3B_i,\qquad F_*/4=13A+4\sum_j B_j .
```
For the two equal-magnitude projective words of the original pairing the counts are $`A+B_0+B_1`$ and $`A+B_0+B_2`$. Their sum times four gives the formula, and their nonnegativity gives the lower bound through their difference. If both vanish, put $`t=A+B_0`$ so that $`B_1=B_2=-t`$. The word common to pairings one and two gives $`A-2t\ge0`$; hence $`F_1/4=3A-4t\ge2t=F_0/4`$. In particular uniform magnitude reversal would force the displayed identities for all three matched pairs of cap edges.

## The signed label matrix

Use the uniform distribution on ordinary five-flows of the capped graph. Let $`I,J'`$ denote the exceptional labels at $`p,q`$, and let $`M,N\in\{1,-1\}`$ encode their repeated magnitudes. Each of $`I,J'`$ is uniform on three labels by the uniform three-port marginals. Define
```math
 D_{ij}=\mathbb E\!\left[MN\,\mathbf1_{\{I=i,J'=j\}}\right],\qquad
 C_{uv}=2\Pr\!\left(|f(e_u)|=|f(e'_v)|\right)-1
```
for edges $`e_u,e'_v`$ incident to the respective caps; here $`|a|`$ means the magnitude class of a nonzero residue. Let $`J_3`$ denote the all-ones three-by-three matrix and put $`S=J_3-2I_3`$. The magnitude sign of edge $`e_u`$ is $`M S_{Iu}`$, since the exception has the opposite magnitude. Therefore
```math
 C=S D S,\qquad D=S^{-1}CS^{-1},\qquad S^{-1}=(J_3-I_3)/2 .
```
The four-count identity computes every entry of $`C`$. Since $`|D_{ij}|\le\Pr(I=i,J'=j)`$, the sum $`\sum_{ij}|D_{ij}|`$ is at most one. It is strictly less than one exactly when some fixed pair of exceptional labels occurs both with equal and with opposite repeated magnitudes. The categorical transfer is deterministic exactly when $`3D`$ is a signed permutation matrix. In fact entries of absolute value $`1/3`$ exhaust both their label marginals and force one magnitude ratio, and conversely a deterministic categorical transport is an equivariant permutation with these marginals.

**Nonvanishing from one additional fragment.** Suppose one fragment of a ring has separated caps in a proper three-edge-coloring, every capped fragment admits a five-flow, and a different fragment satisfies $`\sum_{ij}|D_{ij}|<1`$. Then the ring has a nowhere-zero five-flow, with total zero at each interface. For the label pair witnessing the strict inequality, take a supported perfect matching of the three-by-three label support through that pair. Select one supported amplitude ratio at each of the other two matched pairs. At the distinguished pair the two possible magnitude ratios supply two supported equivariant transports with the same permutation and different switches. Choose an arbitrary supported transport at every other intervening fragment. The two closing transports around the separated fragment induce the same label permutation and different magnitude switches. They cannot both reverse magnitude exactly on the fixed labels, which is necessary for failure by the [one-pair return test](A-FINITE-TRANSFER-CORE-AND-NONVANISHING-FOR-RINGS-OF-SIX-PORT-GRAPHS.md#the-possible-transport-with-one-separated-pair).

For example, the Petersen graph on an outer pentagon, spokes and an inner pentagram has 240 nowhere-zero five-flows. Take caps at two distance-two sites of the outer pentagon. With the labeling in the verifier the signed count matrix is
```math
 240D=\begin{pmatrix}0&8&8\\8&-8&-16\\8&-16&-8\end{pmatrix},
 \qquad \sum_{ij}|D_{ij}|=1/3 .
```
This non-three-edge-colorable cap closure can therefore provide the second fragment even though the coloring criterion does not apply to it.

## Exact single-valued transfers preserve magnitudes

For any two oriented edges in any graph, the numbers of ordinary five-flows with ratios $`2`$ and $`-2`$ are equal. Indeed these two projective words on the opened edges both select only pairing zero in the four-port formula above. Fix the quartic character $`\chi`$ of $`\mathbb F_5^\times`$ with $`\chi(-2)=\mathrm i`$. The two ratios contribute opposite imaginary values, while the other ratios give real values. Hence every edge-pair mean $`\mathbb E\chi(f(e')/f(e))`$ is real. Reversing either edge leaves this fact unchanged.

Suppose the categorical transfer is deterministic, and identify its exception labels at the two caps by its matching permutation. With $`a,b`$ the repeated signed amplitudes in the input and output coordinates, set $`c_i=\mathbb E[\chi(b/a)\mid I=i]`$. For two distinct labels $`u,v`$ let $`w`$ be the remaining label. Conditional on $`I=u`$, the input edge at $`u`$ contributes an additional inverse factor $`\chi(-2)^{-1}=-\mathrm i`$ to the edge ratio, and conditional on $`I=v`$ the output edge contributes $`\mathrm i`$. Thus
```math
 3\,\mathbb E\chi(f(e'_v)/f(e_u))=-\mathrm i c_u+\mathrm i c_v+c_w .
```
The imaginary part and the same equation interchanging $`u,v`$ give $`\Im c_w=0`$ and $`\Re c_u=\Re c_v`$. In particular all three $`c_i`$ are one real constant. If any label switches magnitude, its ratio is in $`\{\pm2\}`$ and its mean is purely imaginary. The common constant is then zero. At each label the two possible output signs occur equally often for every exact input, using scalar invariance to condition further on its amplitude.

If all magnitudes are preserved, the two possible ratios are $`1,-1`$. Their probabilities are likewise independent of the label because the means agree. Consequently a physical transfer with **one exact output per exact input** can only permute the three ports and multiply every signed current by one global sign. Any deterministic categorical magnitude reversal would have to allow two equally weighted exact signs at every row. This classification uses only the zero-total sector.


If any magnitude switches, all nine quartic edge-pair means between the two caps therefore vanish. For each of the nine pairs the two crossed reconnections must give $`F_1=F_2`$: their difference divided by three, up to sign, is precisely the number of ratio-$`1`$ flows minus the number of ratio-$`-1`$ flows. In particular, caps at distance two through another cubic site cannot transmit a deterministic magnitude switch. The two edges meeting there, when both taken outward, have quartic mean $`1/3`$: each is exceptional in one third of the flows, contributing opposite imaginary terms, and the remaining third has ratio one. This gives a local exclusion independent of any coloring or cover.

## A transfer bound from the nontrivial multiplicative characters

These ordinary two-edge reconnections also give a sufficient nonvanishing test for rings with **no prescribed coloring**. For a fragment normalize its twelve-state transfer to have row sum one. Given input label $`i`$ and repeated amplitude $`a`$, let $`p_{ij}(r)`$ be the probability of output label $`j`$ and repeated amplitude $`ra`$. It does not depend on $`a`$. For $`k=0,1,2,3`$ form the three-by-three matrices
```math
 H_{k,ij}=\sum_{r\ne0}p_{ij}(r)\chi(r)^k .
```
The label matrix $`H_0`$ is nonnegative, $`H_2=3D`$ is real, and $`H_3=\overline{H_1}`$. To recover $`H_1`$ form the real edge-pair matrix $`Q_{uv}=\mathbb E\chi(f(e'_v)/f(e_u))`$ from the difference between the two crossed reconnection counts as above, with signs given by the chosen port orientations. Set $`V=J_3+(\mathrm i-1)I_3`$. Conditioning on the two exceptional labels gives $`3Q=V^*H_1 V`$. The eigenvalues $`2+\mathrm i,\mathrm i-1,\mathrm i-1`$ of $`V`$ are all nonzero, so this determines $`H_1`$ without a six-port enumeration.

Fourier inversion on the four ratios shows that nonnegativity of their probabilities is equivalent, entry by entry, to
```math
 H_{0,ij}\ \ge\ L_{ij}=
 \max\!\left\{2|\Re H_{1,ij}|-H_{2,ij},
               \ 2|\Im H_{1,ij}|+H_{2,ij}\right\}.
```
In fact $`H_{0,ij}-L_{ij}=4\min_r p_{ij}(r)`$. The undetermined part contributes the same amount to all four ratios at a given label pair. Its row and column sums are known since $`H_0`$ is doubly stochastic. If the sum of the entries of $`L`$ is three, the nine reconnection tests recover the **entire** twelve-state normalized transfer. In the Petersen example above the sum is three and each row and column has nine positive entries. Two fragments with this cap closure in the ring therefore suffice, even with arbitrarily many other cap-flowable fragments: nine possible states from the first must meet the nine predecessors required by the second.

In the general case $`L`$ is nonnegative. Include seam permutations in the respective transfer matrices by relabeling columns. For the ring multiply the corresponding matrices in cyclic order. Its zero-total count, divided by the product of the fragment row sums, is at least
```math
 \mathop{\mathrm{tr}}\!\left(\prod L\right)
 +\mathop{\mathrm{tr}}\!\left(\prod H_2\right)
 +2\Re\,\mathop{\mathrm{tr}}\!\left(\prod H_1\right).
```
Indeed the four character spaces decompose the twelve-state transfer and on the $`k`$th space the physical operator acts by $`H_k`$. Its trace around the ring is their sum. For the trivial character use the entrywise lower bound on $`H_0`$ and positivity through multiplication. A strictly positive right-hand side gives an ordinary five-flow for the specified ring.

For a ring with one separated fragment there is a quantitative bound independent of the other fragment sizes. Take the product $`B`$ of the $`H_2`$ matrices along the rest of the ring including the closing labels. Let $`\eta>0`$ be the least normalized entry on the guaranteed six exact outputs per row of the separated fragment. Under the normalized distribution on pairs of states across the remaining arc, the probability of compatibility with one of these guaranteed outputs is
```math
 \frac12\left(1+\frac13\sum_{ij}(2\mathbf1_{\{i=j\}}-1)B_{ij}\right).
```
This follows because equal labels need equal magnitudes and distinct labels need opposite magnitudes. The signed joint mass for a label pair is $`B_{ij}/3`$. Thus the normalized ring count is at least $`6\eta(1-\tfrac13\sum_{ij}|B_{ij}|)`$. In particular it is at least $`6\eta(1-\sum_{ij}|D_{ij}|)`$ for any one specified fragment of the remaining arc. Indeed $`|H_2|`$ is entrywise bounded by the doubly stochastic $`H_0`$. Multiplication by these bounding matrices on either side cannot increase the total sum of absolute entries. This gives a positive mass bound even with arbitrarily many intervening fragments.

## Oriented five-cycle double covers

An oriented five-cycle double cover consists of five even subgraphs with consistent cycle orientations that together traverse every edge once in each direction. They may be empty. On any edge, relative to a fixed reference orientation, the vector of the five signed traversals has the form $`e_i-e_j`$ for distinct cover indices. These vectors are conserved at each vertex. Assign the five residues of $`\mathbb F_5`$ bijectively to the five indices and replace $`e_i-e_j`$ by their difference. This produces an ordinary five-flow for every such assignment. This is the root-vector description of an oriented cycle double cover. [Mattiolo et al., *Geometric description of d-dimensional flows of a graph*](https://ajc.maths.uq.edu.au/pdf/94/ajc_v94_p376.pdf)

At a cubic cap the three *outward* index pairs form a directed triangle on three distinct indices: as three directed nonloop edges on the cover indices, they have balanced indegree and outdegree, so must form one three-cycle. If the two index triangles are distinct, the cap transfer is categorically nondeterministic. They meet in either one or two indices. In the two-index case write them as $`abc,abd`$, assign $`(a,b,c)=(0,1,2)`$, and use either $`3`$ or $`4`$ for $`d`$. The exceptional edge in the second triangle changes: it is opposite the unique midpoint of the three assigned residues, which changes from $`d`$ to $`a`$. In the one-index case write the triangles as $`abc,ade`$. Fix the same first assignment and exchange $`3,4`$ at $`d,e`$. The midpoint of $`\{0,3,4\}`$ is $`4`$, so its index changes. In both arguments the entire first cap triple stayed fixed.

For identical index triangles the three edges match by their unordered index pairs. Every residue assignment preserves all three matched magnitudes. Each edge can be exceptional at the first cap and scaling gives both repeated magnitudes there. If the physical transfer is deterministic, it must consequently match all three labels by those index pairs with no magnitude switches. Thus even one switch in a deterministic transfer excludes an oriented five-cycle double cover of the capped graph. Existence of such a cover for all bridgeless graphs remains conjectural.

## A physical cut forced by determinism

Let the two caps again be nonadjacent. If the category transfer is deterministic, every simple circuit containing $`p`$ and avoiding $`q`$ uses **all four nonzero signed residues** in traversal order, in every ordinary five-flow. Otherwise add a nonzero constant around that circuit whose negative was missing. The flow at $`q`$ and the third edge at $`p`$ are unchanged. By invertible categorical determinism the new triple at $`p`$ would have to equal the old triple up to an overall sign. Its unchanged nonzero edge fixes that sign, although its other two currents changed. This is impossible.

More explicitly, normalize the three outward values at $`p`$ to $`(a,a,-2a)`$. For $`t=a`$ or $`t=-2a`$, in the graph with $`q`$ deleted allow traversal of a physical edge in any direction whose signed original current differs from $`-t`$. Define $`U_t`$ to be the set of vertices from which $`p`$ can be reached in this directed graph. Every edge leaving $`U_t`$ in the physical graph with $`q`$ deleted has the same signed outward current $`t`$: it cannot be traversed inward, since the other end would then reach $`p`$. Each incident edge at $`p`$ of current $`t`$ exits $`U_t`$, since a directed path back to $`p`$ would give a simple circuit whose adjustment by $`t`$ is possible. Each remaining incident edge at $`p`$ is bidirectional and remains inside. Thus $`U_a`$ and $`U_{-2a}`$ give two cuts at different magnitudes, transverse at $`p`$ in the sense that their inside edges there are complementary. No physical edge away from $`q`$ crosses both cuts. This provides an independently checkable obstruction for any ordinary flow and any simple test circuit; the two cuts need not be small.

## A nonnegative formal tensor can reverse magnitudes

The partition identities alone allow a deterministic transfer that reverses every magnitude. For balanced triples $`x,y`$, with exceptional labels $`i,j`$, write $`m=1`$ if their repeated magnitudes agree and $`m=-1`$ otherwise. Put $`E_{uv}=\mathbf1_{\{x_u=y_v\}}+\mathbf1_{\{x_u=-y_v\}}`$ and $`H_{uv}=\mathbf1_{\{x_u=y_v\}}-\mathbf1_{\{x_u=-y_v\}}`$. Then $`2E_{uv}-1=m S_{iu} S_{jv}`$, so the following expression equals $`m\mathbf1_{\{i=j\}}`$:
```math
 U=\frac14\sum_{u,v}(1+\mathbf1_{\{u=v\}})(2E_{uv}-1).
```
Indeed $`S^{-2}=(I_3+J_3)/4`$. The expression
```math
 L=\mathbf1_{\{x=y\}}+
   \sum_{u,v}\left(\frac1{20}-\frac14\mathbf1_{\{u=v\}}\right)H_{uv}
```
is $`\tfrac12\mathbf1_{\{i=j,\ m=1\}}`$. For equal repeated amplitudes $`\sum_{uv}H_{uv}=5`$ and $`\sum_u H_{uu}=1+2\mathbf1_{\{i=j\}}`$. For opposite amplitudes both sums negate, while the exact equality indicator vanishes. For different magnitudes both sums vanish. It follows that $`2L-U`$ is one exactly on $`i=j,\ m=-1`$ and zero elsewhere.

All these expressions restrict from six-port partition columns. Inward and outward triples have opposite port signs: $`x_u=y_v`$ imposes a two-port block, $`x_u=-y_v`$ equivalently imposes $`\sum_{k\ne u}x_k=y_v`$ on these balanced triples, and $`x=y`$ imposes three paired blocks. Choose these extensions to all conserved words. Add a sufficiently large multiple of $`1-\mathbf1_{\{\sum_u x_u=0\}}`$, itself a difference of partition columns, to make the extension nonnegative throughout the other sectors. The resulting nonnegative vector satisfies every linear identity of the physical partition span and gives exact categorical reversal at total zero. Whether any graph realizes such a reversal remains open.

The [exact verifier](verify_signed_cap_flow_counts.py) checks the four-port count identity on every partition column, the signed matrix reconstruction, the two index-triangle cases and the formal reversal on all 144 ordered zero-sector word pairs.
