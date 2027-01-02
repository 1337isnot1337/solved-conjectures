# Choosing the remaining signs of a cubic five-flow

Let $`G`$ be a loopless cubic multigraph on $`n`$ vertices. At each vertex of a nowhere-zero $`\mathbb F_5`$-flow, all outward currents of magnitude two have the same sign. Write their value as $`-2\sigma_v`$, where $`\sigma_v\in\{1,-1\}`$. Prescribe either sign at any set of vertices. If the smaller of the two numbers of signs still needed is $`r\ge1`$, there is a list of at most $`\binom{5r}{5}`$ **vertices of the original graph** on which all $`r`$ signs of that kind can be placed whenever the prescription extends. There is no bound on the number of vertices left unsigned. All edge magnitudes are free throughout.

The full sign partition is the classical balanced valuation. The reduction below concerns choosing its unassigned entries. The distinct [vertex magnitude partition](ALL-CUBIC-FIVE-FLOWS-BY-MATCHINGS-ON-A-MAGNITUDE-CUT.md) specifies which *magnitude* occurs twice. Even prescribing that partition completely leads to an [NP-complete extension problem](PRESCRIBED-MAGNITUDE-PARTITION-AND-HYPERGRAPH-COLORING.md).

## Orienting three copies of each edge

Fix an orientation for reading edge currents. The four nonzero residues modulo five have unique odd representatives in $`\{-3,-1,1,3\}`$, compatible with reversing an edge. In a physical flow their outward sum at a cubic vertex is an odd multiple of five between $`-9`$ and $`9`$, hence $`5\sigma_v`$ for a sign $`\sigma_v`$. A positive sum requires at least one $`+3`$ and permits no $`-3`$. Its magnitude-two residues therefore all equal $`-2`$. The negative case follows by reversal. Summing divergences gives equally many vertices of each sign.

Replace each edge by three distinguishable parallel copies. Every odd representative is a sum of three unit signs, and any orientation of the copies gives one odd representative by summing along the reference edge. The positive and negative vertices must have outdegrees $`7`$ and $`2`$, respectively. This is an existence correspondence. The choices of copies realizing a modular flow can have multiplicity.

Call each edge copy a token. A slot at a vertex can be matched to any token incident with it. Matching seven or two slots at each vertex to distinct tokens uses all tokens when the signs balance. The matched endpoint is the tail of its token. For positive set $`P`$, Hall's condition for any vertex set $`S`$ reduces to
```math
  2|S|+5|S\cap P|\le 3(e(S)+|\delta(S)|)
  \quad\Longleftrightarrow\quad
  5(2|S\cap P|-|S|)\le3|\delta(S)|.
```
Checking the full slot set at its owners suffices for every slot subset. Taking the complementary shore recovers the absolute-value inequalities for Jaeger's $`\pm5/3`$ balanced valuation. [Jaeger's criterion in Li et al., Theorem 2.5](https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao01_Paritysub-5-flow_GC2015.pdf).

## Choosing five slots at a time

Reverse all signs if necessary so the less frequent remaining sign is positive. Let $`P_0`$ be the fixed positive set and let $`r=n/2-|P_0|`$. Reject inconsistent counts before this step. Reserve two compulsory slots at every vertex and five additional compulsory slots at each member of $`P_0`$. Call this slot set $`C`$. An unsigned vertex $`v`$ has a further block $`B_v`$ of five optional slots. If $`C`$ cannot be matched, no prescription extends. At $`r=0`$, matching $`C`$ decides the question.

Take the transversal matroid of all slots against tokens and contract $`C`$. An optional slot set is independent in this contraction exactly when it can be matched together with $`C`$. A matching of $`C`$ leaves precisely $`5r`$ free tokens, so the residual rank is at most $`5r`$. A completion exists precisely when $`r`$ entire blocks form an independent union of size $`5r`$. Their owners receive the positive sign.

For an explicit representation, put an independent variable in every incident token-row, slot-column position and zeros elsewhere. A minor with an available perfect matching has a distinct determinant monomial for each matching. Thus column independence over the rational function field equals matchability, in any characteristic. Quotient out the span of the compulsory columns. For each optional owner let $`w_v`$ be the wedge of its five residual columns in a fixed order. Choose physical owners whose vectors form a basis for the span of the $`w_v`$. There are at most $`\binom{5r}{5}`$. Given a completion using an unlisted owner, wedge its basis expansion with all its other chosen blocks. The nonzero product has some nonzero summand, giving a listed replacement. It differs from every owner kept since a repeated column has zero wedge. Iterating confines the completion to the list. This is the five-element case of linear representative families. [Fomin, Lokshtanov, Panolan and Saurabh, Theorem 3.1](https://doi.org/10.1145/2886094).

One list can also answer restrictions announced later. For an integer $`q\ge0`$, successively choose and remove $`q+1`$ disjoint bases of the remaining block vectors, stopping if their span becomes zero. Their union $`L`$ has at most $`(q+1)\binom{5r}{5}`$ owners. Suppose a set $`A`$ of unsigned vertices must now be positive and at most $`q`$ further vertices are forbidden to be positive. If these instructions extend, there is a completion with its positive owners in $`A\cup L`$, respecting the exclusions. Indeed a selected owner outside $`A\cup L`$ has nonzero block vector and survives each basis extraction. At least one extracted basis misses all forbidden owners, and its span contains that vector. The replacement proof keeps $`A`$ fixed. If a query names an owner outside $`L`$, that owner's block must remain available for the query.

## An order-independent test

For the unmodified completion problem take $`q=0`$ and write $`c=|L|`$. One can encode the resulting selection test by a matrix with at most $`5r`$ rows and $`5c`$ columns over a finite field whose elements take $`O(r\log(2c))`$ bits for $`c\ge1`$. For each feasible selection of $`r`$ listed owners choose an original nonsingular matching minor on the compulsory slots together with their blocks. Include one nonsingular compulsory minor. Every individual incidence variable has degree at most one in each chosen minor. Their product is nonzero and has individual degrees at most $`1+\binom cr`$. Over a field of larger order, induction on the variables gives a specialization where the product is nonzero. All infeasible selections still have every matching minor zero. Contract the specialized compulsory columns to obtain the matrix. The bound is on a selection representation. Reconstructing edge currents from selected owners uses a matching in the original slot graph.

There is also a combinatorial representation with $`O(c r^2+c+r)`$ vertices. Fix a matching of $`C`$. Direct every unused incidence from slot to token and every matched incidence from token to slot. Take the $`5c`$ listed slots as sources and the $`5r`$ free tokens as sinks. Vertex-disjoint augmenting paths from a set of sources exist exactly when those slots can be matched together with $`C`$, by symmetric difference with the fixed matching. The directed cut-covering theorem supplies a vertex set containing a minimum separator for every pair of subsets of the two terminal sets. Its size is $`O((5c)(5r)(5r))`$ because the full minimum cut is at most the number of sinks and the theorem permits deleting terminals. Add all terminals. Between retained vertices put an arc whenever they are joined by a directed path with only discarded internal vertices. A separator among retained vertices blocks the same paths before and after these shortcuts. Consequently the shortcut graph preserves every relevant minimum cut and hence every linkability test by Menger's theorem. The size bound counts vertices. The number of shortcut arcs can be quadratic in that bound. The cut-covering algorithm is randomized polynomial time with high success probability. No ambient connectivity assumption enters. [Kratsch and Wahlström, Theorem 3](https://arxiv.org/pdf/1111.2195#page=24).

The incidence representation and exterior bases can likewise be computed by random finite-field evaluation with high success probability. For example, choose one witnessing minor for each independent subset of the original columns. If there are $`N`$ columns and $`M`$ tokens, their product has total degree at most $`M2^N`$. A random specialization over a field of order exceeding $`2M2^N`$ preserves all independences with probability greater than one half, and its elements have polynomial bit length. Increasing the field order increases the success probability. Starting at the scalar $`1`$, process listed blocks one at a time, retaining a basis of the products of $`j`$ distinct processed block vectors in each exterior power $`\bigwedge^{5j}`$. Each update keeps the old products and adds their products with the new block. The top space is nonzero exactly when a selection extends. The total ambient dimension across the retained spaces is at most $`2^{5r}`$, giving $`2^{O(r)}`$ field operations times a polynomial in the input size. A reported selection is verified exactly by matching its slots. A finite test with small $`r`$ applies when one color is already largely prescribed. In the unrestricted graph $`r=n/2`$.

## What occurs at every edge of a minimum obstruction

Let $`e=uv`$ be any edge of a minimum cubic counterexample. Deleting $`e`$ leaves a graph with an integer five-flow. Its positive orientation selects the set $`P_0`$ of vertices of outdegree two among the remaining cubic vertices; neither endpoint belongs to it. In the original graph this gives $`|P_0|=n/2-1`$. Use these as the only prescribed signs. The [single-unit cut bound (U1)](ONE-UNIT-CUT-OBSTRUCTION.md#1-a-private-integer-flow-leaves-at-most-one-unit-of-deficit) says the compulsory Hall slack
```math
 h(S)=7|S|-3e(S)-5|S\cap P_0|
```
is at least $`0,4,5`$ when $`S`$ contains respectively zero, one or two of $`u,v`$. Therefore every subset of their ten optional slots using at most four per endpoint and at most five in total is independent. Five at one endpoint would already complete a bisection and give a five-flow. Six in total exceed the free-token count. The restriction on these ten slots is thus exactly the rank-five truncation of two disjoint uniform rank-four matroids on five elements each. The two endpoint blocks span distinct hyperplanes in a five-dimensional space. Every other unsigned block has rank at most four as well, since a single rank-five block would complete the prescription. This describes the obstruction for the actual graph with all magnitudes free. Bounding the number of signs one must release to overcome a failed prescription remains open.

## Subspaces on the original edges

The same rank-five space distinguishes the incidences of the original graph. Use the rational function field of the compulsory incidence entries and quotient the vector space on **all** tokens by the independent compulsory columns. Call the quotient $`V`$; it has dimension five. Give a physical edge $`f`$ the space $`L_f\subseteq V`$ spanned by the three images of its own token coordinate vectors. At any vertex put
```math
 W_v=\sum_{f\ni v}L_f,\qquad d_v=\dim W_v.
```
For every vertex and edge one has
```math
 d_v=\min\bigl(5,\min_{S\ni v}h(S)\bigr),\qquad
 \dim L_{xy}=\min(3,d_x,d_y).                         \tag{PS1}
```

For the first formula, give $`v`$ five fresh generic slots, even if $`v`$ already had seven compulsory slots. Their columns range independently over the span of the nine incident token coordinates. After taking the quotient their rank over the enlarged function field is $`\min(5,\dim W_v)=\dim W_v`$: choose token coordinates with independent images and evaluate that many columns at them to see a nonzero minor. Adjoining $`j\le5`$ slots there preserves matchability exactly when $`h(S)\ge j`$ for every $`S\ni v`$, by Hall. The formula follows for both prescribed and unprescribed vertices.

For the second formula adjoin $`j\le3`$ *coordinate vectors* belonging to copies of the particular edge $`xy`$. Independence together with the compulsory columns is equivalent to the existence of a compulsory matching avoiding those $`j`$ tokens. Expand a minor in the coordinate columns to obtain an ordinary matching minor on the remaining rows. Deleting the tokens reduces the Hall slack by $`j`$ exactly on the sets containing $`x`$ or $`y`$. Thus every choice of $`j\le\min(3,d_x,d_y)`$ copies is independent and a larger choice is dependent. Different parallel edges have separate triples of coordinates.

The spaces $`W_v`$ together span $`V`$. Every fixed positive vertex has $`d_v\le2`$ because $`h(\{v\})=2`$. At every other vertex $`d_v\le4`$ because five independent slots would give a physical five-flow. Along each edge with $`d_x\le\min(3,d_y)`$ one has $`W_x=L_{xy}\subseteq W_y`$. In particular a connected set of vertices of one rank at most three carries a single common subspace. Distinct rank-four endpoint spaces meet in dimension three, so their edge space is their entire intersection. For the designated $`uv`$ the preceding two-block restriction forces the two rank-four spaces to span $`V`$, hence
```math
  W_u+W_v=V,\qquad W_u\cap W_v=L_{uv},\qquad \dim L_{uv}=3.
```
The signed data select the original compulsory slots. These edge and vertex ranks then constrain the whole graph at once. They give no bound on the number of distinct rank-four spaces.

Each rank-four vertex $`w`$ also gives a connected induced subgraph of the physical graph. In the transpose of the original compulsory incidence matrix, restrict the columns to tokens on edges avoiding $`w`$. The space of dependencies has dimension $`5-d_w=1`$: extend a dependency by zeros on the nine incident tokens, obtaining exactly a functional on $`V`$ annihilating $`W_w`$. The nonzero support is therefore the unique minimal dependent set. Its combinatorial matroid is again transversal, now matching tokens to compulsory slots. Swapping two copies of any edge preserves this matroid and hence the unique circuit. Its support consists of all three copies of a nonempty physical edge set $`F`$.

Put $`T=V(F)`$. The circuit itself fails Hall and every proper subset passes, so its number of tokens exceeds its number of neighboring compulsory slots by exactly one. It is connected since disjoint edge components have disjoint sets of neighboring slots. Every physical edge induced on $`T`$ belongs to $`F`$: if one were missing, adding its three tokens would give at least four more tokens than slots on that set, contradicting nullity one away from $`w`$. In particular
```math
  3e(T)=2|T|+5|P_0\cap T|+1,\qquad
  3|F'|\le2|V(F')|+5|P_0\cap V(F')|
  \quad(F'\subsetneq E(G[T])).                         \tag{PS2}
```
A vertex belongs to $`T`$ precisely when the functional is nonzero on some incident token, equivalently $`W_x\not\subseteq W_w`$. The two subgraphs at $`u,v`$ are distinct: each avoids its own endpoint and contains the other. Their vertex counts are unrestricted.

## Uncrossing the two endpoint circuits

Write $`T_w`$ for the vertex set in (PS2) and $`S_w=V(G)\setminus T_w`$. For $`w=u,v`$, the shore $`S_w`$ is the **largest** set of Hall slack four containing $`w`$. Indeed $`h(S_w)=4`$ by (PS2) and the five free tokens. If $`S\ni w`$ has slack four, its complement has one more internal token than compulsory slots. Those tokens have a dependence avoiding $`w`$ and must contain its unique circuit. Hence $`S\subseteq S_w`$.

Define $`I=T_u\cap T_v`$, $`O=V(G)\setminus(T_u\cup T_v)`$, $`X=T_v\setminus T_u`$ and $`Y=T_u\setminus T_v`$, so $`u\in X`$ and $`v\in Y`$. Applying the graphic slack identity to $`S_u,S_v`$ gives
```math
  8=h(O)+h(V(G)\setminus I)+3|E(X,Y)|\ge0+5+3 .
```
The union of the two shores contains both endpoints, and $`uv`$ crosses between their differences. Thus equality holds throughout and $`E(X,Y)=\{uv\}`$. This identifies the canonical circuits with the maximal shores in the [endpoint uncrossing identity (U7)](ONE-UNIT-CUT-OBSTRUCTION.md#3-the-two-endpoint-cores-share-a-zero-residual-barrier).

Write $`b(A)=2|A|+5|P_0\cap A|`$ for the number of compulsory slots in $`A`$. Every constituent of $`O`$ has vertex space zero by (PS1) and $`h(O)=0`$. Every connected component $`J`$ of $`G[I]`$ satisfies $`3e(J)=b(J)`$ and can match its internal tokens perfectly to its compulsory slots. Indeed $`h(V(G)\setminus I)=5`$ gives $`3e(I)=b(I)`$. The tokens on $`I`$ form a proper subset of either circuit and therefore admit a matching into its own slots, which equality forces to be perfect component by component.

Both exclusive regions $`X,Y`$ are connected. Set $`q(A)=3e(A)-b(A)`$. Then $`q(I)=0`$, $`q(I\cup X)=1`$, and every proper vertex subset of the circuit $`I\cup X`$ has nonpositive $`q`$ by (PS2), including any isolated vertices. If $`X`$ had two or more components $`X_j`$, each increment $`q(I\cup X_j)-q(I)`$ would be nonpositive. They sum to $`q(I\cup X)-q(I)=1`$ since distinct components have no edges between them. Apply the same argument to $`Y`$. Deleting $`I\cup O`$ therefore leaves two connected subgraphs joined by the single bridge $`uv`$. Each component of $`I`$ is adjacent to both, since $`I\cup X`$ and $`I\cup Y`$ are each connected.

A candidate for the last positive sign must lie in $`I`$ because every vertex outside it belongs to $`S_u`$ or $`S_v`$, each of slack four. The following token accounting applies whenever the same private-flow data have both endpoint ranks four, including flowable control graphs. In any completion all tokens incident with $`O`$ are assigned there by its zero slack. Let $`j`$ of the three tokens of $`uv`$ be assigned to $`X`$. Then $`I`$ receives exactly $`1+j`$ of its interface tokens from $`X`$ and $`4-j`$ from $`Y`$. To see this, (PS2) for $`X\cup I=T_v`$ and the equality on $`I`$ give $`b(X)=3e(X)+3|E(X,I)|-1`$. The slots of $`X`$ receive its own internal tokens, $`j`$ tokens of $`uv`$ and the remaining tokens on $`E(X,I)`$. Apply the same count to $`Y`$. Individually $`X`$ can release any one specified token on $`E(X,I)`$ when it takes none of $`uv`$: delete that token from the circuit on $`X\cup I`$ and match all other circuit tokens to its equally many compulsory slots. The slots on $`I`$ are occupied by its internal tokens. The identical statement holds for $`Y`$.

The [exact checker](verify_five_flow_sign_spaces.py) compares physical circulations, Hall inequalities and slot matchings, including individual edge-copy deletions. On the cube with three-bit vertex labels the endpoint circuits can overlap even for a private integer flow. Orient every edge toward its larger label. In lexicographic edge order
```math
 (01,02,04,13,15,23,26,37,45,46,57,67)
```
take currents $`(2,-3,1,1,1,-4,1,-3,0,1,1,2)`$. They conserve as integers. Directing nonzero edges along their current gives $`P_0=\{0,1,2\}`$. Here $`S_4=\{0,1,2,4\}`$, $`S_5=\{0,1,2,5\}`$ and $`I=\{3,6,7\}`$ induces a path. Only vertex $`7`$ completes the bisection. This example isolates the effect of private-flow realizability; the minimum obstruction also rules out that last completion.
