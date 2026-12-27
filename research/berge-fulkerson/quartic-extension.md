# Two prescribed matchings and complementary supports

Research note for <https://github.com/1337isnot1337/solved-conjectures/issues/297>, 27 December 2026. OpenAI Codex and Cinna Davis.

We give an exact test for extending two perfect matchings to a Berge–Fulkerson cover and a sufficient condition in terms of an orientation of a quartic graph. We examine a second test based on a binary matrix. It works for arbitrary Lagrangians up to length eight and fails at length ten. The obstruction lies outside the quartic graph case. **The existence of a suitable pair of matchings in every bridgeless cubic graph remains open.**

## From two matchings to one quartic graph

The path rule below appears in the repository's prescribed-pair argument at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/berge-fulkerson/PRESCRIBED-PAIR.md>. Francesco Baccetti uses binary readings and a parity argument on one circuit with two or four marks in his work on two cycles joined by a perfect matching at <https://github.com/fcescob/bf-permutation/commit/6b72e57f3c12536194a6c7c899a5e3beddcb27b6>. We include those ingredients to specify the scope of the extension.

Fix two perfect matchings $`M,N`$ of a cubic graph. The symmetric difference $`U`$ is a union of even circuits. In the spanning graph $`R=G-(M\cup N)`$ the vertices of $`U`$ have degree one, and all others have degree two. The components of $`R`$ are paths pairing vertices of $`U`$ and possibly some detached circuits.

Mark the paths of even length in edges. Call the remaining paths ordinary. Construct a quartic multigraph $`H`$ from the circuits in $`U`$ as follows.

* Identify the two ends of each marked path.
* Add two parallel edges between the two ends of each ordinary path.

Discard $`R`$. Keep parallel edges and loops when they arise. A loop uses two ports of a vertex and precludes proper edge-colouring.

**Proposition 1.** The fixed pair extends to six indexed perfect matchings covering each edge twice if and only if all detached circuits are even and $`H`$ has a proper four-edge-colouring.

Indeed, the four further matching positions give four colours. Edges in both fixed matchings need no colour, edges of $`U`$ need one, and edges of $`R`$ need two distinct colours. At each interior path vertex or detached circuit vertex the two pairs of colours must be complementary. On $`U`$ the two incident circuit edges need distinct colours, and the remaining pair goes on the path edge. Thus at the ends of a marked path the circuit pairs must be complementary, exactly the rule at an identified vertex. On an ordinary path the circuit pairs must be equal, exactly the condition for filling the two parallel edges by the other pair of colours. These rules reverse by alternating complements. This also proves the assertion for $`U=\varnothing`$.

## Readings and the shadow

Work in one connected component of $`H`$ of order $`n`$. Write $`V=(\mathbb F_2^2)^n`$ and equip it with the sum of the determinants on the coordinate planes. Write $`\langle\cdot,\cdot\rangle`$ for this alternating form, and $`[\cdot,\cdot]`$ for one determinant.

At each vertex order the four ports once. A binary circulation assigns bits to edges with sum zero at every vertex. For port bits $`a_1,\ldots,a_4`$ define the reading
```math
\pi(a)=(a_1+a_2,a_1+a_3).
```
It vanishes exactly when all four bits agree. Let $`L`$ be the image of the circulation space under the full list of readings. On two even port tuples the bracket of the readings is the dot product of the tuples. Summing over vertices counts each edge twice. Therefore $`L`$ is isotropic. The circulation space has dimension $`2n-n+1=n+1`$, and the kernel consists of the two constant assignments by connectivity. Hence $`L=L^\perp`$ and $`\dim L=n`$. We call such a space Lagrangian.

A four-edge-colouring with colours in $`\mathbb F_2^2`$ is a pair of binary circulations whose readings $`x,y`$ satisfy $`[x_i,y_i]=1`$ everywhere. Indeed the four port colours have sum zero, and after translating the first to zero they have the form $`0,p,q,p+q`$ with the two differences independent exactly under this determinant condition. We call $`x,y`$ a solution pair. Equivalently $`x,y,x+y`$ have full support. A solution pair gives four colourings by translation.

The next statements use any Lagrangian $`L\subseteq V`$, regardless of its source. Set $`Q(z)=|\operatorname{supp}z|\bmod 2`$. Its polar form is the alternating form above, so it restricts to a linear functional on $`L`$. Define the shadow
```math
D=\{s\in V:\langle s,x\rangle=Q(x)\text{ for every }x\in L\}.
```
This is the usual shadow of an additive self-dual code in binary coordinates. See Eric Rains, <https://arxiv.org/pdf/quant-ph/9611001#page=3>. More generally denote by $`D_h`$ the same set with any linear functional $`h`$ on $`L`$ in place of $`Q`$. This is a coset of $`L`$ by nondegeneracy and self-duality.

**Proposition 2.** A solution pair exists if and only if two elements of $`D`$ have disjoint supports whose union is all coordinates.

To prove this, take $`x\in L`$ of full support. Put
```math
T_x=\{z:z_i\in\{0,x_i\}\},\qquad K_x=L\cap T_x .
```
The linear equations $`[x_i,y_i]=1`$ for $`y\in L`$ have dependencies precisely indexed by $`K_x`$. A sum of rows vanishes on $`L`$ exactly when the subword of $`x`$ on those rows belongs to $`L^\perp=L`$. Thus the equations are consistent exactly when $`Q`$ vanishes on $`K_x`$. For any $`s\in D`$ this says $`s\in K_x^\perp=L+T_x`$, since $`T_x`$ is itself Lagrangian. Hence some $`t\in D\cap T_x`$ exists, giving $`t,t+x`$ with complementary supports. Conversely two such elements have sum $`x\in L`$ of full support and give the same consistency criterion. The argument also proves that $`D_h`$ contains two elements of complementary supports precisely when some full $`x`$ has $`h(K_x)=0`$.

Every $`s\in D`$ has $`Q(s)=n\bmod 2`$. In fact the sum of $`(-1)^{Q(z)}`$ over all $`z\in V`$ is $`(1-3)^n`$. On a coset $`s+L`$ the sum vanishes unless that coset is $`D`$, in which case it equals $`(-1)^{Q(s)}2^n`$.


## A two-vertex sufficient condition in any order

We first record how to choose coordinates. A graph representation of $`L`$ has the form
```math
L=\{(z,Az):z\in\mathbb F_2^n\},
```
where the local coordinate is $`(z_i,(Az)_i)`$ and $`A`$ is a symmetric binary matrix with zero diagonal. Such representations are standard, see Danielsen and Parker, <https://arxiv.org/pdf/math/0504522>. The following choice of local axes matters here.

Choose one vertical line in each of some coordinate planes, so that their sum has trivial intersection with $`L`$. One can extend the choice to all planes. At a new plane, at most one line is forbidden. If two choices failed, witnesses in $`L`$ would pair to one on that plane and zero on all others, contrary to isotropy. Projection onto the first entries in the resulting local bases is now invertible, giving a matrix $`A`$. Isotropy says $`A`$ is symmetric. Adding the first coordinate to the second where necessary removes the diagonal and preserves the vertical lines. Every local basis change preserves determinants and support.

Call $`L`$ indecomposable if it is not a direct sum on two nonempty complementary coordinate sets. Then the graph of $`A`$ is connected. For a coordinate set $`S`$ write $`L[S]`$ for the vectors in $`L`$ supported there. We will use
```math
\rho(S)=|S|-\dim L[S]=\operatorname{rank}_{2} A[S,\bar S].
```
The equality follows by setting $`z_{\bar S}=0`$ and $`(Az)_{\bar S}=0`$. In particular a decomposition of $`L`$ has no edge of the graph between its parts, since the two summands must each be Lagrangian in their own coordinates.

**Theorem 3.** If $`L`$ is indecomposable, $`n`$ is even, and its shadow contains a vector of weight at most two, then a solution pair exists.

If $`D=L`$, take the full word $`(\mathbf 1,A\mathbf 1)`$ and the zero word in the graph representation. These have complementary supports. Otherwise the hypothesis and the parity of $`D`$ give $`s\in D`$ supported on two vertices $`a,b`$. Choose the vertical lines there to be spanned by $`s_a,s_b`$. Their sum meets $`L`$ trivially. It cannot contain $`s\in L`$, since then $`D=L`$. A vector in $`L`$ supported at just one of those positions with the prescribed value would pair to zero with $`s`$ despite having weight one.

Use the graph representation with those choices. Now $`s=(0,e_a+e_b)`$. The weight parity of $`(z,Az)`$ is
```math
\mathbf 1^t z+\mathbf 1^t A z+z^t A z=(\mathbf 1+A\mathbf 1)^t z .
```
It follows that $`a,b`$ are precisely the even-degree vertices of the graph. Choose a shortest path from $`a`$ to $`b`$ and take $`z`$ to be zero on the path and one elsewhere. The path is induced. Each end has exactly one neighbour on it and each interior vertex has exactly two. Thus every path vertex has an odd number of neighbours off the path. The word $`s+(z,Az)`$ vanishes exactly at $`a,b`$, as required by Proposition 2.

**Corollary 4.** Suppose a connected quartic multigraph of even order has edge-connectivity at least four. If it has an orientation with at most two vertices of indegree two, all other vertices being sources or sinks, then it has a proper four-edge-colouring.

Indeed let $`s`$ be the readings of the port bits that are one at heads and zero at tails. The bits have even sum at every vertex. For a circulation with reading $`x`$, the pairing with $`s`$ counts its edges modulo two. That is also the parity of the number of vertices of degree two in the circulation, which is $`Q(x)`$. Thus $`s\in D`$, and its support is exactly the set of balanced vertices. Conversely all of $`D`$ is obtained this way, since reversing edges in a circulation adds its reading to $`s`$.

To see indecomposability, take a nonempty proper vertex set $`S`$, let $`k`$ count edges across its cut and let $`c_S,c_{\bar S}`$ count components on the two shores, including isolated vertices. A circulation with readings zero off $`S`$ has constant edge bits at every vertex off $`S`$, with one bit per component there. Once these bits are fixed, any remaining freedom is an internal circulation on $`S`$, of dimension $`2|S|-k/2-|S|+c_S`$. Subtracting one dimension for the constant assignments gives
```math
\dim L[S]\le |S|-k/2+c_S+c_{\bar S}-1\le |S|-1.
```
Each component of each shore sends at least four cut edges, so both component counts are at most $`k/4`$. Now apply Theorem 3.

## The binary split condition

Say that a Lagrangian of length $`2r`$ has a split if its projection onto some $`r`$ coordinate planes is bijective. By isotropy the projection onto the other $`r`$ planes is then bijective too. In a graph representation this is exactly an invertible crossing block $`A[S,\bar S]`$. In arbitrary coordinates it makes $`L`$ the graph of a linear map on $`r`$ planes preserving the alternating form, which we call a symplectic map.

For a connected diagram, this test includes the binary uniqueness condition used by Baccetti. Select half the marks and one endpoint of each added parallel pair. A circulation with constant ports at the selected vertices has equal bits on both parallel edges. At the other endpoint the two circuit bits are therefore equal. Conversely equal circuit bits within each ordinary visit extend uniquely by assigning the two parallel edges the bit at the selected endpoint. At the selected marks impose constant ports and at all other marks impose the circulation equation. Pinning one circuit edge to zero removes the constant assignments. Uniqueness is exactly injectivity of the selected projection and hence bijectivity. These conditions use no one-circuit assumption.

**Proposition 5.** A split suffices for a solution pair if $`r\le 4`$.

Every direct summand on a coordinate set inherits a split. In fact the projection of the direct sum is the direct sum of the projections in the factors, so each is bijective and the dimensions force even length in each factor. The shadow is the product of the shadows as well, so we may argue within one indecomposable summand.

In the shadow, there is a word zero on each prescribed shore by bijectivity. If either word has weight at most two, apply Theorem 3. Otherwise both have even weight at least four. Since each shore has size at most four, the two supports are the two shores.


## An equivalent question in arbitrary dimension

Consider the unrestricted assertion that every Lagrangian with a split has a solution pair. Theorem 7 below refutes it. The following equivalence explains the relevance of signed two-factors.

**Proposition 6.** In all dimensions together, the assertion is equivalent to asking that **every** affine translate of every Lagrangian with a split contain two elements of complementary supports.

The latter implies the former by taking the shadow. Conversely, write $`L`$ as the graph of a symplectic map $`S`$ on $`r`$ planes. Identify a functional $`h`$ on $`L`$ with its pullback to the inputs. Choose $`p`$ so that
```math
h(w)=Q(w)+Q(Sw)+\langle p,w\rangle.
```
Such a $`p`$ exists because the sum of the first two terms is linear. Add one input and one output plane and form
```math
S'(a,b,w)=\big(a+\langle p,w\rangle,\ b,\ S(w+bp)\big).
```
The two cross terms from the new plane cancel the cross terms from $`w+bp`$, so this map is symplectic.

By the unrestricted assertion, the graph of $`S'`$ has a solution pair. By a common change of basis of the two words we may take their first input entries to be $`(1,0)`$ and $`(0,1)`$. Write the remaining inputs as $`x,y`$. Then $`x,Sx`$ are full and the requirements on the other planes are
```math
[x_i,y_i]=1,\qquad [(Sx)_j,(S(y+p))_j]=1 .
```
Dependencies among these equations in $`y`$ correspond exactly to subwords $`z`$ of $`x`$ with $`Sz`$ a subword of $`Sx`$. Here a subword means replacing any set of entries by zero. In fact a selection of rows has linear part $`\langle z,y\rangle+\langle z',Sy\rangle`$, which vanishes identically exactly when $`z'=Sz`$. Its constant term on the right is $`Q(z)+Q(Sz)+\langle Sz,Sp\rangle=h(z)`$. Consistency gives vanishing on $`K_{(x,Sx)}`$. Proposition 2 now gives complementary supports in $`D_h`$. Every affine translate is such a $`D_h`$.

For a connected quartic graph the translate question has a direct interpretation. A full $`x\in L`$ is given by a spanning two-factor and its complementary two-factor, since at every vertex exactly two incident edges have bit one. A circulation with reading in $`K_x`$ has its bits constant on each of the two same-bit pairs at each vertex, so these circulations are exactly the unions of whole circuits of the two factors. Any functional $`h`$ on $`L`$ pulls back to a functional on the circulation space that vanishes on the constant vector. Extend it linearly to all edge assignments. It is parity of intersection with some even edge set $`\Sigma`$, and every such set defines a functional. Thus the translate question here asks for two complementary two-factors each of whose circuits meets $`\Sigma`$ evenly. With all edges in $`\Sigma`$ this is the usual proper four-edge-colouring problem.

## Why an orientation parity argument can fail at six marks

A colour order on the four ports of a vertex has a sign, after choosing orders of its ports and of the colours. With colours viewed as $`\mathbb F_2^2`$, this sign is also the cyclic orientation of the ordered differences used in the reading, up to the fixed choices of order. Indeed translations are even permutations, and a linear map permutes the three nonzero differences with the same sign as its permutation of all four colours.

Consider the octahedral graph $`K_{2,2,2}`$. Write the three vertex pairs as $`A_0,A_1`$, $`B_0,B_1`$, $`C_0,C_1`$. Select $`A_0,A_1,B_0`$. Both this triple and its complement induce trees, so there is a split. In detail, constant ports on the selected triple give a common bit by connectivity. The circulation on the other side after subtracting that bit is supported in a tree, hence zero. The graph can occur with six marks on one circuit. For example an Euler tour has successive letters
```math
0,5,1,0,2,1,3,2,4,3,5,4
```
with missing pairs $`03,14,25`$. To realize it by a pair of matchings, use the circuit on the twelve positions, attach the two positions of each letter to a new vertex and pair the six new vertices by three edges. Take those three edges together with the two respective alternating matchings of the circuit.

There are exactly two unordered one-factorizations of the octahedron. A perfect matching uses one edge between each pair of parts and has the form
```math
A_iB_j,\quad A_{1-i}C_k,\quad B_{1-j}C_{1-k}.
```
Four such triples factor the graph exactly when each two-coordinate projection is bijective. The third coordinate is then $`k=i+j+m`$ in $`\mathbb F_2`$ with one common $`m\in\mathbb F_2`$.

Use $`(i,j)`$ as colour names. Changing $`m`$ reverses the sign of the colour order at **every** vertex. At each $`A`$ or $`B`$ vertex it swaps the two colours on edges to the $`C`$ part. At a $`C`$ vertex it sends the old colours to the new ones by toggling $`j`$ on edges to $`A`$ and $`i`$ on edges to $`B`$. This is a four-cycle on the colours, since those two classes alternate and two steps toggle both bits.

Normalize colours by fixing the ordered four colours at any one vertex. The two factorizations now have identical signs everywhere, because the normalization changes their relative permutation by an odd one. Every restriction depending only on these signs therefore admits an even number of normalized colourings. The same holds if just one edge is pinned, by summing over the possible orders at one of its ends. Thus a count modulo two using only such orientation restrictions cannot detect every successful split. The octahedron itself is colourable, and this obstruction does not decide the general split question.

## The split test fails at length ten in general

**Theorem 7.** There is an indecomposable Lagrangian of length ten with a split and no solution pair. Thus Proposition 5 has the largest possible universal range by length. The example does not come from a quartic graph.

Use the graph with vertices $`0,\ldots,9`$ encoded by the graph6 string `I??~arhfw`. This is record 3020, counted from one, at <https://www.codetables.de/larsed/vncorbits/vncorbits10.g6>. Here is an explicit description and a proof independent of the search.

The vertices $`0,1,2,3,4`$ are independent. Their respective neighbourhoods are
```math
\{6,8,9\},\quad\{6,7,8\},\quad\{5,6,8\},\quad
\{5,6,7,9\},\quad\{5,7,8,9\}.
```
Within the last five vertices the edges are $`59,69,78,79,89`$. The graph is connected. Its crossing matrix is nonsingular. Indeed a kernel vector on the last five vertices has equal entries at $`5,7,9`$ by the first three rows. The last two rows then force the entries at $`6,8`$ to be that same bit. The first row forces zero.

A solution pair in graph coordinates would give labels $`\ell_i\in\mathbb F_2^2`$ by taking the first bits of the two words at each coordinate. The determinant equations are exactly
```math
\left[\ell_i,\sum_{j\sim i}\ell_j\right]=1
```
at every vertex. In particular all labels are nonzero and no neighbourhood sum vanishes. Write
```math
a=\ell_5,\quad b=\ell_7,\quad c=\ell_9,\quad p=\ell_6,\quad q=\ell_8,\quad P=a+b+c .
```
If $`p\ne q`$, then $`a,b,c`$ must all avoid $`p+q`$ by the equations at $`0,1,2`$. Each therefore belongs to $`\{p,q\}`$, as does their sum $`P`$. But the two neighbourhood sums at $`3,4`$ are $`P+p,P+q`$, a contradiction.

Now $`p=q=v`$. Write $`w=P+v\ne0`$ and $`R=\ell_3+\ell_4`$. Both $`\ell_3`$ and $`\ell_4`$ pair to one with $`w`$, so $`R\in\{0,w\}`$. The equations at $`2,1,0`$ give
```math
[\ell_2,a]=[\ell_1,b]=[\ell_0,c]=1 .
```
Cancel these contributions in the equations at $`5,7,9`$, respectively, to get
```math
[a,R+c]=[b,R+c+v]=[c,R+a+b]=0 .
```
When $`R=0`$ the first and third equations force $`a=c`$ and $`b=c`$. The second then gives $`v=c`$, contradicting $`w\ne0`$. When $`R=w`$ the third gives $`[c,c+v]=0`$, so $`c=v`$. The second now forces $`b=w`$, contradicting $`w=a+b+c+v`$ since $`a\ne0`$.

To check the scope, in a connected quartic graph order the edges along an Euler tour. The first reading bit $`z_i`$ is the change of edge bit across the first visit to $`i`$, equal to the change across the second visit by circulation. The second reading bit can be taken as the difference between the bit before the first visit and the bit after the second. It sums exactly the marks $`z_j`$ of vertices whose two visits alternate with those of $`i`$. Conversely free choices of all $`z_i`$ and one initial bit give a circulation. Thus the graph obtained by alternating visits in a double occurrence word, a circle graph, represents this Lagrangian.

Any two graph representations are related by local complementations and relabelling, by Danielsen and Parker, Theorem 12 at <https://arxiv.org/pdf/math/0504522#page=8>. The local invertible binary maps here are precisely the permutations of the three nonzero symbols in their equivalence relation. Local complementation toggles adjacency within a neighbourhood, and is realized on a double occurrence word by reversing the segment between the two copies of the chosen letter. Hence every graph representation in the quartic case is a circle graph.

In our example vertex $`9`$ is adjacent to the five vertices $`0,6,3,7,8`$ inducing a cycle in that order. This is impossible for a circle graph. The neighbours of a chord each have one end on each of its two sides. In the two linear orders of endpoints read around the circle, two such chords meet precisely when their orders agree. Orienting these pairs by the first order gives a transitive orientation. On an induced five-cycle there could then be no directed path of length two, forcing alternating sources and sinks around an odd cycle.

Thus the counterexample rules out the unrestricted linear assertion. It leaves open the split question **for quartic graphs**.

## Finite checks on graph representatives

The checker at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/berge-fulkerson/check_quartic.cpp> takes connected graph6 representatives from the catalogues at <https://www.codetables.de/larsed/vncorbits/> and <https://www.codetables.de/larsed/circle/>. In each group of three columns the middle column counts inputs with no solution pair. The last counts those among them that admit a split. Each record count is followed by the input URL.

| Order | All records | No pair | Split, no pair | Circle records | No pair | Split, no pair |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 <https://www.codetables.de/larsed/vncorbits/vncorbits2.g6> | 0 | 0 | 1 <https://www.codetables.de/larsed/circle/circle2.g6> | 0 | 0 |
| 4 | 2 <https://www.codetables.de/larsed/vncorbits/vncorbits4.g6> | 0 | 0 | 2 <https://www.codetables.de/larsed/circle/circle4.g6> | 0 | 0 |
| 6 | 11 <https://www.codetables.de/larsed/vncorbits/vncorbits6.g6> | 0 | 0 | 10 <https://www.codetables.de/larsed/circle/circle6.g6> | 0 | 0 |
| 8 | 101 <https://www.codetables.de/larsed/vncorbits/vncorbits8.g6> | 1 | 0 | 81 <https://www.codetables.de/larsed/circle/circle8.g6> | 0 | 0 |
| 10 | 3,132 <https://www.codetables.de/larsed/vncorbits/vncorbits10.g6> | 18 | 1 | 1,403 <https://www.codetables.de/larsed/circle/circle10.g6> | 1 | 0 |
| 12 | 1,274,068 <https://www.codetables.de/larsed/vncorbits/vncorbits12.g6.gz> | 420 | 5 | 55,554 <https://www.codetables.de/larsed/circle/circle12.g6> | 4 | 0 |

The general list has one obstruction at order ten, record 3020, which is the example in Theorem 7. In the circle files no input with a split failed the test. These are counts on the files as supplied. The circle catalogue page gives 55,553 at order twelve. The linked file has **55,554 distinct record strings**, the last one `KGC__CGOWNon` without a terminal newline. Its SHA-256 digest is `9bfc0059ac61a58185a0e6b7a541e2cb357e6d9d01065d95a9caa3f6ab5c9b03`. We included that last record. Distinct strings need not represent different orbits. The run does not establish completeness of either catalogue.

Compile the checker as C++20. With no argument it checks Theorem 7 by both the determinant equations and the three-label formulation, testing all $`3^{10}`$ labelings in the latter. The numbers of labelings with $`0,2,4,6,8,10`$ failed positions respectively are $`0,5796,24408,23676,5064,105`$. For the table, pass `--all` or `--circle` with the chosen files concatenated on standard input in increasing order, decompressing the general order-twelve file with `gzip -dc`. Each record is one line.

For each input the program tries the first bit vector $`x`$ of a solution pair. For fixed $`x`$ the conditions
```math
x_i(Ay)_i + y_i(Ax)_i=1
```
are linear in $`y`$. The checker eliminates over the binary field and verifies each returned solution. It compares this decision with direct pair enumeration through order eight. Only if there is no pair need it try the balanced cuts. For each cut it tests the crossing block for singularity by checking all nonempty subset sums of rows. Both the split property and the existence of a solution pair are unchanged by local invertible coordinate maps, since those preserve bijectivity of projections and the alternating product. This justifies testing representatives. The written proof of Theorem 7 uses no catalogue completeness assumption.
