# The matching lattice after one edge deletion and the twenty-second edge

A smallest cubic five-flow counterexample would satisfy all three assertions below.

* Every pair of disjoint edges extends to a perfect matching, and deleting **any** one edge and bicontracting its two degree-two endpoints gives a simple non-Petersen brick.
* Fix an edge $`e`$. For every marked set $`P`$ containing an edge other than $`e`$, some perfect matching avoiding $`e`$ has $`M\cap P`$ unequal to every physical cut.
* Any **twenty-two prescribed edges** can all be kept nonzero in one partial integer four-flow, whose zeros are a forest on the factor quotient.

The first two assertions hold more generally for a simple cyclically six-edge-connected cubic graph of girth at least nine and oddness at least six. The established hypotheses for a smallest counterexample give this range. [The girth and cyclic-connectivity bounds](EVERY-MINIMUM-HAS-A-PUNCTURED-SPACE-OF-MATCHING-DIVERGENCES.md). [Mazzuoccolo and Steffen on oddness four](https://arxiv.org/abs/1412.5398).

## Deleting edges in a minimum

Any physical cut of width at most five has a forest bank, by cyclic connectivity. A nonempty cubic forest bank with $`s`$ sites and $`c`$ components has width $`s+2c`$. In particular some bank of a cut of width three, four or five has at most one, two or three sites, respectively.

For the two-edge assertion suppose two disjoint edges do not extend. Delete their four endpoints. By Tutte's theorem a further set $`S`$ leaves at least $`|S|+2`$ odd components, using parity. Write $`A`$ for the four endpoints together with $`S`$. Each component has boundary at least three, and the available boundary is at most $`3|S|+8`$ since two edges are internal to $`A`$. Thus there are precisely $`|S|+2`$ odd components, no even components, and at most one odd component has boundary five. Every such component is a single site or a three-site tree because its complement already contains $`A`$. If all are singletons there are exactly three edges within $`A`$. If one is a three-site tree there are exactly two edges in $`A`$ and two edges in the tree. Coloring $`A`$ against its complement consequently leaves at most four monochromatic edges. Each odd factor circuit must contain one, contradicting oddness at least six.

Next delete $`e=uv`$. Bicontract $`u`$ by identifying it with its two surviving neighbors and do the same at $`v`$. Call the resulting graph $`K`$ and the contracted sites $`X,Y`$. The two triples are disjoint by girth. The special sites have degree four, all others degree three. Every quotient cycle expands to one in the deleted graph using at most four extra edges, including cycles of length one or two if present. Thus $`K`$ is simple and its girth is at least five. Every cut lifts with the same width unless it separates $`X,Y`$, when its width increases by one. In particular $`K`$ is three-edge-connected. A separating cut of width at most two would lift to width at most three with at least a full triple on each bank, and a nonseparating cut of that width was already impossible in the physical graph.

For an odd bank of $`K`$ separating $`X,Y`$, the width is even by the degree sum. Consequently every odd bank of width at most five lifts to a physical cut of width at most five. Suppose $`K-p-q`$ lacks a perfect matching for some distinct sites $`p,q`$. By Tutte's theorem there is a set $`A\supseteq\{p,q\}`$ such that at least $`|A|`$ odd components remain in $`K-A`$. Write $`j=|A\cap\{X,Y\}|`$. The boundary of $`A`$ is $`3|A|+j-2|E(A)|`$, leaving at most two units beyond the minimum three per odd component. Hence there are no even components, exactly $`|A|`$ odd components, and each has width at most five. The complementary bank cannot have at most three original sites: this would require $`|A|=2`$ and another component consisting of a single site adjacent only to $`p,q`$, impossible in a simple graph of minimum degree three. Therefore every odd component has at most three sites. A three-site component is a tree and costs at least five boundary edges. There is at most one. Further $`|E(A)|\le1`$. Coloring $`A`$ against its complement leaves at most three monochromatic edges. Expand the class of each special site to its two outer vertices and give its deleted center the opposite color. Restoring $`e`$ adds at most one monochromatic edge, again contradicting oddness at least six. This proves bicriticality of $`K`$.

A cut vertex would separate two components each needing at least three of its at most four incidences. A two-vertex separator $`p,q`$ leaves only even components by bicriticality, one of width at most four. Such a bank separating $`X,Y`$ has odd width, hence at most three, so in all cases it lifts to physical width at most four. Its complementary bank contains the two separator sites and another nonempty component. The small bank must therefore be the component itself and consist of two adjacent sites. Each must meet both $`p,q`$ by simplicity and minimum degree, giving a four-cycle. Thus $`K`$ is three-connected. A three-connected bicritical graph is a brick, and this simple graph with two degree-four sites is distinct from Petersen. In standard brick terminology every physical edge has a simple brick as its deletion retract. [Norine and Thomas, Generating bricks](https://thomas.math.gatech.edu/PAP/brick.pdf#page=3). [Kothari, de Carvalho, Lucchesi and Little on cubic bricks](https://arxiv.org/abs/1803.08713).

## Cut parity on every one-edge matching face

Let $`Z(G)`$ denote the binary cycle space. The binary differences of perfect matchings avoiding $`e`$ span exactly

```math
             U_e=\{x\in Z(G): |x|\equiv0\pmod2,\ x_e=0\}.
```

Indeed every integral vector of constant vertex sum on $`G-e`$ is an integral combination of perfect matchings there. Restriction to the edges of $`K`$ preserves the constant sum because on a triple the total of the outer incidences equals twice the common sum minus the sum on both edges at the center. This restriction is injective on vectors of a given common sum, since the missing entry at either outer vertex is determined by its remaining incidences. Each perfect matching of $`K`$ lifts uniquely to one of $`G-e`$. Apply Lovász's matching lattice theorem in $`K`$ and lift the combination. An even-cardinality even subgraph of $`G-e`$ lifts integrally to vertex sum zero by alternating signed values on an Euler tour after joining components with doubled paths in this connected graph. The result is therefore a combination of matching differences. Conversely every difference has the stated properties. [Matching lattice and the signed Euler-tour lift](PROTECTING-TWENTY-ONE-EDGES-BY-THE-PERFECT-MATCHING-LATTICE.md).

Suppose $`M\cap P`$ is a physical cut for every perfect matching avoiding $`e`$. On the physical cycle space define the symmetric binary form

```math
                B(x,y)=\sum_{f\in P}x_f y_f .
```

The form vanishes on $`U_e\times Z(G)`$ because every cut is orthogonal to every cycle. It thus factors through the two coordinates $`(|x|\bmod2,x_e)`$ in both arguments. These coordinates range over the binary plane. An odd factor circuit missing $`e`$ gives $`(1,0)`$. For an avoiding matching $`M_0`$, its factor $`F=E(G)\setminus M_0`$ gives $`(0,1)`$ since its size is the even order of $`G`$. Write the matrix as $`\bigl(\begin{smallmatrix}a&b\\ b&c\end{smallmatrix}\bigr)`$. Two disjoint odd factor circuits missing $`e`$ have coordinate $`(1,0)`$ and dot product zero on any marks, so $`a=0`$. Moreover $`B(F,x)=B(x,x)`$ because $`M_0\cap P`$ is a cut. Applying this to $`(1,0)`$ gives $`b=a=0`$. It follows that $`B(x,y)=c x_e y_e`$.

For any physical edge $`f`$, three-edge-connectivity gives two circuits meeting exactly in $`f`$, by taking edge-disjoint alternative paths between its ends. Evaluating the form on them gives $`1_{f\in P}=c1_{f=e}`$. The only marked sets whose trace is a cut for all avoiding matchings are thus the empty set and the singleton $`\{e\}`$.

## Small excess in an integer-weight matching objective

For any integral edge weights $`w_f`$ put $`\mu=\min_M w(M)`$ and $`r=\sum_f w_f-3\mu`$, where the minimum ranges over perfect matchings. In a bridgeless cubic graph the uniform perfect matching marginals give $`r\ge0`$. There are nonnegative integers $`s_f,b_S`$ for edges and odd banks such that, for every perfect matching,

```math
 w(M)-\mu=\sum_{f\in M}s_f+
    \sum_S b_S\frac{|M\cap\delta S|-1}{2},
 \qquad
 \sum_f s_f+\sum_S b_S\frac{|\delta S|-3}{2}=r .
```

To derive the first identity, maximize the ordinary matching weight $`L-w_f`$ for an integer $`L>2\sum_f|w_f|`$. Every optimum is perfect by its cardinality advantage. The Cunningham–Marsh theorem gives nonnegative integer vertex and odd-set prices for the matching polytope with constraints $`x(\delta v)\le1`$ and $`x(E(S))\le(|S|-1)/2`$. Let $`s_f`$ be each edge's integral dual slack and $`b_S`$ the odd-set price. On perfect matchings the vertex inequalities are equalities, and the slack on bank $`S`$ is precisely $`(|M\cap\delta S|-1)/2`$. Strong duality gives the identity. Averaging at edge marginals $`1/3`$ gives the budget formula. [Cunningham–Marsh total dual integrality, Goemans' lecture notes](https://math.mit.edu/~goemans/18438F09/lec7.pdf).

Every priced cut with a bipartite bank can be replaced by edge indicators using **exactly the same budget**. A minimizing matching uses just one boundary edge there, hence the bipartition can be arranged with one more site on the side containing its exposed vertex. Componentwise, the other components have equal color classes. In any perfect matching, the number of matched boundary edges incident to the smaller color class equals $`(|M\cap\delta S|-1)/2`$. All internal matching edges use exactly one smaller-color site. The total number of boundary edges incident to that color class is $`(|\delta S|-3)/2`$, by summing cubic degrees on both color classes. Multiply those unit edge prices by $`b_S`$. Thus only odd cuts of width at most $`2r+3`$ with an odd cycle on **both** banks can retain positive blossom costs. In particular, if no such cut exists, the entire objective excess is the number of matched edges from a multiset of size $`r`$, with multiplicity.

## The extra protected edge

Fix a set $`P`$ of twenty-two edges in a smallest counterexample and minimize $`|M\cap P|`$. Its mean at the uniform marginals is $`22/3`$. If the minimum is at most six, the minimizing matching already works. Every odd cut in its factor quotient has at least seven edges, so none is contained in $`M\cap P`$. Otherwise $`\mu=7`$, and the budget of the indicator weights is one. Width-three cuts are trivial and width-five cuts have a forest bank. The integer-weight theorem therefore supplies a single physical edge $`e`$ for which

```math
                   |M\cap P|=7+1_{e\in M}
                        \qquad\text{for every perfect matching }M.
```

Among the matchings avoiding this particular edge, some $`M\cap P`$ is not a physical cut, by the bilinear-form argument. Its seven edges cannot contain an entire odd cut of the factor quotient, since any such cut would have to equal it and would lift to a physical cut. There is consequently a parity-join forest avoiding $`P`$, giving a partial integer four-flow nonzero on all twenty-two edges. The same proof protects $`3q+1`$ prescribed edges if $`q`$ is the minimum odd cut size over the factor quotients and is finite. A factor quotient with no odd cut directly gives a nowhere-zero four-flow. [The parity-join construction](DIRECTED-TURN-COVERAGE-AND-ODD-CUTS-OF-THE-FACTOR-CIRCUITS.md).

It follows from the local orientation criterion that every bond family blocking **all** these rows and their completions must have at least twenty-three physical edges of excessive upper load. The argument still leaves open the choice of a row admitting simultaneous completion on every bond. [Local loads for full five-flow completion](ORIENTING-THE-ZEROS-OF-A-PARTIAL-FOUR-FLOW-ACROSS-ALL-BONDS.md). [Exact checks of the lattice reduction and its cut test](verify_one_edge_matching_face.py).
