# Reducing ternary boundaries by rooted gain colorings

A connected region $`H`$ has a replacement keeping at most $`\lfloor\log_2 m\rfloor`$ edges from any specified spanning tree, where $`m`$ is the number of rooted proper colorings for specified edge gains. Every three-flow on the replacement lifts to an actual three-flow on the original graph. The exterior may attach at any vertices of $`H`$.

Orient the edges of $`H`$ for reference and fix gains $`g_e\in\mathbb F_3`$. A rooted proper gain coloring $`c`$ vanishes at a fixed root and satisfies $`c(u)-c(v)\ne g_e`$ on every arc $`e=uv`$. Write $`C`$ for the coloring set and assume $`m=|C|>0`$. All nonzero gains admit the constant coloring. Zero gains give ordinary proper colorings.

## A forest of retained edges

Let $`\partial x`$ denote outgoing minus incoming current. In $`\mathbb F_4`$ take $`\omega^2+\omega+1=0`$. For every balanced vertex demand $`b`$,

```math
 \sum_{x_e\ne0,\ \partial x=b}\omega^{\sum_e g_ex_e}
       =\sum_{c\in C}\omega^{\sum_v b_v c(v)}.                    \tag{1}
```

Insert the character sum for $`\partial x=b`$ over all vertex functions vanishing at the root. The normalizing factor $`3^{|V(H)|-1}`$ is one in characteristic two. The two contributions at $`e`$ cancel when $`g_e=c(u)-c(v)`$ and sum to $`\omega+\omega^2=1`$ otherwise. A nonzero right side certifies a physical solution. At zero gains it gives the parity of their number. Tarsi proved the ordinary mod-four relation between three-colorings and three-flows. [Tarsi, Theorem 1.3](https://www.numdam.org/articles/10.5802/aif.1707/).

Choose any spanning tree $`T`$. The signs $`c(u)-c(v)-g_e`$ on $`T`$ determine the rooted coloring. Choose an inclusion-minimal $`F\subseteq T`$ on which some sign pattern has odd multiplicity in $`C`$. Such a set exists by injectivity on the whole tree. Summing the multiplicities of two patterns differing at one edge gives an even multiplicity on a proper subset. Therefore **all $`2^{|F|}`$ patterns occur an odd number of times**, and $`|F|\le\lfloor\log_2 m\rfloor`$. The empty set works when $`m`$ is odd. For arbitrary independent unit signs $`\varepsilon`$ on $`F`$, extended by zero elsewhere, it follows that

```math
 \sum_{c\in C}\omega^{\langle\partial\varepsilon,c\rangle}
       =\omega^{\sum_{e\in F}\varepsilon_e g_e}
          \prod_{e\in F}(\omega^{\varepsilon_e}+\omega^{-\varepsilon_e})
       =\omega^{\sum_{e\in F}\varepsilon_e g_e}\ne0.             \tag{2}
```

## The physical replacement

Choose $`c_0\in C`$. Identify two vertices if $`c-c_0`$ takes equal values there for every $`c\in C`$. Equivalently their color difference is constant over the whole coloring set. If $`r`$ is the dimension spanned by the functions $`c-c_0`$, there are at most $`3^r`$ classes. Changing a balanced demand while preserving its sum on each class multiplies the right side of (1) by a nonzero phase, because the change has the same pairing with every coloring.

Keep the entire exterior, identify its sockets according to the classes, and replace all edges of $`H`$ by the images of $`F`$. Discard unused isolated vertices. Loops may be restored with either current, since both ends have the same class. In a three-flow of the replacement, the ordinary demand induced by the exterior on the old vertices has the same class sums as the divergence of the currents on $`F`$. Equations (1) and (2) give a physical orientation on $`H`$. Any number of disjoint regions can be replaced simultaneously, using a single flow on their common exterior.

One may turn $`F`$ into a matching before coalescing the classes. Pair its incident edges at each vertex, leaving one unpaired if its degree is odd. The resulting paths partition the forest. Join the two ends of each path by a wire. Any current on a wire expands along its path with zero internal divergence. If the exterior degree parity at every retained class equals the parity of its number of matching ends, the reduced graph is Eulerian, assuming any vertices outside the regions also have even degree. It then supplies a three-flow for any wiring with those degrees.

In a globally vertex-minimum four-edge-connected counterexample, any such reduction of smaller order with at least two remaining vertices must have a cut of width at most three. With a single region that cut must split its classes, because any cut keeping the region together lifts to the original graph. A reduced graph consisting of at most one site and loops always supplies a flow.

## Two profiles and three-site replacements

If $`C=\{c_0,c_1\}`$, set $`h=c_1-c_0`$. Equation (1) gives a physical orientation for **every** balanced demand $`b`$ with $`\langle b,h\rangle\ne0`$. Only the three values of $`h`$ distinguish sites. A single wire between any two different labels suffices for the lift, even if its ends were nonadjacent.

In a minimum, suppose this region has order greater than three and all three labels occur. Delete its edges and coalesce the sites of each label. Let $`k_i`$ be the least width of an exterior cut separating label $`i`$ from the other two. If all $`k_i\ge3`$ and $`k_j\ge4`$ for some $`j`$, join the two labels other than $`j`$. Now every cut separating the labels has width at least four. Cuts keeping them together retain four-edge connectivity. The smaller graph supplies the original flow, a contradiction. Thus some $`k_i\le2`$ or all three $`k_i\le3`$. This extends the [three-site reduction for spanning triangle-trees](EXACT-TERNARY-BOUNDARIES-ON-A-SPANNING-TRIANGLE-TREE.md#a-three-vertex-replacement-using-only-exterior-cuts).

An ordinary uniquely three-colorable region has just the two rooted proper colorings $`c,-c`$. Its missed demands have zero $`c`$ moment. At zero demand the number of flow pairs is odd by Tarsi's theorem. Adding one edge between different colors makes every balanced demand attainable by trying its two directions. The same two moments arise by reversing a directed circuit of a contracted exterior returning to different colors. In a global minimum, every unused internal edge of an ordinary uniquely three-colorable subgraph must consequently join sites of the same color. The [Euler-tour transfer theorem](SIMULTANEOUS-TERNARY-TRANSFERS-ON-ONE-EULER-TOUR.md) gives a direct use for arbitrary networks of two-profile regions.

## What every strongly connected orientation of a failure contains

Fix a strong orientation $`D`$ of a graph without a three-flow and put gain $`-1`$ on each arc. The rooted gain colorings are exactly the potentials with arc differences in $`\{0,1\}`$. Their number is even by (1) at zero demand. Choose a nonconstant one with inclusion-minimal support of its differences. Contract the connected components of its zero edges. The physical quotient $`Q`$ retains the arc directions and all its arcs have difference one in the descended coloring $`c`$. Strong connectivity ensures that all three colors occur.

The quotient is **uniquely three-colorable**. For any rooted proper coloring $`a`$ of $`Q`$, the arc differences of $`a-c`$ are zero or one. Its lifted support must be empty or the entire chosen support. In the full case every difference is one. Connectedness therefore leaves just the rooted proper colorings $`c,-c`$. Each pair of colors induces a connected bipartite graph, since interchanging that pair on one component would give another coloring. If $`D`$ is two-arc-strong, each quotient site has at least two edges to each alternative color, in their cyclic directions. Every four-edge-connected graph has a two-arc-strong orientation by Nash-Williams' orientation theorem.

For **each retained edge** $`e`$, reverse it in a two-arc-strong $`D`$. The new orientation stays strong and admits a potential splitting an old contracted part. Translating by the fixed coloring turns potentials constant on the old parts into rooted proper colorings of $`Q-e`$ that avoid one specified nonzero difference on $`e`$. Exactly one of the two old proper colorings has the other nonzero difference. Colorings with equal ends of $`e`$ come in pairs under negation, since other edges remain and rule out the constant coloring. The number constant on the old parts is thus odd. On the original graph the total remains even, giving a potential which splits a part.

The least quotient at one fixed orientation can have unbounded order, even for simple quintic graphs with no nontrivial cut below six. For multiples $`n\ge18`$ of six join cyclic sites at distances one and two, then match each even $`i`$ to $`i+7`$ modulo $`n`$. The triangles force the coloring by residues modulo three. Orient by its cyclic differences. The cycle square is four-edge-connected and Eulerian in this orientation, hence two-arc-strong. For a cut with at least two sites in each shore, two changes along the ordinary cycle give four more distance-two crossings. Four changes give at least two additional crossings unless a shore is a parity class, when there are $`n`$ changes. The matching raises singleton widths to five. The only nonconstant admissible support in this orientation is the entire edge set. The graph has a three-flow, and an extra different-color matching edge on the square already gives all balanced demands. Hence a bound at fixed orientation does not follow from the native connectivity and short-cut conditions.

[Exact replay of the character identities, reductions and Euler-tour transfers](verify_gain_forests_and_euler_transfers.py).
