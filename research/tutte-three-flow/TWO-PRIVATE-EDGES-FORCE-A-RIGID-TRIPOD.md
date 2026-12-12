# Two private edges force a rigid three-terminal tensor

Let $`uv,vw`$ be edges at three distinct vertices of a finite loopless graph. Suppose each has a ternary circulation with just that edge zero. Choose any such witnesses. After deleting the two marks they determine two edge colors. Open both colors at $`T=\{u,v,w\}`$ and allow arbitrary nowhere-zero currents in each color, conserving at every other vertex. Either these choices produce a nowhere-zero three-flow on the original graph or their full three-terminal tensors, up to positive integer factors, are precisely a cubic star and an edge from $`u`$ to $`w`$. A further decomposition locates both tensors in connected physical pieces. The star piece always has circular flow index exactly three after identifying its three terminals.

This applies at every two-edge path of a hypothetical minimum counterexample, for every choice of its two private witnesses. The [descent and private witnesses](LAYER-REPAIR-BY-PHYSICAL-MINORITY-SWITCHES.md) give a simple quintic minimum starting from any counterexample. The argument below uses neither degrees nor edge connectivity once the witnesses are given. The [two-support block theorem](SWITCHING-TWO-PUNCTURE-FLOWS-ON-THEIR-COMMON-EDGES.md#two-private-zeros-force-two-rigid-physical-blocks) tests each color with both marked edges installed. Here the marks are separate, and every balanced divergence on the three physical vertices is tested.

## Four boundary directions

Fix reference edge directions. Let $`d_e,d_g`$ be the divergence columns of unit currents on $`e=uv,g=vw`$. These form a basis of the plane $`D=\{z\in\mathbb F_3^T:\sum z=0\}`$. Write $`f`$ for the circulation with sole zero at $`e`$ and $`h`$ for that with sole zero at $`g`$. Away from the marks put the edges with $`h=f`$ into $`A`$ and those with $`h=-f`$ into $`B`$. The two restrictions of $`f`$ conserve off $`T`$ by taking its half-sum and half-difference with $`h`$. Their divergences $`a,b\in D`$ satisfy

```math
     2a=-f_g d_g-h_e d_e,\qquad 2b=-f_g d_g+h_e d_e.                \tag{RTT1}
```

The four vectors $`d_e,d_g,a,b`$ represent the four distinct lines in $`D`$. For any edge piece $`P`$ let $`n_P(z)`$ count its unit ternary currents with divergence $`z`$ on $`T`$ and zero elsewhere. Its support is symmetric by reversal. Each marked edge has the two traces from its own line. In a ternary plane, the signed sums of nonzero vectors in two distinct lines are exactly the four nonzero vectors on the other two lines. In particular the possible marked-edge sums are $`\{\pm a,\pm b\}`$.

Fix a trial trace $`x`$ of $`A`$. We can choose $`\pm b`$ in $`B`$ and both mark currents to cancel it unless $`x=\pm a`$. Indeed $`0`$ and $`\pm b`$ can be supplemented to $`\pm b`$. A vector on either marked direction can be supplemented to $`\pm a`$ by the signed-sum observation. Conversely the sums $`\pm a\pm b`$ lie on the two marked directions, so cannot cancel a marked-edge sum. The same argument interchanges $`A,B`$. Consequently failure of this independent gluing is equivalent to

```math
  \mathrm{supp}\, n_A=\{a,-a\},\qquad
  \mathrm{supp}\, n_B=\{b,-b\}.                                  \tag{RTT2}
```

Of the two directions in (RTT2), one is $`\pm(1,0,-1)`$ in the order $`u,v,w`$ and the other is $`\pm(1,1,1)`$. Reversal gives equal multiplicities on each pair. An ordinary edge $`uw`$ realizes the first tensor with multiplicity one, and a cubic star with leaves $`u,v,w`$ realizes the second with multiplicity one. Thus replacing the two colored networks by those two graphs multiplies all boundary counts by a common positive factor in the reverse replacement, for every exterior attached at $`T`$. With both original marks present the replacement is $`K_4`$. This identity concerns the network in which different colors conserve separately off $`T`$; the physical graph permits an additional exchange of divergence at any ordinary vertex meeting both colors.

## The connected pieces carrying the two tensors

In either color separate its edges at the three terminal vertices. Take the connected components off $`T`$ with their incident terminal edges, and treat each edge between terminals as its own piece. The current choices on these pieces are independent. If (RTT2) holds for a color with direction $`a`$, exactly one of its pieces has support $`\{a,-a\}`$, and every other piece has support $`\{0\}`$.

Indeed, start with a tuple realizing $`a`$. Reversing any one piece of trace $`x`$ gives total $`a-2x`$, hence $`x=0`$ or $`x=a`$. If two pieces had nonzero trace, reversing both would give total zero. Thus there is exactly one. Varying its current forces its entire support to be $`\{a,-a\}`$. If a different piece could produce $`y\ne0`$, both $`y+a`$ and $`y-a`$ would have to be in $`\{a,-a\}`$, impossible since this two-point set has no nonzero translation stabilizer. This argument applies to every decomposition allowing independent currents, including a further split whenever conservation already holds separately.

In the equal-charge piece, all three terminals meet the same connected interior. Choose one attachment at each and a minimal subtree connecting those three terminal leaves. This gives a subdivision of a star with an interior branch vertex. In the transfer piece choose an interior $`u`$–$`w`$ path, or its single terminal edge. The two colors are disjoint away from the three sites in the graph obtained by splitting ordinary vertices by color. In that graph these paths with the marks form a subdivision of $`K_4`$ rooted at $`u,v,w`$, with $`uv,vw`$ as unsubdivided edges. Returning to the physical graph gives a weak immersion: the six paths stay edge-disjoint, though the transfer path can meet the physical vertex used as the fourth branch. This gives an actual rooted substructure even if the orders of the two rigid pieces are unbounded.

## An affine-span test for an arbitrary terminal set

For any graph piece $`P`$ with terminal set $`T`$, identify all its terminals to form $`\widehat P`$, keeping loops. Let $`D_P`$ consist of terminal vectors with sum zero separately on each connected component of $`P`$. It is the image of the whole ternary cycle space of $`\widehat P`$ under taking divergences at the separated terminals. This follows by routing each terminal difference along a path in its old component. If $`\widehat P`$ admits a circular flow of index strictly below three, the affine span of the actual nowhere-zero terminal traces equals $`D_P`$.

To see this, orient a strict real circulation in $`(1,2)`$ and choose an integral circulation in the closed box $`[1,2]`$ by network integrality. At each edge direct a unit residual step up from one or down from two. The difference from the integral to the strict point is a circulation positive on every residual arc. Every such arc is on a directed circuit. The signed unit vectors of simple directed circuits generate the full integral cycle lattice: add a sufficiently large positive integral circulation formed by summing circuits through all arcs, then decompose both nonnegative circulations into directed circuits. The integral cycle lattice reduces onto the ternary cycle space, by any spanning forest. Each individual unit residual circuit changes the chosen integral circulation to another one in the box, hence its boundary difference lies among differences of actual traces. These differences span $`D_P`$, proving the assertion.

In particular, in the equal-charge piece the full linear boundary space has dimension two by physical connectivity, while its actual traces span only a line. Its terminal identification has a three-flow given by the old trace, and the strict alternative just proved is impossible. Its circular index is exactly three. More generally the transfer piece has the same conclusion if it touches all three terminals. A zero-response piece touching at least two terminals also has index exactly three when they are identified. At any of these pieces a strict circular flow on its identification instead supplies an actual repair of the original graph. The star and edge of $`K_4`$ attain the two required signatures, so a general repair must exploit additional physical structure, such as exchange between colors at ordinary vertices.

## Testing every physical exchange on an arbitrary forest

There is an exact count allowing the two colors to exchange divergence at **all** ordinary vertices. Let $`F`$ be any forest of $`k\ge1`$ edges, and partition its complement arbitrarily into $`A,B`$. Let $`W`$ be the span of the divergence columns of $`F`$ inside the balanced ternary vertex space. Those columns are a basis of $`W`$. Choose an origin in each coset of $`W`$ and use the forest basis for coordinates there. In coset $`c`$ define $`p_c(x),q_c(x)`$ to count unit assignments on $`A`$ and on the negative of $`B`$ with that actual physical divergence, for $`x\in\mathbb F_3^k`$. Reversal makes the second convention equivalent to counting currents on $`B`$ itself.

Two assignments extend together precisely when their divergences are in the same coset and the resulting words differ at **every** coordinate. The forest then has a unique assignment, the nonzero coordinatewise difference with the appropriate sign. Write $`T_k`$ for the Markov operator that independently replaces every coordinate by a uniformly chosen different value. With uniform probability in the inner product, the number of full physical flows is therefore

```math
                  3^k2^k\sum_c \langle p_c,T_k q_c\rangle .           \tag{RTT3}
```

Each summand is nonnegative. For two adjacent private marks the zero coset is exactly the independent problem (RTT1–2): it means each color conserves off the three terminals. Every other shared coset records an actual exchange at the ordinary vertices. For two disjoint marks it also records the total imbalance on each pair of marked endpoints.

Here is a quantitative support test uniform in $`k`$. In any shared coset put $`X=\mathrm{supp}\,p_c`$, $`Y=\mathrm{supp}\,q_c`$. If the coset gives no flow, then

```math
             |X|\,|Y|\le 3^{2k-2}.                                   \tag{RTT4}
```

Equality forces $`X=Y=\{x:x_i=t\}`$ for a single coordinate and value. For the actual multiplicities, a positive contribution follows whenever $`\sqrt{\mathrm{Var}(p_c)\mathrm{Var}(q_c)}<2\bar p_c\bar q_c`$. All moments are over the same uniform ternary grid, including its zero entries. These tests follow from the spectral estimate for cross-intersecting words, applied here to physical divergence counts. [Tokushige, *Cross t-intersecting integer sequences from weighted Erdős–Ko–Rado*](https://doi.org/10.1017/S0963548313000138). [Alon, Dinur, Friedgut and Sudakov, *Graph Products, Fourier Analysis and Spectral Techniques*](https://web.math.princeton.edu/~nalon/PDFS/adfs8.pdf).

Indeed the one-coordinate operator fixes constants and multiplies the mean-zero functions by $`-1/2`$. Its tensor product has eigenvalue $`(-1/2)^j`$ on products with $`j`$ mean-zero factors. Subtracting the means and applying Cauchy–Schwarz proves the multiplicity test. For indicator functions of densities $`s,t`$ it gives $`4st\le(1-s)(1-t)\le(1-\sqrt{st})^2`$, which proves (RTT4). Equality requires $`s=t=1/3`$. The centered indicators must lie in the eigenspace with $`j=1`$, and coincide by equality in Cauchy–Schwarz there. A Boolean function which is a constant plus a sum of real one-coordinate functions can depend on at most one coordinate: any nonconstant coordinate term has oscillation at least one by fixing all other coordinates, and the oscillations of independent coordinates add. This proves the equality assertion.

At $`k=2`$ the failing fibers have an exact description. If one support is a singleton, the other lies in its row and column union. If both contain at least two words and one side has two in a common row or column, every word of the other side is on that line, and its two distinct words force the first side onto it as well. In the remaining case take two words in distinct rows and columns. The only words meeting both are the opposite corners of their rectangle. Both sides then consist of its two complementary diagonals. Thus any common non-singleton fiber beyond these fixed-coordinate and diagonal alternatives repairs the original graph. In particular two supports of size at least three must lie in a common coordinate line for a coset to fail.

For a spanning tree of a connected graph there is just one coset. Equality in (RTT4) then implies a **physical bridge**. Indeed all choices of signs on each color enter this coset. Reversing a single ordinary edge changes the forest coordinates precisely on its fundamental tree path. A coordinate constant for both colors has no ordinary edge across its fundamental cut. More generally, if one coset contains witness pairs agreeing only at each of two different coordinates, it cannot attain equality: a common fixed coordinate would have to be the unique agreement in both witnesses. The spanning-tree statement applies even without private witnesses. Sharpness for graphs with a bridge follows by taking a tree on $`k+1`$ vertices and, for all but one of its edges, adding two internally disjoint two-edge paths of each color with fresh interiors between its ends. In the zero coset each path transmits one unit, so the two paths per color independently realize any value on that tree coordinate. Both supports are the full slice fixing the remaining coordinate to zero. Inequality (RTT4) alone does not force growth past its threshold in a four-edge-connected minimum.

## A uniform improvement when every forest edge has a physical chord

Suppose the endpoints of each forest edge are connected after its deletion inside the physical subgraph induced by its tree component. This holds for every spanning tree in a bridgeless graph. Then there is an **absolute constant** $`\eta>0`$ such that every shared coset failing to give a flow satisfies

```math
                 |X|\,|Y|\le(1/9-\eta)3^{2k}.                       \tag{RTT5}
```

For each coordinate $`i`$, an ordinary chord inside its tree component crosses the fundamental cut at $`i`$. Its divergence column belongs to $`W`$, with nonzero $`i`$-coordinate. In its own color, reversing the chord in a realization preserves the coset and moves a word from any slice $`x_i=t`$ to a word outside it. This gives an injection on supports: choose one realization of each source word; the new coordinate determines which of the two displacements was used and therefore the entire source word. For each coordinate slice, at least one color thus puts at most half its support on it.

Suppose a sequence of failing cosets approached product density $`1/9`$. The inequalities proving (RTT4) force both densities $`s,t\to1/3`$. Let $`f,g`$ be the two centered indicators and put $`h=(f+g)/2`$, $`l=(f-g)/2`$. On the mean-zero space all eigenvalues are between $`-1/2`$ and $`1/4`$. Since the two families never differ in every coordinate,
```math
 -st=\langle h,T_kh\rangle-\langle l,T_kl\rangle
   \ge-\tfrac14\big(s(1-s)+t(1-t)\big)+\tfrac14\|l\|_2^2 .
```
It follows that $`\|l\|_2\to0`$ and the symmetric difference of the families has density tending to zero. Their intersection is independent in the product graph and has density tending to $`1/3`$. By the dimension-independent stability theorem of Alon, Dinur, Friedgut and Sudakov it differs from a single coordinate slice in a set of density tending to zero. Both color families would then put a fraction tending to one on that slice, contradicting the physical injection. This proves (RTT5). A shared coset above the improved threshold consequently yields an actual three-flow. The argument gives no lower bound of this size on a coset of a minimum graph. [Stability and the maximum independent sets, Theorems 1.1–1.2](https://web.math.princeton.edu/~nalon/PDFS/adfs8.pdf#page=2).

An ordinary vertex can make the zero-coset obstruction disappear. Start with the split $`K_4`$ at $`u,v,w,x`$, subdivide its transfer edge $`uw`$ and identify the subdivision vertex with the star center $`x`$. The original two private witnesses lift from $`K_4`$ and keep the star and transfer signatures when the colors conserve separately. The physical graph has a full flow: direct the three edges at $`v`$ uniformly outward with unit current and give each edge of the parallel pairs $`u\to x`$, $`w\to x`$ current $`-1`$. These pairs deliver the required total from each of $`u,w`$. Thus a nonzero exchange coset contributes even when the zero coset has the exact rigid tensors.

The [standalone verifier](verify_rigid_tripod.py) checks physical tripod tensors, their localizations, exact counts permitting cross-color exchange and equality in the forest bound.
