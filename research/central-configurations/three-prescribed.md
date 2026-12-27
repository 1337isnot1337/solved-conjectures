# Three prescribed masses in the planar finiteness problem

This is a partial result for https://github.com/1337isnot1337/solved-conjectures/issues/3048 . It concerns the signed complex equations in the plane, with three masses fixed and all the others generic. The original question asks about every positive mass vector.

## A criterion

Let $`N\ge 3`$ and fix three positive real numbers $`M_1,M_2,M_3`$. Write

```math
 B_N=\left\{\prod_{i=1}^3 M_i^{2e_i}\ \middle|\quad
 e_i\in\mathbb Z,\quad\sum_i e_i=0,\quad |e_i|\le N-1\right\}.
```

**Proposition.** Suppose the labels can be chosen so that

```math
 \frac{M_1}{M_3},\qquad \frac{M_2}{M_3},\qquad
 \frac{M_1+M_2}{M_3}
 \quad\text{all lie outside }B_N.
```

Assume also that for every permutation $`i,j,k`$ of the three labels,

```math
 \frac{1}{\sqrt{M_k}}\ne
 \frac{1}{\sqrt{M_i}}+\frac{1}{\sqrt{M_j}},
 \qquad
 M_k^2(M_i+M_j)^4\ne (M_iM_j)^3.
```

For $`m_1=M_1,m_2=M_2,m_3=M_3`$ there is a nonzero polynomial in $`m_4,\ldots,m_N`$ outside whose zero set there are only finitely many normalized signed complex planar central configurations. In particular the physical planar configurations up to similarity are finite there.

**Examples.** It suffices that the three pairwise ratios and $`(M_1+M_2)/M_3`$ be nonsquares in the real field generated over $`\mathbb Q`$ by the masses. Indeed every element of $`B_N`$ is a square there. Either displayed equality would make $`M_iM_j`$ a square, the first by squaring the relation and isolating the cross term. This covers $`(2,3,7)`$ for all $`N`$. The criterion also permits $`(1,1,3)`$, since then $`B_N`$ consists of even powers of $`3`$ within the exponent bounds, and direct substitution excludes the two equalities.

Kefeng Liu and Yangshanshan Liu prove generic finiteness on every hyperplane through the origin containing a positive point, including the case of two prescribed positive masses. See https://arxiv.org/abs/2612.21783 . A proper exceptional subset on a hyperplane can contain an entire prescribed triple slice. We use their valuation argument and their subclass balances. The extra step is to distinguish an ordinary triangle from a cycle through the centre and to keep the coordinate residues around the cycle.

## Setup and the two balances

The variables are $`z_i,w_i`$ and symmetric nonzero signed distances $`r_{ij}`$. Write $`z_{ij}=z_i-z_j`$, and likewise for $`w`$. We use the normalized equations

```math
 \begin{gathered}
 z_{ij}w_{ij}=r_{ij}^2,\qquad
 \sum_i m_i z_i=\sum_i m_i w_i=0,\qquad z_{21}=w_{21}=r_{12},
 \\ z_i=\sum_{j\ne i}m_j\frac{z_{ij}}{r_{ij}^3},\qquad
 w_i=\sum_{j\ne i}m_j\frac{w_{ij}}{r_{ij}^3}.
 \end{gathered}
```

A real configuration has $`w_i=\overline{z_i}`$ and $`r_{ij}=|z_{ij}|`$ after translation, dilation and rotation. The complex equations allow independent columns and either square root.

Work over the algebraic closure of $`K=\mathbb C(m_4,\ldots,m_N)`$, with independent variables after the first three. If the normalized solution set is infinite, it contains an integral curve. Some distance is nonconstant on that curve. Indeed fixing all distances fixes $`z_{21}=w_{21}=r_{12}`$, and the two distances to bodies 1 and 2 fix the sum and product of $`z_{i1},w_{i1}`$. The centre equations then fix the translation. On the smooth projective model choose a point $`P`$ at a zero of $`r_{12}`$ if this is nonconstant, and otherwise at a zero of any nonconstant distance. Thus at least one distance vanishes and $`v_0(r_{12})\ge0`$, where $`v_0=\mathop{\mathrm{ord}}_P`$.

As in Liu and Liu, follow $`v_0`$ by the lexicographic monomial valuation on $`K`$, extended to its algebraic closure. Equivalently, use order in a local parameter first and the value of the leading coefficient second. The resulting valuation $`v`$ has values in $`\mathbb Z\times\mathbb Q^{N-3}`$ with lexicographic order. The mass values are $`d_1=d_2=d_3=0`$ and $`d_j=(0,e_j)`$ for the successive standard basis vectors in label order $`j\ge4`$. The valuation is trivial on $`\mathbb C`$. We identify that field with its image in the residue field.

Adjoin vertex $`0`$ at $`z_0=w_0=0`$ and define

```math
 U_{ij}=m_im_j/r_{ij}\quad(i,j\ge1),\qquad
 U_{0i}=-m_i z_iw_i.
```

Call these ordinary and auxiliary edges, respectively. Let $`\gamma`$ be the largest $`-v(U_e)`$ over nonzero weights. Its first coordinate $`\gamma_0`$ is positive. Select the edges attaining the maximum, take one of their weights as $`L`$, and write $`u_e=\mathop{\mathrm{res}}(U_e/L)`$ on selected edges. For each such edge set $`a_e=v(z_{ij})`$ and $`b_e=v(w_{ij})`$, including differences with vertex 0. Then

```math
 a_e+b_e=
 \begin{cases}
 2\gamma+2d_i+2d_j& e=ij\text{ ordinary},
 \\ -\gamma-d_i& e=0i.
 \end{cases}
```

The ordinary formula is an upper bound on the sum for every ordinary edge.

Form a bipartite multigraph with one vertex per attained $`z`$-depth and one per attained $`w`$-depth. Each selected edge joins its depths, retaining its body labels. At every depth vertex the incident $`u_e`$ sum to zero. A stronger balance holds at a $`z`$-depth $`a`$. Choose $`\eta`$ of value $`a`$, partition the bodies and 0 by $`v(z_{ij})\ge a`$, and subdivide each class by $`v(z_{ij})\gt a`$. For each subclass $`D`$,

```math
 \sum_{\substack{ij\text{ selected},\ a_{ij}=a\\ i\in D,\ j\notin D}}
 u_{ij}\mathop{\mathrm{res}}(\eta/z_{ij})=0.
```

The same holds for $`w`$. To recall the proof, the sum of $`U_{ij}/z_{ij}`$ leaving each site of equal $`z`$ is zero by the force equation in $`w`$. At the zero site this uses the centre equation. Sum over sites of $`D`$, cancel internal pairs, multiply by $`\eta/L`$ and take residues. Every crossing difference has value at most $`a`$, so exactly the displayed terms survive. Within each class choose an origin $`z_*`$ there, multiply each subclass equation by $`\mathop{\mathrm{res}}((z_i-z_*)/\eta)`$ for $`i\in D`$, and sum. Each edge at that depth contributes $`u_e`$ once, proving the depth balance.

Two consequences will be useful.

1. Every selected edge belongs to a simple cycle, where a parallel pair counts as a cycle. Orient from left to right. The depth balances give a circulation with no zero edge, so no edge can be a bridge.
2. At a depth with just two incident edges, the two edges join the same unordered pair of subclasses. Otherwise a subclass would see exactly one term. Consequently their coordinate differences have ratio with residue $`1`$ or $`-1`$ in that column.

## What the cycles can contain

On a simple cycle assign alternating signs $`s_e=\pm1`$. The signed sum of the depth sums is zero. In the first coordinate an ordinary edge contributes $`2\gamma_0`$ before taking signs and an auxiliary one contributes $`-\gamma_0`$. Since the signs occur equally often and $`\gamma_0\gt0`$, each type has equally many signs of each kind. Hence all $`\gamma`$ terms cancel. At each label $`j\ge4`$, ordinary incidences have even coefficients, and the unique possible edge $`0j`$ would have odd coefficient. So no such auxiliary edge occurs. Moreover each $`j\ge4`$ occurs equally often with both signs on ordinary edges.

As in Liu and Liu, a cycle of ordinary edges can use only the three prescribed labels. Otherwise let $`j\ge4`$ be its least free label. Two consecutive occurrences of $`j`$ in cyclic order have opposite signs, say on $`jh,jk`$. Project values onto the first coordinate and the mass coordinates through $`j`$. Every intervening edge has projected depth sum $`2\gamma`$ in this projection. The intervening path has even length, so the two edges bearing $`j`$ have identical projected depths in both columns. Thus by the valuation inequality $`hk`$ has projected depth sum at least $`2\gamma+2d_j`$, above its bound $`2\gamma`$. This is impossible.

An ordinary cycle therefore consists of two parallel edges among the three prescribed labels. They share a body. The third pair has at least the common depth in both columns and its sum is bounded by $`2\gamma`$. It too is selected, with both depths equal to those of the first two edges.

Two selected auxiliary edges $`0i,0j`$ with different left depths have right depths in the opposite order. Their differences give

```math
 2v(r_{ij})=-\gamma-|a_{0i}-a_{0j}|.
```

In particular $`r_{ij}`$ has a pole at $`P`$. Thus $`01,02`$ are parallel whenever both occur. If an ordinary cycle occurs then all selected auxiliary edges are parallel, since all three prescribed distances then vanish at $`P`$. A simple cycle using auxiliary edges has exactly two of them by the sign count, and if those two are parallel they make up the entire cycle.

## The ordinary triangle

Suppose an ordinary cycle occurs. Every selected edge is on a cycle. Hence the graph consists of the three parallel ordinary edges just found, together with at most three parallel auxiliary edges. The two bundles can share at most one depth vertex, by their different depth sums.

In either column let $`Z_{ij}`$ or $`W_{ij}`$ denote the residue of the corresponding coordinate difference divided by one common element of its depth for the triangle. The three sites are distinct in each column. For one constant $`C\ne0`$ the metric gives

```math
 Z_{ij}W_{ij}=C(M_iM_j)^2/u_{ij}^2.
```

At a triangle vertex with no auxiliary edge the subclass equations say that $`u_{ij}/Z_{ij}`$ is constant around the oriented triangle $`ij,jk,ki`$ in the left column, or that $`u_{ij}/W_{ij}`$ is constant in the right column.

If neither vertex is shared, it follows that $`u_{ij}^4`$ is a common nonzero multiple of $`(M_iM_j)^2`$. The three weights sum to zero. After a common rescaling they are fourth roots of unity times $`\sqrt{M_iM_j}`$. Three such nonzero terms can cancel only on one axis, since otherwise some axis has just one term. One length is the sum of the other two. Division by $`\sqrt{M_1M_2M_3}`$ contradicts the first excluded equality.

Suppose the shared vertex is in the left column, interchanging columns if needed. Denote the triangle depths by $`a,b`$. The auxiliary right depth $`b'=-\gamma-a`$ is strictly less than $`b=2\gamma-a`$. The three $`w_i`$ have identical nonzero leading coordinate at depth $`b'`$ because at least one does and all three differences have depth $`b`$. Likewise $`v(z_i)\ge a`$ for all three. Write $`Z_i`$ for their leading coordinates at depth $`a`$, including zero. The selected auxiliary edges are exactly those with $`Z_i\ne0`$ and have weights proportional to $`M_i Z_i`$ with one common factor.

If all three $`Z_i`$ are nonzero the left subclass containing 0 sees only the auxiliary edges and gives $`\sum_i M_i=0`$, impossible. Hence exactly one, say $`Z_k`$, is zero. The right auxiliary depth balance gives $`M_i Z_i+M_j Z_j=0`$. Rescale so that $`Z_i=M_j`$ and $`Z_j=-M_i`$. The right triangle vertex is unshared, so $`u_{ij}/W_{ij}`$ is constant in cyclic orientation. Therefore $`Z_{ij}W_{ij}^3`$ is proportional to $`(M_iM_j)^2`$. Set $`x=-W_{jk}/W_{ij}`$ and $`y=-W_{ki}/W_{ij}`$. Then

```math
 x+y=1,\qquad
 x^3=\frac{M_k^2(M_i+M_j)}{M_i^3},\qquad
 y^3=\frac{M_k^2(M_i+M_j)}{M_j^3}.
```

All roots of these cubics lie in the constant field. If one of $`x,y`$ were nonreal, both would be nonreal with negative real parts. Thus both are positive. Substitution in $`x+y=1`$ gives $`M_k^2(M_i+M_j)^4=(M_iM_j)^3`$, the other excluded equality.

## A cycle through the centre

We can now suppose the ordinary subgraph is a forest. Every cycle uses two auxiliary edges. If the auxiliary edges are all parallel, no ordinary edges occur. At a depth with only these two or three auxiliary edges, every nonzero subclass that meets them must meet at least two. Hence all bodies on the edges have the same leading coordinate, in both columns. The depth balance now says that their masses sum to zero. This is impossible.

There remain two different pairs of depths for the auxiliary edges. One edge is $`03`$, the other group is $`01`$, $`02`$, or both. Indeed $`01,02`$ are parallel when both are selected. Temporarily keep only one edge from this group. Every remaining edge still lies on a cycle, since parallel edges can be substituted for each other on a cycle through $`03`$. The reduced graph is a single simple cycle. Every cycle must use both remaining auxiliary edges, and the symmetric difference of two distinct such cycles would give a nonempty even subgraph of the ordinary forest.

If $`01,02`$ were both selected, their leading coordinates agree in at least one column. Otherwise their differences would have the auxiliary depths and $`2v(r_{12})=-\gamma`$, contrary to the choice of $`P`$. Say the left coordinates agree. At the common right vertex in the original graph the two auxiliary edges meet a single ordinary edge. If the right coordinates of bodies 1 and 2 differ at that depth, the ordinary edge has to join those two nonzero subclasses, as each would otherwise have a single term. The subclass containing 0 then sees just the two auxiliary edges. In its balance the right coordinate factors cancel, leaving a common nonzero left coordinate times $`M_1+M_2`$, impossible. So the right coordinates agree as well. The same argument works with columns interchanged.

Consequently the reduced cycle has all the original balances if the retained edge in this group is given the sum of the grouped weights. In the two-edge group case its residue is precisely that obtained from $`-(M_1+M_2)z_1w_1/L`$, since the coordinate ratios have residue 1. In all cases write $`\mu`$ for the effective mass of the retained edge, one of $`M_1,M_2,M_1+M_2`$, and use a representative body's coordinates. These effective weights are nonzero. Every vertex of the cycle has degree two, so the residues alternate between $`c`$ and $`-c`$ for some $`c\ne0`$.

Give the retained edge sign $`+1`$, so $`03`$ has sign $`-1`$. Write $`z_e,w_e`$ for oriented coordinate differences on the cycle. By the two-edge subclass consequence, each vertex pairs two differences with ratio of residue $`\pm1`$. Therefore

```math
 \mathop{\mathrm{res}}\left(\prod_e(z_e w_e)^{s_e}\right)=\pm1.
```

On the ordinary edges substitute $`z_e w_e=(m_i m_j/U_e)^2`$. On the auxiliary edges use $`z_e w_e=-U_e/\mu_e`$, where the effective masses are $`\mu`$ and $`M_3`$ and the weights before reduction to residues are defined using these masses. The powers of $`L`$ cancel separately for each type. The ordinary weight residues contribute 1 because of the square and the equal sign counts. The auxiliary weight residues contribute $`-1`$. All free mass factors cancel exactly by the signed incidence count. With $`e_i`$ the signed number of ordinary incidences at prescribed label $`i`$, this gives

```math
 \pm1=-\frac{M_3}{\mu}\prod_{i=1}^3 M_i^{2e_i}.
```

All masses are positive. The exponents sum to zero because signed ordinary edge counts balance and the free incidences cancel. Also $`|e_i|\le N-1`$ since a body has at most that many ordinary partners. Thus $`\mu/M_3\in B_N`$, the last contradiction.

We have proved finiteness of the geometric generic fibre. For clarity, the equations with the distance product inverted give a finitely generated algebra over the polynomial ring in the free masses. Over its fraction field the algebra is finite dimensional, since this holds after algebraic closure by the preceding argument and zero-dimensional finite type algebras over a field are finite. Give each of finitely many algebra generators a monic relation over the fraction field. Inverting one nonzero polynomial clears all denominators and the torsion in these finitely many relations. The localized algebra is then a finite module, proving the stated generic conclusion. Taking a product with the complex conjugate polynomial gives real coefficients if desired.

The argument gives a written criterion. It leaves exceptional triples, exceptional choices of the remaining masses and higher dimensions open.
