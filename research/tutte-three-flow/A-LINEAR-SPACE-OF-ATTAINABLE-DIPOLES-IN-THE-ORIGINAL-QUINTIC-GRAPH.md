# A linear-dimensional space of prescribed divergences on the original quintic graph

Let $G$ be a loopless four-edge-connected quintic multigraph of order $n$. Let $M$ be any inclusion-maximal set of edges whose simultaneous deletion preserves four-edge connectivity. Then $M$ is a matching. Writing $r=|M|$, we have
```math
 6r\ge n+4,\qquad 5r\ge n+4\quad\text{if }G\text{ is simple}.
```

Orient these $r$ edges and let $B$ be their signed vertex-edge incidence matrix, with $+1$ at a tail. A **dipole** of strength $b_i$ prescribes opposite divergences at the endpoints of its edge. Suppose that $G$ has minimum order among counterexamples to the three-flow conjecture on four-edge-connected graphs. For **every** nonzero $b\in\mathbb F_3^r$, there are at least $2^{n/2+2}$ assignments of nonzero ternary currents to all edges of $G$ with divergence exactly $Bb$. This concerns the original physical edges. The remaining target is $b=0$. Below we give a sufficient Fourier inequality for attaining it and a necessary rank obstruction to its failure.

## A large matching removable at once

Put $H=G-M$. Deleting any further edge lowers edge connectivity below four. Each edge of $M$ has two degree-four endpoints in $H$, and two deleted edges cannot meet because that would leave degree at most three. Write $d=2r$ for the number of degree-four sites.

Take a Gomory–Hu tree for the unit edge capacities of $H$ and contract tree edges of weight greater than four. Each node of the resulting tree $T$ is a bag of sites inseparable by cuts of width four. Each tree link induces a physical cut of width four. A degree-four site forms a singleton bag since its incident cut has width four. Call these bags marked. All other bags contain only degree-five sites. They are independent in $H$, since deleting an internal edge could lower no cut of width four. The tree has at least two nodes. Indeed any physical edge of $H$ belongs to a width-four cut, which separates its endpoints. [Gomory and Hu, *Multi-terminal network flows*](https://pages.stern.nyu.edu/~rgomory/academic_papers/11_flows.pdf).

For an unmarked bag $A$ write $k$ for its tree degree. Each component of $T-A$ has an even sum of degrees in $H$, by its width-four cut. Subtracting these sums from the total shows $|A|$ is even. Every one of its $5|A|$ native incidences crosses one of those cuts. Thus $5|A|\le4k$, $k\ge3$, and the slack $\Delta_A=2(k-2)-|A|$ is nonnegative. For $k=3$ use evenness to obtain $|A|=2$. Summing the degrees of the tree gives
```math
 3d-4-n=\sum_{A\text{ unmarked}}\Delta_A
       +2\sum_{A\text{ marked}}(\deg_T A-1).
```
This proves the first bound.

For simple $G$, let $l_A$ count the marked leaves adjacent to $A$. An unmarked bag of tree degree three has exactly one physical edge between distinct components of $T-A$, since the sum of the three cut widths is twelve and its two sites account for ten incidences. An adjacent leaf would therefore have at least three physical edges to those two sites, contrary to simplicity. Thus $l_A=0$. At degree four the slack is at least two. At degree five it is at least two and $l_A\le4$, since five leaf neighbors would exhaust the tree with exactly five marked sites, whereas $d$ is even. At $k\ge6$ we have $2(k-2)-4k/5\ge k/2$. In all cases $\Delta_A\ge l_A/2$. Each nonleaf marked bag has $2(k-1)\ge(1+l_A)/2$. Every leaf is marked and has a nonleaf neighbor, since two marked leaves alone would yield a simple quintic graph on two vertices. These charges give $3d-4-n\ge d/2$, proving $5r\ge n+4$. For comparison, the general degree-four-vertex estimate for simple minimally four-edge-connected graphs is $(n+13)/4$. [Cai, *The Number of Vertices of Degree k in a Minimally k-Edge-Connected Graph*](https://doi.org/10.1006/jctb.1993.1039).

## The size of each attainable fiber

For any nonempty $S\subseteq M$, the graph $G-S$ stays four-edge-connected and has exactly $n-2|S|$ odd vertices. Under the minimum-order hypothesis it has a nowhere-zero three-flow. If it has odd sites, completely split off the even sites, retaining four-edge connectivity between the odd sites, and lift a flow of the smaller graph along the split pairs. When it has no odd sites, use an Euler tour. Thus the exact zero set of a ternary circulation on $G$ can be prescribed to be $S$. For any $b\ne0$, take $S$ to be its support and then fill the deleted edges with their prescribed nonzero currents. [Odd-site reduction and lifting](BOUNDARY-TRANSFERS-AT-AN-ARBITRARY-PUNCTURE-OF-A-MINIMUM.md#gluing-an-exterior-with-odd-vertices).

More generally, for a connected graph with $m$ edges and $n$ vertices, any attained balanced divergence vector has at least $2^{m-2n+2}$ nowhere-zero realizations. Choose a spanning tree. Its edge currents are affine linear in the $m-n+1$ free chord currents once divergence is prescribed. Their product has degree at most $n-1$. On the cube of nonzero ternary chord currents its nonzero evaluations are precisely the desired assignments. Replace each square by one. A nonzero multilinear function of degree $k$ on a binary cube of dimension $D$ has at least $2^{D-k}$ nonzero evaluations. Indeed the coefficient of a degree-$`k`$ monomial stays nonzero under all assignments to the other variables, and multilinear evaluation on the smaller cube is injective. Apply this with $m=5n/2$ to get the stated fiber bound.

## A positivity test on the original graph

For an arbitrary matching $M$ in a connected graph $G$, write $f(b)$ for the number of nowhere-zero assignments on $G$ with divergence $Bb$, and $h(b)$ for the corresponding counts on $G-M$. Both functions are even. On $W=\mathbb F_3^r$ their unnormalized Fourier transforms satisfy
```math
 f=h*\mathbf{1}_{(\mathbb F_3^*)^r},\qquad
 \widehat f(\lambda)=(-1)^{|\lambda|}2^{r-|\lambda|}\widehat h(\lambda),
 \qquad |\widehat f(\lambda)|\le 2^{-|\lambda|}\widehat f(0),
```
where $|\lambda|$ is Hamming weight. Indeed each matching edge independently supplies a current in $`\{1,-1\}`$. Evenness makes every transform value real. In particular if any dipole is attainable and
```math
 \sum_{\lambda:\,\widehat f(\lambda)<0} 2^{-|\lambda|}<1,
```
Fourier inversion gives $f(0)>0$ and hence a nowhere-zero three-flow on the original graph. This test uses neither a minimum-order assumption nor a specified ordering of private flows.

Under the minimum-order hypothesis the support of $h$ meets every proper coordinate-support stratum. Indeed a flow on $G-S$ restricts to $G-M$ with nonzero dipole coordinates exactly on $M-S$, for every nonempty $S$. The missing full-support stratum is precisely the condition $f(0)=0$, since a vector in that stratum can be canceled by nonzero currents on the matching.

These signs can be calculated directly from physical vertex colorings. Let $k(c)$ count bichromatic edges in $c\in\mathbb F_3^{V(G)}$, with multiplicities. By character orthogonality on the vertices,
```math
 \widehat f(\lambda)
  =3^{r-n}\sum_{c:\,B^{\mathsf T}c=\lambda}(-1)^{k(c)}2^{m-k(c)}.
```
Indeed summing a unit current on a monochromatic edge contributes two, and summing it on a bichromatic edge contributes minus one. Summation over $b$ selects precisely the displayed boundary condition. For each $b$ inversion gives the exact real identity
```math
 f(0)-f(b)=\frac{3^{1-r}}2
     \sum_{\lambda:\,\lambda\cdot b\ne0}\widehat f(\lambda).
```
In a minimum quintic counterexample **every** nonzero $b$ would therefore satisfy
```math
 \sum_{\lambda:\,\lambda\cdot b\ne0}\widehat f(\lambda)
 \le -2\cdot3^{r-1}2^{n/2+2}.
```
Consequently the negative Fourier labels span $W$ and their weighted sum in the positivity test is at least one. In particular the rank of the negative labels would grow at least as fast as $(n+4)/5$ for simple graphs. Proving that some hyperplane complement violates this bound in every candidate would settle the conjecture. Four-edge connectivity supplies the matching, but the estimate above gives no sign control on those remaining coloring sums.

The [exact checks](verify_removable_ternary_dipoles.py) compare edge assignments, vertex-color sums, the convolution and the Fourier rank test.
