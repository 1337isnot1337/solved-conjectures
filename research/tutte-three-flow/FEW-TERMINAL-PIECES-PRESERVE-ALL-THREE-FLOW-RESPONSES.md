# Few terminal pieces preserve every three-flow response

Let $`G`$ be a finite graph with a set $`T`$ of $`t\ge2`$ labeled vertices. Partition its edges into pieces whose ordinary vertices are disjoint. Write $`A_i`$ for the actual ternary divergence vectors on $`T`$ obtained by using a nonzero current on every edge of piece $`i`$ and conserving at its ordinary vertices. A terminal absent from a piece has divergence zero there. The full boundary support is the sumset $`A=\sum_i A_i`$. Reversal makes each $`A_i`$ symmetric.

**At most $`4(t-1)`$ whole physical pieces suffice to preserve exactly the same boundary support, simultaneously for every prescription.** Delete the other pieces, including their private vertices, and keep all terminal labels. Given any target in $`A`$, one can instead prescribe any admissible local assignment on each deleted piece and still realize the target. This preserves existence after gluing to every exterior on $`T`$. Counts of extensions can change.

For a connected graph choose its canonical pieces, one per component of $`G-T`$ with all its terminal incidences, and one per edge inside $`T`$. For any positive integer $`\kappa`$, keeping at most **$`(4+\kappa)(t-1)`$ canonical pieces** preserves the same support and all terminal minimum cuts truncated at $`\kappa`$. If the original graph is $`\kappa`$-edge-connected, the retained physical subgraph is too. These bounds control the number of pieces, allowing their orders to be unbounded.

## Selecting a common set of pieces

The argument applies to a list of arbitrary nonempty sets $`A_i`$ in $`\mathbb F_3^d`$. Pick $`a_i\in A_i`$, put $`D_i=A_i-a_i`$, and let $`k`$ have the following property in dimension at most $`d`$. The subset sums of the multiset union of any $`k`$ linear bases cover the whole space. One may take $`k=4`$ by Theorem 3 and its additive-basis consequence in [Yang Yu's preprint, version 2](https://arxiv.org/html/2510.01300v2). An independent elementary bound appears below.

Maintain a subspace $`U`$, initially zero, and a collection of selected indices whose normalized sumset is exactly $`U`$. Remove from consideration indices whose normalized set projects to zero in $`V/U`$, with $`V=\mathbb F_3^d`$. Among the remaining indices look for a nonempty family $`I`$ such that

```math
                |I|\ge k\dim W_I,\qquad
       W_I=\mathrm{span}\bigcup_{i\in I}\pi(D_i),                 \tag{SP1}
```

where $`\pi`$ denotes projection modulo $`U`$. Take an inclusion-minimal such family. Deleting one index gives $`|I|=k\dim W_I`$, and every subfamily $`S\subseteq I`$ satisfies $`|S|\le k\dim W_S`$. For each $`i`$, choose as candidates the vectors of $`\pi(A_i-A_i)`$, placed in any one of $`k`$ distinct direct-sum copies of $`W_I`$. The span of the candidates of $`S`$ has dimension $`k\dim W_S`$. Rado's independent transversal theorem selects one candidate per index, independently. Equality of dimensions means that each copy receives a basis. [Rado, *A theorem on independence relations*](https://doi.org/10.1093/qmath/os-13.1.83).

For an index selected with difference $`v`$, its projected normalized set contains two choices $`x_i,x_i+v`$. Their combined subset sums cover $`W_I`$ up to translation within $`W_I`$, so the **entire** projected sumset of these pieces equals $`W_I`$. In the original space, the previously selected pieces can supply every discrepancy in $`U`$. Adjoining $`I`$ therefore fills precisely $`\pi^{-1}W_I`$ at a cost of $`k\dim W_I`$ additional pieces. Repeat with this larger subspace. Each added dimension is paid for once.

At termination write $`F`$ for the remaining active pieces and $`r=d-\dim U`$. If $`F`$ is nonempty then $`|F|\lt k\dim W_F\le kr`$, and the strict inequality in (SP1)'s reverse direction holds for every nonempty subfamily of $`F`$. Keep $`F`$ and the pieces selected while enlarging $`U`$. This takes at most $`kd`$ pieces. Every other $`D_i`$ is contained in $`U`$. Thus any omitted normalized assignments can be set to zero, or prescribed arbitrarily, without changing the set of attainable total normalized sums. For every target the remaining exact test is only its projection onto $`V/U`$ against the projected choices in $`F`$ after subtracting $`\sum_i a_i`$.

For physical pieces $`a_i`$ belongs to $`\mathrm{span}(A_i-A_i)`$ since $`-a_i\in A_i`$. More precisely, the sumset of the original pieces selected in saturation steps is a symmetric translate of $`U`$, and a symmetric coset of a ternary subspace equals $`U`$ itself. Every omitted original set is also contained in $`U`$. Hence the original support on the retained indices agrees **without shifting** with the full physical support. Keeping any additional pieces preserves this equality. Take $`d=t-1`$ in the balanced terminal space. If an individual piece has empty support, keeping just that piece already preserves the empty response, and the prescription assertion is vacuous.

For a bound independent of recent preprints one may take $`k=\lceil\log_2(4d)\rceil`$ for $`d\ge1`$. For $`k`$ bases of an $`s`$-dimensional ternary space, choose independently whether to include each vector with probability $`1/2`$. At a character $`y`$ the absolute Fourier contribution of basis $`j`$ is $`2^{-w_j(y)}`$, where $`w_j`$ counts the nonzero pairings. Hölder gives

```math
 \sum_y 2^{-\sum_j w_j(y)}
 \le\prod_{j=1}^k\Big(\sum_y 2^{-k w_j(y)}\Big)^{1/k}
 =(1+2^{1-k})^s\le e^{1/2}\lt2.
```

The trivial character contributes one. Fourier inversion is therefore positive at every point. All the preceding arguments work with this elementary value of $`k`$ instead of four.

## Dipoles and actual terminal identifications

A dipole is $`e_u-e_v`$ for distinct terminals. Suppose in every piece the dipoles in $`A_i-A_i`$ span $`\mathrm{span}(A_i-A_i)`$. In (SP1) use only these actual dipoles as candidates and take $`k=3`$. A basis of a space spanned by dipoles is a spanning forest on the associated terminal classes. In each connected class three such bases are three edge-disjoint spanning trees on their labeled occurrences. Jafari's three-graphic-bases theorem makes their union an additive basis. Equivalently arbitrary compatible outdegree residues on a graph with three edge-disjoint spanning trees can be oriented modulo three. The cycle-free basis representation applies separately in every class. [Jafari, *The Modular Nash–Williams Theorem*, Section 6, Theorem 8 (Prescribed residues), preprint version 4](https://arxiv.org/html/2610.07034v4#S6).

Each new filled space identifies terminals in the same connected dipole class, so subsequent nonzero projected candidates are still physical dipoles on the merged labels. The bound improves to $`3(t-1)`$. In the canonical decomposition the quotient test is also a genuine graph minor. For one of the three spanning forests use, for every chosen dipole, a physical path between its terminal ends inside its own piece. This path can avoid all other terminals because its ordinary component is connected, or the piece is a single terminal edge. Distinct selected indices have disjoint ordinary vertices. Contract those paths and delete unused edges and ordinary vertices of the saturated pieces. This identifies exactly the classes of that forest. Later rounds use different pieces, and the surviving canonical pieces retain the same ordinary interiors. In the final quotient all prescribed boundary vectors lift precisely when their projected vectors occur on the residual pieces. The generally non-dipole subspace in the four-basis theorem can instead require a linear quotient of terminal charges.

For a minimum-order four-edge-connected graph $`G`$ without a three-flow, take any $`T`$ with $`t\ge2`$ and allow arbitrary physical nonzero currents away from its ordinary conservation equations. Identifying **any** two distinct terminals gives a smaller four-edge-connected multigraph, after independently assigning any resulting loops. Its flow unfolds to a terminal dipole up to sign, since zero would already give a flow on $`G`$. Thus zero is absent and every dipole occurs. The filled space $`U`$ is a period of the full support, so it contains no dipole. The $`t`$ points $`\pi(e_v-e_s)`$ for fixed $`s\in T`$ are distinct in the residual space, implying $`3^r\ge t`$. In a minimum taken in a more restrictive class, the same separation holds for pairs whose identifications are admissible and flowable. If the pieces satisfy the dipole hypothesis, no saturation step can occur. In particular every nonempty family $`I`$ of active pieces satisfies the simultaneous physical restriction

```math
          |I|\le 3\dim\mathrm{span}\!\bigcup_{i\in I}(A_i-A_i)-1.   \tag{SP2}
```

The dipole hypothesis holds, for example, when a piece admits actual current changes between the ends of each edge of a tree on all its attachment terminals, with other divergences fixed. Each change can use its own pair of real assignments. The [free-edge terminal-path theorem](TERMINAL-IMMERSIONS-IN-THE-FREE-EDGES-OF-A-THREE-FLOW-TENSOR.md) supplies such changes when a single free component joins all attachments. A single edge and a quintic star with distinct terminal leaves have this property. On the star one can move the lone outward edge from any leaf to another.

Non-dipole periods occur physically. Take four internally disjoint cubic stars with the same three terminal leaves and add one edge between the first two terminals. The four stars together have exactly the line $`\langle(1,1,1)\rangle`$ as their response. Adding the two choices of the last edge produces exactly the six nonzero dipoles and excludes zero. The quotient has dimension one and gives three distinct terminal labels. This example illustrates the linear quotient for three marked vertices and makes no assumption of global four-edge connectivity.

## Retaining physical cuts

Use the canonical pieces. Associate to each piece the hyperedge of its terminal attachments. For each of $`\kappa`$ rounds, among the still unselected pieces keep a subfamily of at most $`t-1`$ that spans the same terminal components as the whole remaining family. A greedy construction adds a hyperedge exactly when it joins two current classes, until none does. Remove that round's chosen pieces from the pool before the next round. Carry out these rounds on all original pieces and take the union of their choices with the support-preserving collection.

Fix a proper nonempty partition of the terminals into two sides. If some omitted piece meets both sides, that piece was present in all rounds. In each round the selected spanning subfamily had a crossing piece, and the $`\kappa`$ resulting pieces are distinct. In any physical placement of their ordinary vertices each contributes at least one cut edge by connectivity. Therefore both original and retained minimum widths for this partition are at least $`\kappa`$. Otherwise all crossing pieces survive. Every omitted piece can be put wholly on its own terminal side, so the two minimum widths agree exactly. This proves preservation after truncation, simultaneously for every terminal partition.

If a cut of the retained graph has all terminals on one side, place every omitted piece on that side. Its width in the original graph stays exactly the same. This also applies after an arbitrary exterior is glued at $`T`$, so original $`\kappa`$-edge connectivity is preserved whenever it holds. A vertex bound follows only with an additional size bound on the ordinary components. For example at most $`t+b(4+\kappa)(t-1)`$ vertices suffice when each has at most $`b`$ ordinary vertices. Neither the general support reduction nor its sparse residual proves a zero trace in every minimum graph.

For a globally vertex-minimum four-edge-connected loopless counterexample this gives $`c(G-T)\le8(t-1)`$ for every $`t\ge2`$. Indeed an omitted ordinary component could be deleted while retaining four-edge connectivity and the absence of the zero trace, contradicting vertex minimality. If the minimum also minimizes the edge count among graphs of that order, an omitted terminal edge is impossible for the same reason. Thus

```math
                  c(G-T)+|E(G[T])|\le8(t-1).
```

Here $`c(\varnothing)=0`$ and parallel edges are counted separately. Loops can be removed in a smallest example because each has two independent choices of current and affects no cut. In a quintic graph the degree bound already controls the number of canonical pieces more tightly; the support and cut assertions apply to every connected fragment of unrestricted degree.

The [verifier](verify_terminal_piece_support.py) checks 165 arbitrary sumset systems and 102 physical decompositions, including 89 direct whole-graph orientation comparisons, 2,480 truncated terminal-cut tests and a graph minor obtained by two successive identifications.
