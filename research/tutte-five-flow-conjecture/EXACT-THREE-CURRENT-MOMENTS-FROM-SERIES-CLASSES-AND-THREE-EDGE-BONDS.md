# Exact three-current moments from series classes and three-edge bonds

Let $`K`$ be a connected loopless cubic graph with three distinct oriented edges $`f,g,h`$. Form $`G`$ by subdividing $`f,g`$ and joining their new vertices. Choose the multiplicative character $`\psi`$ modulo five with $`\psi(2)=i`$, and put $`\lambda=\psi^2`$. The sum over nowhere-zero flows $`x`$ on $`K`$ is
```math
M_{f,g;h}=\sum_x\lambda(x_f)\psi(x_g)\psi(x_h).
```
An exact expansion separates this sum into **two independent integer tests** for a flow on $`G`$. The first starts with ordinary cycles through the three marks. The second starts with subdivisions of a theta graph, consisting of three internally disjoint paths between two branch vertices, with one mark on each path. Its boundary at an endpoint of $`g`$ gives a positive weighted count of rooted theta subgraphs. A nonzero residue of that count modulo five already proves existence for the marked pair. [The inequality relating the moment to the actual restored count](A-THIRD-EDGE-CURRENT-CAN-FORCE-TWO-MARKED-SUBDIVISIONS-TO-RECONNECT.md).

## An expansion by cycle rank

Let $`b=|E(K)|-|V(K)|+1`$. Sum over edge sets $`C`$ containing the marks such that each of their edges lies on a cycle of $`C`$. Allow several components and omit isolated sites when describing their topology. Write $`r`$ for the cycle rank of $`C`$. Contract each component to a vertex when forming $`K/C`$. Use the nonnegative integer weight $`w_C=T_{K/C}(0,1)`$ given by the Tutte polynomial.

Define two signs, allowing zero.

* If restriction of the cycle space of $`C`$ to the three marked coordinates has rank one, orient the common current so $`x_f`$ is its parameter. The other two values are $`s_g x_f,s_h x_f`$ with $`s_g,s_h\in\{1,-1\}`$. Put $`a_C=s_gs_h`$. In every other case put $`a_C=0`$.
* If the three marks are a bond in $`C`$ and no two of them are a bond, choose signs for their cut equation $`s_fx_f+s_gx_g+s_hx_h=0`$ and put $`d_C=s_gs_h`$. Otherwise put $`d_C=0`$.

These descriptions follow from elementary flow constraints. A dependence on a minimal set of coordinates is a cut vector supported on a bond. Indeed any vector annihilating all cycles is a vertex-potential difference. A nonconstant potential yields a nonempty cut inside its support, which under inclusion-minimality is the whole support and is a bond. The two connected shores make all the nonzero coefficients equal up to orientation. In this application a single marked coordinate is always nonzero on some cycle.

Then the signed integers
```math
 A=\sum_{a_C\ne0}(-1)^{b-r}w_C5^{r-1}a_C,\qquad
 B=\sum_{d_C\ne0}(-1)^{b-r}w_C5^{r-2}d_C
```
satisfy
```math
 M_{f,g;h}=4\bigl(A-(1+2i)B\bigr).
```
Either integer being nonzero proves restoration. In fact the restored count is at least $`4\max(|A-B|,2|B|)`$.

Expand all the nonzero constraints on edges by inclusion–exclusion, extending each character to zero at zero. On a surviving spanning subgraph $`H`$, bridges carry zero. The remaining edge set is $`C`$ and the whole cycle space maps onto its marked-coordinate image of rank $`t`$ with fibers of size $`5^{r-t}`$. A missing marked edge contributes zero. For $`t=1`$, the four nonzero choices all give $`a_C`$. For $`t=3`$ an independent coordinate has character sum zero. If $`t=2`$ with a proportional pair, the remaining coordinate again sums to zero. In the remaining case use the signed bond equation and scale its first coordinate to one. The three possible other pairs are $`(1,3),(2,2),(3,1)`$. Their products of $`\psi`$ are $`-i,-1,-i`$. The cut orientations contribute $`d_C`$, since $`\lambda(-1)=1`$. This proves the two factors before the inclusion–exclusion signs.

For a given $`C`$, the remaining edges of $`H`$ are exactly a forest in $`K/C`$. Otherwise at least one would belong to a further cycle. The sign for such a forest $`J`$ is $`(-1)^{|E(K)|-|C|-|J|}`$, where $`|C|`$ counts edges. The forest evaluation of the Tutte polynomial has sign $`(-1)^{|V(K)|-1-|C|+r-|J|}`$ instead. Their ratio is $`(-1)^{b-r}`$, giving the displayed weights. This also proves the expansion for disconnected $`C`$ and contractions that create loops.

## Weighted theta paths and a positive endpoint count

Modulo five, only rank one survives in $`A`$, reproducing the [cycle matrix](A-POSITIVE-CYCLE-MATRIX-FOR-ALL-MARKED-FIVE-FLOW-RESTORATIONS.md). Only rank two survives in $`B`$. A bridgeless rank-two graph supporting a minimal dependence among the three marks must be a theta subdivision with one mark on each arm. Indeed its total degree excess in a connected component of rank two is two, and each native degree is at most three. Thus it has two degree-three sites; suppression yields three parallel edges since a bridge is impossible. Two distinct cycle components would instead give independent line parameters and no three-coordinate minimal dependence.

For fixed $`f,g`$, take every theta subgraph in which they lie on different arms. Direct all three arms from the branch vertex for which the arm through $`g`$ follows its prescribed orientation. Write $`v_{\mathrm{third}}`$ for the signed edge vector of the remaining arm in this direction. Define the integer vector
```math
 W_{fg}=\sum_{\Theta} T_{K/\Theta}(0,1)\,v_{\mathrm{third}}.
```
At each spectator $`h`$ we have $`B\equiv(-1)^{b-2}(W_{fg})_h\pmod5`$. Both marked coordinates of $`W_{fg}`$ are zero. With divergence taken as outgoing minus incoming, its value at the tail of $`g`$ is the sum of $`T_{K/\Theta}(0,1)`$ over these theta subgraphs having that site as a branch vertex. At the head use the negative of the corresponding sum. If the endpoint is internal to the $`g`$ arm, the third arm has no incidence there. All terms in each of these endpoint counts have the same sign. Their weights are positive for bridgeless $`K`$, as contraction preserves bridgelessness and the spanning-tree activity formula gives $`T(0,1)>0`$.

Consequently, **if either endpoint count is not a multiple of five, an ordinary flow of the restored graph exists**. The whole vector can also detect a spectator away from either endpoint. A positive endpoint count can be divisible by five.

There is an endpoint count with positive weights at **every** rank. Suppose $`f,g`$ are vertex-disjoint. Fix one endpoint $`v`$ of $`g`$. At rank $`r`$, sum $`w_C`$ over the supports containing $`f,g`$ in which $`v`$ has degree three and one of its two other incident edges is in series with $`f`$ (their evaluations are proportional on the cycle space). Require that the evaluations at $`f,g`$ are independent. Denote this unsigned sum by $`U_r(v)`$. The divergence of the exact vector of $`B`$ values, extended by zero at $`f,g`$, equals
```math
\pm\sum_{r\ge2}(-1)^{b-r}5^{r-2}U_r(v),
```
with the plus sign at the tail of $`g`$.

To prove this, fix one supporting $`C`$ and direct a simple cycle of $`C-f`$ through $`g`$ along $`g`$. Such a cycle exists when $`f,g`$ have independent evaluations: a circulation with the first evaluation zero and the second nonzero is supported on a union of cycles in $`C-f`$. For a third edge $`h`$ giving a three-edge bond, the signed value on this cycle is $`-d_C`$. At $`v`$ the cycle uses just one edge apart from $`g`$. Hence at most one $`h`$ incident to $`v`$ can contribute, with the indicated divergence sign. If there is such an $`h`$, the vertex must have degree three in $`C`$. Subtract the cut relation from conservation at $`v`$, matching the coefficients of $`g,h`$ via the chosen cycle. The remaining edge has evaluation equal up to sign to that of $`f`$. Conversely, if one edge there is in series with $`f`$, conservation gives a three-coordinate minimal relation on $`f,g`$ and the other edge. This proves the formula. In particular a failed marked pair requires the polynomial with nonnegative coefficients $`\sum_r U_r(v)X^{r-2}`$ to vanish at $`X=-5`$ at each of its four endpoints, using the two marked orders.

At precision $`5^t`$ the exact formulas for $`A,B`$ require only ranks at most $`t,t+1`$, respectively. For a bridgeless simple cubic graph $`F_K(5)\le4\cdot3^{b-1}`$. To see this, use a bipolar vertex order in the two-connected graph, with every internal vertex having both an earlier and a later neighbor. Such an order is obtained by starting with two directed paths along a cycle from source to sink and inserting each open ear between its ordered ends. The source has twelve allowed current triples. Exactly $`b-2`$ internal vertices have just one earlier neighbor by the degree sum, allowing three choices each. Every other step allows at most one. Since the moment is invariant under the four common scalings and each normalized summand is a Gaussian unit, $`|A|,|B|\le F_K(5)/4`$. Thus any $`t`$ with $`5^t>3^{b-1}`$ suffices to decide exact vanishing of this moment by the truncated formulas. Fixed precision alone can miss a positive restored count at arbitrarily high girth and cyclic edge connectivity. [Physical divisibility construction](BOUNDED-OBSERVATIONS-CAN-MISS-EVERY-RESTORED-FIVE-FLOW-MODULO-A-FIXED-POWER.md).

## Separation from the ordinary cycle residues

There is a simple cubic graph on fourteen vertices for which both marked cycle-matrix columns vanish modulo five and the marked pair takes all sixteen ordered values equally often. Yet the weighted theta endpoint count is nonzero modulo five. With vertices numbered from zero and edges oriented in the order shown, use
```text
06  17  27  18  28  38  19  29  49
0-10  5-10  7-10  0-11  3-11  4-11
3-12  5-12  6-12  4-13  5-13  6-13
```
The marks are $`f=(1,7)`$ and $`g=(0,11)`$. The native and restored flow counts are respectively 1,440 and 3,600. Every marked pair of currents occurs 90 times on the native graph. The two endpoint weights are 258 and 246 in the displayed marked order, and 202 and 410 in the reverse order. The graph-only computation and the character sum agree modulo five at every spectator. The known endpoint-star tests can also detect this example. Neither the cycle nor the theta formula establishes that one of the exact integers is nonzero on every marked pair needed in a minimum.

[Exact checks of all cycle-rank coefficients and rooted theta residues](verify_marked_series_and_theta_weights.py).
