# Prescribing the full five-flow shift on disjoint circuits

Let $`G`$ be a finite connected simple cubic graph and mark vertex-disjoint circuits. Assume each marked square has no diagonal. At ordinary binary parity **every simultaneous prescription of the remaining sign on these circuits occurs**. In particular the conclusion holds on every simple 3-edge-connected cubic graph other than $`K_4`$, for all disjoint circuit families. A diagonal of a square produces a diamond with just two external edges, or the entire component is $`K_4`$.

Here a local row assigns nonzero outward currents in $`\mathbb F_5`$ to the three sockets at a vertex, with sum zero. At ordinary binary parity they can be rescaled so that on every edge the two socket currents differ by the usual minus sign and an additional sign $`\pm1`$. The product of these additional signs around a circuit is unchanged by vertex sign switches. Both signs can be requested independently on as many marked circuits as desired. In particular, for any spanning 2-factor under the stated hypotheses, vertex rescaling can make the two sockets opposite on **every edge of the factor**. All remaining edge mismatches are signs on its complementary perfect matching. A single assignment with trivial shift on all cycles of the graph would give an ordinary nowhere-zero five-flow. [Local cubic rows and normalized shifts](FIVE-FLOWS-ON-EXPONENTIALLY-MANY-CYCLIC-COVERS.md#local-cubic-choices-and-the-parity-count).

## A product for the joint section

First take marked circuits $`A`$ of lengths $`\ell_A\ge4`$ and write $`k`$ for their number. Delete their edges to form $`H`$ with all vertices retained. For vertex spins $`\sigma_v=\pm1`$, define
```math
 B_A=\prod_{uv\in A}(1-\sigma_u\sigma_v/3),\qquad
 K_A=\Re\prod_{v\in A}(1+i\sqrt{15}\,\sigma_v),\qquad
 s_A=(-1/3)^{\ell_A}.
```
Let $`\langle\cdot\rangle_H`$ denote expectation with density proportional to $`\prod_{uv\in H}(1-\sigma_u\sigma_v/3)`$ under uniform independent spins. For uniformly chosen exceptional incidences conditioned on ordinary binary parity the exact probability of circuit signs $`\epsilon_A`$ satisfies
```math
 2^k\Pr(\epsilon_A\text{ on every }A)
  =\frac{\left\langle\prod_A(B_A+2\epsilon_A s_A K_A)\right\rangle_H}
         {\left\langle\prod_A B_A\right\rangle_H}.                       \tag{CS1}
```
Expand the binary sign indicator into its characters and apply (US2) to each subfamily. Restoring each omitted circuit in the exterior spin measure multiplies its unnormalized density by $`B_A`$. Expansion of the product yields (CS1), including all normalizing constants. This derivation also works on loopless cubic multigraphs if the marked circuits are simple of the stated lengths, because the even-edge-set expansion counts parallel edges individually. [Conditional Fourier formula US2](NEGATIVE-SIGN-CORRELATIONS-AT-THE-UNTWISTED-FIVE-FLOW.md#exact-coefficient-above-parity-zero).

Condition on all spins off the marked circuits. Each marked vertex is a leaf in $`H`$. Its sole neighbor is either already fixed or another leaf, forming an isolated edge. For the latter use the exact identity
```math
 1-xy/3=\tfrac12\sum_{z=\pm1}(1+zx/\sqrt3)(1-zy/\sqrt3).
```
After sampling the latent sign $`z`$ for each such edge, all marked spins are independent with means of absolute value at most $`a=1/\sqrt3`$. Every leaf with a fixed outside neighbor has mean $`\pm1/3`$, which is a strict convex combination of $`+a`$ and $`-a`$. Introduce a private latent bit realizing that mixture as well. Each latent bit has both values of positive probability and controls at most two sockets. At the resulting endpoint biases, denoted $`\mu_i=\pm a`$, the conditional numerator and denominator in (CS1) factor over the circuits. Write $`\mathbb E_\mu`$ for the independent-spin average at these biases.

## A positive section on each long circuit

For $`\ell=|A|`$,
```math
 |\mathbb E_\mu K_A|\le(\sqrt6)^\ell,\qquad
 \mathbb E_\mu B_A\ge
       (4/5)^{\lfloor\ell/2\rfloor}(5/6)^{\ell\bmod 2}.                \tag{CS2}
```
The first bound uses $`|1+i\sqrt{15}\mu_i|\le\sqrt6`$. For the second, integrate every other vertex, using $`\lfloor\ell/2\rfloor`$ nonadjacent middle vertices. A pair of edges with endpoint spins $`x,y`$ and middle bias $`b`$ gives the positive factor $`1-b(x+y)/3+xy/9`$. One unpaired edge remains when $`\ell`$ is odd. Apply Jensen's inequality to the logarithm of the product of these factors. Their shared endpoints do not affect the sum of their expected logarithms.

For a pair, the expected logarithm is concave in $`b`$ and affine in each endpoint bias. It suffices to treat $`b=a`$ by sign reversal. The factor strictly decreases when either endpoint goes from $`-1`$ to $`+1`$, so its expected logarithm is smallest when both endpoint biases are $`a`$. The three possible factor values then are $`(10-2\sqrt3)/9,\ 8/9,\ (10+2\sqrt3)/9`$, with probabilities $`1/3+a/2,\ 1/3,\ 1/3-a/2`$. The first value exceeds $`29/40`$, the third exceeds $`149/100`$, and the first probability is at most $`28/45`$. The exponential of the expected logarithm exceeds $`4/5`$ by the rational inequality
```math
 (29/40)^{28}(8/9)^{15}(149/100)^2>(4/5)^{45}.
```
For a single edge the worst expected logarithm uses identical endpoint biases. Its exponential is $`(16/27)^{1/3}>5/6`$. This proves (CS2). At $`\ell=8,9`$ its second bound exceeds $`2(\sqrt{2/3})^\ell`$. Every increase of two multiplies that comparison by $`(4/5)/(2/3)>1`$. Hence both conditional signs have strictly positive numerator on every circuit of length at least eight, under every conditioning.

For completeness, the short rings use only the following four exact cyclic identities. For a word $`d_i=\sqrt3\,\mu_i=\pm1`$, set $`D=3^\ell(\mathbb E_\mu B_A-2\,3^{-\ell}|\mathbb E_\mu K_A|)`$. Expanding the edges of the circuit gives
```math
 D=\sum_{F\subseteq E(A)}(-1)^{|F|}3^{\ell-|F|-|\partial F|/2}
              \prod_{i\in\partial F}d_i
       -2\left|\Re\prod_i(1+i\sqrt5\,d_i)\right|,
```
where $`\partial F`$ denotes the vertices of odd degree in $`F`$. The minima over the words of lengths four, five, six and seven are respectively $`0,0,64,480`$. At four, equality occurs just when both opposite pairs have unlike signs. At five it occurs just for the two constant words. These finite identities can be verified directly by the displayed sum using $`(u,v)\mapsto(u-5d_i v,v+d_i u)`$ for the real part of the product in the basis $`1,i\sqrt5`$. The [exact verifier](verify_untwisted_sign_coefficients.py) implements both integer computations and checks every equality case. Thus every short conditional factor is nonnegative, and lengths six and seven give strict positivity for either prescription.

## Choosing the latent signs at the same time

At a square, specifying equal signs on either opposite pair keeps its factor strictly positive. At a pentagon, specify unequal signs on either of two disjoint consecutive pairs. View each candidate constraint as a signed edge between its controlling latent bits. There are two candidate edges per short circuit, and every bit is incident with at most two candidates. There are no loops. A shared bit on opposite sockets of a square would be a physical diagonal, and a shared bit on consecutive pentagon sockets would require a parallel physical edge.

For any $`j`$ of these circuits the candidates form a loopless multigraph of maximum degree two with $`2j`$ edges. Its graphic rank is at least $`j`$ by counting the edges in each path or cycle, including a two-edge cycle. The independent-transversal theorem gives one edge per circuit forming a forest. Assigning the latent bits along that forest satisfies the selected constraints, incorporating the opposite biases at the two ends of each isolated edge. This assignment has positive probability. Every factor of the numerator of (CS1) is then positive, while at all the other assignments all factors are nonnegative. This proves the simultaneous assertion. [Rado, *A theorem on independence relations*](https://doi.org/10.1093/qmath/os-13.1.83).

If some marked circuits are triangles, first contract them to individual cubic vertices. The graph remains loopless. The possible parallel edges do not create loops among the candidates on the untouched squares and pentagons, whose sockets are original vertices. Apply the preceding result and gauge the whole graph to ordinary binary parity. At a contracted triangle let the three nonzero outgoing socket currents be $`b_1,b_2,b_3`$ of sum zero. To restore it with positive sign, solve ordinary conservation on the triangle with these external currents. A common circulation parameter avoids the at most three forbidden values in $`\mathbb F_5`$. To restore it with negative sign, put $`b_k`$ at both ends of the internal edge $`ij`$, with $`k`$ the third vertex. Each vertex now sees all three currents and the internal edges have three sign mismatches. The external currents and all the other circuit signs are preserved.

The chord hypothesis matters. In $`K_4`$ the two chords of a Hamiltonian square give opposite latent signs on both opposite pairs. In (CS1) the negative conditional factor is zero by the equality case above, since $`\mathbb E_\mu K_A=36>0`$ at these pairs. Only the positive sign occurs. In the stated 3-edge-connected class, the attainable sign vectors span the entire affine binary space of cycle signs, since each nontrivial character corresponds to a disjoint union of circuits and takes both values.

## A quantitative tensor contraction

Let $`G`$ have girth $`g\ge11`$ and write $`\nu`$ for its conditional distribution on the $`2^r`$ sign classes, $`r=|E|-|V|+1`$. Every nontrivial Fourier eigenvalue of convolution by $`\nu`$ satisfies the following bound in terms of its actual even edge set $`C`$.
```math
 |\widehat\nu(C)|\le\lambda^{|C|},\qquad
             \lambda=(11/5)^{1/11}\sqrt{5/6}<1.                       \tag{CS3}
```
For a single circuit of length $`\ell`$, (CS2) bounds the absolute ratio of its conditional signed term $`2s_A\mathbb E_\mu K_A`$ to $`\mathbb E_\mu B_A`$ by $`(11/5)(\sqrt{5/6})^\ell`$. The extra factor at odd length is covered by $`2\sqrt{4/5}/(5/6)<11/5`$. The circuits of $`C`$ are vertex-disjoint. Conditional independence multiplies these bounds. Integration over the latent bits against the positive denominator measure preserves them. Each circuit has length at least eleven, giving (CS3). In particular the positive operator obtained by composing the convolution with its adjoint has eigenvalues bounded by $`\lambda^{2|C|}`$ outside the constant mode.

There is also a **single-layer** consequence for overlapping circuit constraints. Let $`U`$ be any $`k`$-dimensional subspace of binary even edge sets whose lightest nonzero member has $`d_U`$ edges. Fourier inversion on $`U`$ shows that the probability of *any* prescription of its $`k`$ independent signs differs from $`2^{-k}`$ by at most $`2^{-k}(2^k-1)\lambda^{d_U}`$. Thus every such section is nonzero whenever $`(2^k-1)\lambda^{d_U}<1`$, with no disjointness requirement.

For instance every graph in this girth range has such a subspace with $`k=\lfloor n/1000\rfloor`$ and $`d_U\ge n/20`$ for all sufficiently large $`n=|V(G)|`$. Indeed a uniform $`k`$-subspace of the cycle space contains a fixed nonzero word with probability $`(2^k-1)/(2^r-1)`$. There are at most $`2^{(3n/2)H_2(1/30)}`$ binary edge sets of weight below $`n/20`$, with $`H_2(x)=-x\log_2 x-(1-x)\log_2(1-x)`$. Since $`H_2(1/30)<1/4`$ and $`r=n/2+1`$, the expected number of these nonzero words tends to zero. Also $`2\lambda^{50}<1`$, so the relative error of uniformity on the resulting section decays exponentially in $`n`$. This argument controls the entire distribution of those specified signs on the original single layer.

For $`t`$ independent layers combine the sign classes by addition. With $`n=|V(G)|`$, whenever $`2\lambda^t\le(16n)^{-1/g}/2`$, every class $`x`$ has
```math
                         \nu^{*t}(x)\ge 2^{-r-1}.                        \tag{CS4}
```
Indeed there are at most $`2n\,2^j`$ simple circuits of length $`j`$ by counting nonbacktracking walks. Summing over all sets of circuits, allowing intersections in the upper bound, gives, for $`y=2\lambda^t`$,
```math
 \sum_{C\ne0}|\widehat\nu(C)|^t
    \le \exp\!\left(2n\,\frac{y^g}{1-y}\right)-1<\frac12 .
```
Fourier inversion proves (CS4). It takes $`O(1+\log n/g)`$ layers. A bounded number suffices whenever $`g`$ is bounded below by a fixed positive multiple of $`\log n`$.

The same conclusion holds on **every triangle-free simple cubic graph** with another absolute constant $`\lambda_*<1`$ in place of $`\lambda`$. To check (CS3) in this range, let $`r_A=|2s_A\mathbb E_\mu K_A|/\mathbb E_\mu B_A`$ at the latent bits above. There is $`\lambda_0<1`$ with $`r_A\le\lambda_0^{\ell_A}`$ for $`\ell_A\ge6`$, by (CS2) and the strict finite margins for lengths six through ten. At four or five, $`r_A\le1`$. Fix one designated opposite pair on each square and one consecutive pair on each pentagon. At each such circuit the two bits are distinct, and their target relation gives $`r_A\le1-\kappa`$ for some absolute $`\kappa>0`$ by the strict finite gap away from its zero words.

To estimate a full character, tilt the latent distribution by the positive weight $`\prod_A\mathbb E_\mu B_A`$. Its expectation of $`\prod_A r_A`$ bounds $`|\widehat\nu(C)|`$. Conditional on all outside spins and all other latent bits, either value of one bit has probability at least an absolute $`\alpha_0>0`$ under this tilt. Before the tilt that probability is at least $`(1-a)/2`$. Flipping the bit changes at most two independent endpoint-spin probabilities in the integral for the tilting weight, so the weight ratio is at most $`((1+a)/(1-a))^2`$. Among $`h`$ short circuits choose at least $`h/6`$ with no physical edge between any two of them by greedy selection, since each has at most five such neighbors. One controlling bit of each selected pair can be switched without changing the target events on the others. Dropping the other short factors, bound each selected factor by one minus $`\kappa`$ times its target indicator. Integrating one controlling bit conditionally on all others gives a factor at most $`1-\alpha_0\kappa`$. Iteration bounds the short part by $`(1-\alpha_0\kappa)^{h/6}`$. Its circuits use at most $`5h`$ edges. Taking $`\lambda_*=\max\{\lambda_0,(1-\alpha_0\kappa)^{1/30}\}`$ proves the asserted decay. The same circuit count gives (CS4) with this constant.

Equation (CS4) applies to odd as well as even numbers of layers. An ordinary five-flow requires a single conserved row system with trivial shift.

## Which socket maps preserve conservation

There is an exact obstruction to descending the tensor by a local rule. Allow a different function $`F_{v,e}:(\mathbb F_5^\times)^t\to\mathbb F_5`$ at each socket of the graph. Require conservation at each vertex for **every** tuple of locally conserved nonzero cubic rows. Then necessarily
```math
 F_{v,e}(x)=c_{v,e}+\sum_{i=1}^t a_{v,i}x_i,\qquad
                        \sum_{e\ni v}c_{v,e}=0.                          \tag{CS5}
```
The coefficients $`a_{v,i}`$ are the same at all three sockets of a vertex. Conversely all such functions conserve the rows.

Indeed the characters $`x\mapsto\prod_i x_i^{j_i}`$, $`0\le j_i\le3`$, are a basis of all functions on $`(\mathbb F_5^\times)^t`$ over $`\mathbb F_5`$. The one-coordinate evaluation matrix is an invertible Vandermonde matrix whose $`t`$th tensor power is also invertible. In layer $`i`$ the two ordinary currents equal some $`u_i`$, with exceptional current $`-2u_i`$. For a fixed character put $`z_i=(-2)^{j_i}`$ and $`z_A=\prod_{i\in A}z_i`$. As $`u`$ is arbitrary, independence of the characters shows that its three socket coefficients $`c_1,c_2,c_3`$ must satisfy
```math
                c_1 z_A+c_2 z_B+c_3 z_C=0
```
for every ordered partition $`A,B,C`$ of the layers, allowing empty parts. These parts are the positions of the exceptional currents. For a nonconstant character choose $`i`$ with $`z_i\ne1`$. Put all other layers in $`C`$ and move $`i`$ from $`A`$ to $`B`$. Subtraction gives $`c_1=c_2`$, and permutation of the three sockets gives equality of all three. If their common value is nonzero, putting all layers in one part forces $`\prod_i z_i=-2=3`$. With $`B`$ empty, every subset product $`z_A`$ solves $`X^2+X+3=0`$ over $`\mathbb F_5`$, whose two roots are $`1,3`$. At most one $`z_i`$ can equal three since $`3^2=4`$. Exactly one does, giving precisely a coordinate function. The constant character requires only $`c_1+c_2+c_3=0`$. This proves (CS5). In particular a common socket rule which is nonzero on every input must be a nonzero multiple of one coordinate because any sum of at least two freely chosen nonzero field elements can vanish, using pairs or a triple of sum zero.

Fix particular layer edge signs $`\sigma_{e,i}`$ and require the output always to match ordinarily across edges as well. On $`e=vw`$ the two inputs are $`x_i`$ and $`-\sigma_{e,i}x_i`$. Compatibility for every $`x`$ implies $`c_{w,e}=-c_{v,e}`$ and $`a_{w,i}\sigma_{e,i}=a_{v,i}`$ by independence of the coordinate functions and the constant. On a connected graph, any nonzero coefficient of layer $`i`$ therefore forces its signs to have trivial product on every circuit. If every individual layer is twisted, the only universal socket maps are the constants of an ordinary flow already present. An argument using relations among the rows actually attained on the graph, or using data beyond the individual socket, is still possible. The positive multilayer mass alone leaves the single-layer nonvanishing problem open.
