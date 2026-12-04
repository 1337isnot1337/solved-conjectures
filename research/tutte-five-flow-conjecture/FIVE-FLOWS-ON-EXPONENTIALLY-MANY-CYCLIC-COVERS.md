# Five-flows on exponentially many cyclic covers of every simple cubic graph

Let $`G`$ be a finite connected simple cubic graph on $`n`$ vertices. Each spanning tree leaves $`r=n/2+1`$ chords. Arbitrarily prescribe one bit on each chord. Regard these as the parities of edge shifts for a cyclic four-sheeted cover, with zero shift on the tree. At least
```math
                 \frac{73}{162}\left(\frac{73}{72}\right)^{n/2}            \tag{EC1}
```
distinct assignments of the remaining chord bits give an actual nowhere-zero $`\mathbb F_5`$ flow upstairs on which the deck generator acts by multiplication by two. This applies to **every** prescribed parity, including the parity of the ordinary graph.

At zero prescribed parity, every nonzero resulting assignment gives a distinct connected double cover with a five-flow reversed by its deck involution. At any nonzero parity, the resulting covers are connected cyclic fourfold refinements of the specified double cover. Forgetting the choice of generator identifies at most two of them over $`G`$. Thus a hypothetical smallest counterexample admits exponentially many flowable connected double covers and exponentially many flowable cyclic refinements of *each* of its connected double covers. The estimate leaves open whether the zero shift itself supports a flow. For sign twists downstairs the appropriate notion is a nowhere-zero flow over an odd-order group on a signed graph. [Beck and Zaslavsky on signed flows](https://arxiv.org/abs/math/0309331). [Earlier comparison for three-edge-supported double covers](FIVE-FLOWS-ON-THREE-EDGE-DOUBLE-COVERS.md).

## Local cubic choices and the parity count

Use $`2`$ as the generator of $`\mathbb F_5^\times`$. Every conserved nonzero outward cubic row has two equal currents $`a`$ and one exceptional current $`-2a=2^{-1}a`$. Choose its exceptional incidence independently at each vertex. Write $`h_v(e)=-1`$ there and $`0`$ at the two others, and initially put $`b_{v,e}=2^{h_v(e)}`$. For an oriented edge $`e=uv`$ define its shift $`k_e\in\mathbb Z/4`$ by $`b_{v,e}=-2^{k_e}b_{u,e}`$. Multiplying the entire row at $`v`$ by a scalar changes the shifts by a gradient. There is a unique normalized shift vector vanishing on the tree, and the scalars attaining it are unique up to a common factor. Its chord values are the full shift class. [Cubic row parametrization](QUADRATIC-SIGN-EQUATIONS-FOR-TWO-EXCEPTIONAL-INCIDENCES.md#the-physical-switch-equations).

The voltage construction is explicit. Use four copies of every vertex, and join $`(u,j)`$ to $`(v,j-k_e)`$, reading sheet indices modulo four. Put $`2^j b_{u,e}`$ on the socket at $`(u,j)`$ using the normalized rows. The two ends now have opposite currents, each vertex is conserved, and increasing the sheet number multiplies every current by two. When all shifts are even, restricting to the component of sheet zero realizes the sign-double-cover statement (for zero shift the components are copies of $`G`$). A chord of odd shift generates the entire deck group. Over a fixed labeled base, two surjective cyclic voltages have the same connected cover only when their induced maps on the fundamental group differ by an automorphism of the deck group.

Let $`N(\tau)`$ count the exceptional-incidence choices whose normalized shifts have prescribed parity $`\tau`$, extended by zero on tree edges. For independent uniform vertex signs $`\sigma_v\in\{\pm1\}`$ set
```math
 t_e=-\frac{(-1)^{\tau_e}}{3},\qquad
 Z(\tau)=\mathbb E_\sigma\prod_{e=uv}(1+t_e\sigma_u\sigma_v).
```
Then
```math
                        N(\tau)=3^n 2^{-r} Z(\tau).                         \tag{EC2}
```
To prove it, use Fourier inversion on the binary space of chord parities. Its characters correspond to the even edge sets $`C`$ of $`G`$, with signs given by their intersections with $`\tau`$. In the character of the shift, each vertex of $`C`$ contributes minus one when its exceptional incidence is among its two $`C`$-edges, plus one otherwise. Its mean is $`-1/3`$. Cubicity makes $`C`$ a union of disjoint cycles with exactly $`|C|`$ vertices. Thus the inversion sum ranges over $`C`$ with weights $`\prod_{e\in C}t_e`$. Expansion of the displayed spin expectation gives precisely this sum, since only even edge sets survive the vertex-sign averages. Every factor in the spin product is positive; in particular every binary prescription occurs.

For any **full** shift vector, at most $`4^{r-1}`$ projective local choices produce it. Indeed the $`r`$ nonzero currents at the tails of the chords have at most $`4^r`$ choices. They determine every remaining current, if any, by successive conservation at leaves of the tree. The last vertex may add an equation. Each compatible choice of exceptional incidences gives exactly four sets of currents on the base sockets by common rescaling. This argument includes the trivial shift, where the last conservation equation is redundant.

The neighboring full shifts can behave differently even when the base flows. A full shift supported on just one edge $`e=uv`$ can never occur. Summing the conserved outward rows cancels all other physical edges, leaving $`(1-2^{k_e})b_{u,e}=0`$, impossible when $`k_e\ne0`$. Thus a prescribed parity supported on a single chord has many realizable full lifts although none is supported on that chord alone.

## Uniform control of the signed correlations

Start with the tree and insert the chords one at a time, using the prescribed signs from (EC2). The tree partition function equals one by its even-edge-set expansion. Adding an edge $`uv`$ multiplies it by $`1+t_{uv}\langle\sigma_u\sigma_v\rangle`$, where the expectation uses the current graph. With zero external fields and couplings of either sign,
```math
 |\langle\sigma_u\sigma_v\rangle|
       \le \sum_{\text{simple paths }P:u\to v}\ \prod_{e\in P}|t_e| .      \tag{EC3}
```

Here is a direct derivation for arbitrary frustration. Allow real external fields, contributing factors $`\exp(H_i\sigma_i)`$, and write $`b_i`$ for half the log ratio of the two one-site probabilities. Pin $`v`$ to either sign. After removing $`u`$, telescope the contributions of its neighbors, changing one neighbor factor at a time from $`1-t_{uw}\sigma_w`$ to $`1+t_{uw}\sigma_w`$. The other neighbor factors set shifted fields in $`G-u`$, identical in the two computations except for the pin at $`v`$. The half log ratio is consequently $`H_u+\sum_w F_{t_{uw}}(b_w)`$ with $`F_t(b)=\mathop{\mathrm{atanh}}(t\tanh b)`$, evaluated at the appropriate cavity fields. The distance $`d(a,b)=\tanh(|a-b|/2)`$ is subadditive under sums. Moreover
```math
                       d(F_t(a),F_t(b))\le |t|\,d(a,b).
```
Indeed $`|F_t'|`$ is even and decreases on the positive half-line, so an interval of fixed length has largest image length when centered at zero. The same bound holds by limits at a pinned site, taking distance one for opposite pins. Recursion deletes each visited vertex, giving the sum in (EC3). At zero external fields the two initial fields at $`u`$ are opposite by spin reversal, so their distance equals the absolute correlation. This argument retains the actual signs of the partition function throughout.

In the graph before adding $`uv`$, the two endpoints are nonadjacent and each has degree at most two. We show
```math
       \sum_{P:u\to v}3^{-|P|}\le\frac8{27}.                              \tag{EC4}
```
Assign two equiprobable slots to the first edge and two forward slots to each later step of a self-avoiding path. Unavailable slots kill the walk. Stop on first hitting $`v`$; the distinct paths give disjoint events of probabilities $`2^{-|P|}`$. Thus the sum is the expected value of $`\lambda^{T}`$ on a finite hit, with $`\lambda=2/3`$ and $`T`$ the hitting time. At each step there is at most one slot reaching $`v`$, by simplicity. Conditional on having no hit before step $`d`$, the remaining weighted contribution is at most $`(3/4)\lambda^d`$: the earliest possible hitting-time distribution with conditional hit probability at most $`1/2`$ takes half the surviving mass at each step starting at $`d`$, and sums to $`\lambda^d/(2-\lambda)`$.

If there is at most one common neighbor, at most one of four two-step choices hits $`v`$ and a one-step hit is impossible. The sum is then at most $`\lambda^2/4+(3/4)(3/4)\lambda^3=5/18`$. If there are two common neighbors and they are adjacent, these four vertices exhaust their component by the degree bounds. There are two paths each of lengths two and three, giving $`8/27`$. If the two common neighbors are nonadjacent, there are two paths of length two and none of length three. The bound is then $`\lambda^2/2+(1/2)(3/4)\lambda^4=8/27`$. This proves (EC4). If $`G`$ has girth $`g`$, a hit must also take at least $`g-1`$ steps, giving the further bound $`(3/4)(2/3)^{g-1}`$.

Consequently every chord factor lies between $`1-a_g`$ and $`1+a_g`$, where
```math
            a_g=\min\{8/81,\ (2/3)^{g-1}/4\}.
```
There are $`r`$ such factors. Dividing the lower bound from (EC2) by the maximum multiplicity $`4^{r-1}`$ proves that the number of full shifts above each binary class is at least
```math
                        4\,3^n 8^{-r}(1-a_g)^r.                           \tag{EC5}
```
Substituting $`1-a_g\ge73/81`$ and $`r=n/2+1`$ gives (EC1).

In particular a linear number of **specified fundamental-cycle coordinates** can be chosen so that every assignment of their remaining sign bits extends, at any given parity. For all sufficiently large $`r`$ there is such a set of at least $`\lfloor r/1024\rfloor`$ chords, or $`\lfloor r/50\rfloor`$ at girth at least eleven. Indeed, a family shattering fewer than $`\lfloor c r\rfloor`$ coordinates has size at most $`\sum_{j\le cr}\binom rj\le\exp(r[-c\log c-(1-c)\log(1-c)])`$. The exponents at $`c=1/1024`$ and $`c=1/50`$ are respectively below $`\log(73/72)`$ and $`\log((9/8)(1-(2/3)^{10}/4))`$. Equation (EC5) exceeds these bounds for large $`r`$, even after discarding the one trivial cover. The chosen coordinates may depend on the spanning tree and on the prescribed parity. [Sauer's shattering bound](https://doi.org/10.1016/0097-3165(72)90019-2).

The [exact verifier](verify_equivariant_cover_counts.py) compares all parity sectors of the complete graph on four vertices, the complete bipartite cubic graph on six and the cube with the spin sum. It checks every full shift against direct tree reconstruction on the first two graphs, including the trivial sector, tests the correlation bounds by rational arithmetic, and verifies opposite socket currents and conservation on the physical four sheets.
