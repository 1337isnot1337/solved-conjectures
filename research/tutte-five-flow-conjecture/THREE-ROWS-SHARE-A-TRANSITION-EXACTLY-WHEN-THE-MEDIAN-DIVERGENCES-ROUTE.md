# Three rows share a transition exactly when the median divergences route

Delete a vertex of a simple cubic graph and call the remaining graph $`H`$, with three terminal neighbors. Orient the edges of $`H`$ arbitrarily. Let $`a,b,c`$ be three nowhere-zero modular five-flows on $`H`$ with arbitrary boundary, written in the integer representatives $`1,2,3,4`$ in the reference directions. Each conserves modulo five at every nonterminal. There is an exact ordinary minimum-cut test for the three rows to occur together among the choices of whole components of **one** transition based at $`a`$. It works when the rows have different integer divergences at arbitrarily many nonterminals. [The transition construction](ALL-FIVE-FLOW-WINDINGS-FROM-EIGHTEEN-TERMINAL-ENDS.md).

At each edge sort $`a_e-1,b_e-1,c_e-1`$ as $`p\le q\le r`$ and put $`h=p+q+r`$. Seek an integer row $`d`$ subject to
```math
 \max\left(0,q+r-3,\left\lceil\frac{h-3}{2}\right\rceil\right)
 \ \le d_e-1\le
 \min\left(3,p+q,\left\lfloor\frac h2\right\rfloor\right).
```
At every **nonterminal** $`v`$ impose $`\partial d(v)=\mathop{\mathrm{med}}(\partial a(v),\partial b(v),\partial c(v))`$, where $`\partial`$ denotes outward integer divergence. Leave the terminal divergences free. **A common transition exists if and only if this bounded transshipment is feasible.** Its constraint matrix is integral, so real feasibility suffices. The criterion is symmetric in all three input rows.

## A proof using the three physical slots

Represent each edge by three positions pointing in its reference direction. In row $`a`$ mark $`a_e-1`$ positions with a bit one. These positions represent backward residual unit arcs and its zero bits represent forward residual arcs. Choosing a subset of arcs to switch replaces the bits by those of a new row. Permuting the three positions independently at each edge allows any assignments of the required bit counts in rows $`b,c`$.

Relative to $`a`$ let $`B,C`$ be the two subsets of switched arcs. For the new bit row $`d`$ obtained by switching $`B\cap C`$, a position changes precisely when both other rows disagree with its initial bit. Thus $`d`$ is the slotwise majority of the three bit rows. For prescribed edge counts $`p_i\in\{p,q,r\}`$ (one count per input row), a majority of size $`m`$ is realizable precisely when
```math
 \sum_i(p_i-m)_+\le3-m,\qquad
 \sum_i(m-p_i)_+\le m .
```
Indeed fill $`\min(p_i,m)`$ of each row's bits in the $`m`$ majority positions, keeping all its required omissions disjoint between rows. Put its remaining bits in the other positions, with no two rows using the same position there. These choices are possible by the two inequalities. Necessity follows because each majority position tolerates at most one missing bit and each other position tolerates at most one present bit. Taking partial sums of the largest and smallest counts gives exactly the displayed integer interval for $`m=d_e-1`$.

At a cubic nonterminal the residual unit arcs consist of seven incidences with one direction and two with the other direction. Their total signed excess is $`5s`$ for $`s=\pm1`$. A conserving switched subset can have integer excess only zero or $`5s`$ there. A common transition must pair each minority port with a majority port of its own pair of membership bits in $`(B,C)`$. All five remaining majority ports must have the same bit pair. Its first and second bits are forced by whether the switched excess of each respective row is $`5s`$. Hence the excess of $`B\cap C`$ is $`5s`$ exactly when both individual excesses are $`5s`$, and is zero otherwise. This says precisely that $`\partial d`$ is the median of the three ordinary divergences.

Conversely, if the prescribed median divergence holds, the excesses of the four bit-pair classes follow by subtracting the excess of the intersection from each of the two individual excesses and from the total by inclusion-exclusion. All four are zero except for the one forced class of excess $`5s`$. Pair minority incidences with distinct majority incidences within their own classes and join the remaining five. Both switched arc sets are unions of components. All of this is local once the single global transshipment has supplied $`d`$.

## A unit-capacity cut on the edges where the choices vary

Put $`A_e=2a_e-5`$ and define $`B_e,C_e`$ analogously, now using capital letters for signed edge currents rather than switched sets. These odd currents take values in $`\{\pm1,\pm3\}`$. At each cubic nonterminal $`\partial A=5\epsilon_A`$ for a sign $`\epsilon_A=\pm1`$, and similarly for the other rows. In fact the outward sum is odd, divisible by five, and has absolute value at most nine.

Replace the bits on the three positions by signs $`2x-1`$. On each edge let $`J_e`$ be the sum of the three positionwise products of the three sign rows. The identity $`2\mathop{\mathrm{maj}}(x,y,z)=x+y+z-xyz`$ for signs shows that the median divergence requirement is equivalent to
```math
 \partial J(v)=5\,\epsilon_A(v)\epsilon_B(v)\epsilon_C(v).
```
Always $`J_e\equiv A_eB_eC_e\bmod4`$. Indeed a row of three signs with $`k`$ minus signs sums to $`3-2k\equiv-(-1)^k\bmod4`$, and negative-count parities add under products.

Call an edge flexible when at least two of $`|A_e|,|B_e|,|C_e|`$ equal one. Equivalently at least two of the original modular currents have canonical magnitude two on this edge. When the edge is flexible **both** odd representatives in $`\{\pm1,\pm3\}`$ of the product residue are attainable. With two nonconstant sign rows, align or separate their exceptional positions. If the third is nonconstant as well, choose all three exceptional positions alike or all distinct. This attains both values. Otherwise two of the three sign rows are constant across the slots, so their two signs times the remaining row sum determine $`J_e`$ uniquely. It follows in particular that independently negating any input row preserves feasibility because the product row and its required divergences change sign.

Write $`F`$ for the flexible edges. Orient each $`e\in F`$ so its product residue is $`1\bmod4`$ and give it initial value $`J^0_e=1`$. Use the forced values on all other edges. Define
```math
 b_v=\frac{\partial J^0(v)-5\epsilon_A(v)\epsilon_B(v)\epsilon_C(v)}4
```
at the nonterminals, reading all signs in the new orientations. This is an integer. Modulo four, the product of three sums of three odd outward entries agrees with the sum of their positionwise products: write each entry as $`1+2h`$ and expand. The same product identity modulo four holds using the exact divergences $`5\epsilon`$. A feasible $`J`$ switches a subset of the arcs of $`F`$ from one to minus three. The exact cut test is consequently
```math
 -|\delta_F^-(S)|\ \le\ \sum_{v\in S} b_v\ \le\ |\delta_F^+(S)|
                    \qquad(S\subseteq V(H)\setminus T),
```
where $`T`$ is the set of three terminals. For sufficiency identify the three free terminals and impose there the negative of the total nonterminal demand. Ordinary integral flow with capacities zero and one gives the switches. A failing shore can be taken connected using only edges of $`F`$ within it, by adding the capacities and demands of its connected components.

## Two distinct physical obstructions at every deleted vertex

In a smallest counterexample, at any deleted vertex take a row $`a`$ with zero terminal residues and two private rows $`b,c`$ whose zero ports are distinct and whose other terminal magnitudes are respectively one and two. Such rows exist because the bridgeless deletion admits a five-flow by minimality, and every edge in a smallest counterexample has a five-flow with that single zero. Scaling the two private rows selects the requested magnitudes. [Deletion and the three-port response](SEVEN-BOUNDARY-VECTORS-IN-EVERY-TWO-DIMENSIONAL-INTEGER-FLOW-SECTION.md). [Private flows in a minimum](FULL-FOUR-PORT-RESPONSE.md).

For **every** such triple the unit-capacity cut test must fail. Otherwise one transition starting at the zero boundary produces two private words on different coordinate-zero lines at different magnitudes. In an unsuccessful transition starting at zero, either one terminal stays zero on every component selection, or the only three nonzero component signatures are, up to coordinate permutation and a common scalar $`t`$, $`t(1,-1,0),t(0,1,-1),t(-1,0,1)`$. The latter permits only one nonzero magnitude in its attainable boundary words. Both alternatives contradict the two supplied private words. This conclusion uses the classification on the actual three terminals. [Failed transition signatures](ALL-FIVE-FLOW-WINDINGS-FROM-EIGHTEEN-TERMINAL-ENDS.md#classification-of-unsuccessful-pairings).

Multiplying all three rows by two preserves the hypotheses and interchanges which physical edges are flexible. Hence the same three rows require a cut failure supported by a connected shore at each scale, with the two connectivities measured in **complementary physical edge sets**. In girth at least five these two witnessing shores must be distinct, even when singletons are allowed.

To check the singleton assertion, orient the three incidences outwards at a fixed spectator just for this test. Independently negate input rows there so their outward positive representatives sum to five. Each then contributes precisely two one-bits in total on the nine positions at the site, with edge counts $`(2,0,0)`$ or $`(0,1,1)`$ up to permutation. Negation preserves the local test by the product formula. Scaling by two and normalizing again exchanges these two types. At one scale, at least two rows therefore use the second type. If they have the same occupied edges, put their bits at identical positions and the majority has the required size two. Otherwise let their bits coincide on their common occupied edge. This supplies one majority position. If the third row has a bit on either of their two exclusive edges, arrange exactly one more coincidence there, avoiding any second coincidence on the other edge. If instead it puts both bits on the common edge, separate the first two bits there and let the third row cover both. Thus at least one of the two scales satisfies both cut inequalities at this vertex.

If the same set of $`s\ge2`$ sites were a connected witness at both scales, it would contain at least $`2(s-1)`$ ordinary edges. Cubicity gives $`s\le4`$, where girth at least five makes its induced graph a forest. More generally, if the two connected witnesses share two distinct sites, their union contains a physical cycle, since the sites are joined inside the witnesses by edge-disjoint paths of the two complementary edge sets. Their union then has at least the girth in vertices. The two failures constrain every choice of the three starting flows. The argument leaves open whether some choice must pass one cut test. [Exact slot, cut and physical transition checks](verify_three_row_median_cuts.py).

## Three private rows fix the terminal divergences of every compatible product

At each deleted vertex of a smallest counterexample, choose a private row for each of its three edges. Scale and order the rows so their signed boundary vectors modulo five are
```math
 A_T=(1,-1,0),\qquad B_T=(0,1,-1),\qquad C_T=(-2,0,2).
```
Here the boundary of a signed current is its outward divergence at the three terminals. Suppose the cut test admits a product $`J`$. **Either the original graph has a five-flow, or the integral terminal divergences of the product are the same for every feasible solution.** In the latter case the residual network of every solution has no directed path between distinct terminals.

To see this, fix slots realizing $`J`$ and choose three independent global signs $`\eta_i`$. The signed current
```math
 M_\eta=\frac{\eta_1 A+\eta_2 B+\eta_3 C-\eta_1\eta_2\eta_3 J}{2}
```
is the sum of the three slotwise majority signs on each edge. Thus every entry is an odd integer of magnitude at most three. Its divergence at every ordinary site is five times the majority of the three signed winding signs there. Consequently $`J`$ and every $`M_\eta`$ are physical nowhere-zero modular flows on the deletion. If any of them has three nonzero terminal residues, reinstating the deleted vertex gives a five-flow.

In a failure, $`j=\partial J|_T\bmod5`$ has a zero coordinate. So does each $`j-u`$, where $`u`$ is one of the four signed sums of the three boundary vectors with an even number of minus signs. Their values in the displayed ordering are
```math
 (-1,0,1),\quad (3,-2,-1),\quad (1,2,-3),\quad (-3,0,3).
```
If the middle coordinate of $`j`$ were nonzero, one of its outer coordinates would vanish. The first and fourth sums would then require its other outer coordinate to equal two distinct residues. Thus $`j=(x,0,-x)`$. The two remaining sums require $`x\in\{1,3\}`$.

In the unit-capacity cut test, a directed residual path from one terminal to another augments the selected flow by one. It changes the two corresponding entries of $`\partial J`$ by four with opposite signs. The two permitted boundary residues differ by two between the outer coordinates and agree at the middle coordinate. No such path can therefore occur in a failure. If two feasible products had different integral terminal divergences, the difference of their selected unit flows would decompose into cycles and at least one path between distinct terminals in the first solution's residual network. This proves the integral assertion. Whether one can always choose the three private rows to admit a residual path, or a signed majority that closes directly, remains open.
