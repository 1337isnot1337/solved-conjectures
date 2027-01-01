# Frankl's conjecture: repeated bipartite layers with arbitrary within-color interfaces

**Scope.** Restricted host theorem, with uniform conditional rarity. [Lean checks](FORMALIZATION.md) the uniform conditional bound and rare edge. The explicit margin and deficit remain outside Lean. No independent mathematical review or priority claim. Frankl's conjecture remains open in general.

## Statement

Let $`H`$ be any nonempty finite bipartite graph with sides $`L,R`$, with vertex set $`V`$. Let $`J\subseteq V\times V`$ be an arbitrary relation containing every diagonal pair and relating only labels in the same side. In consecutive columns of a strip, join label $`x`$ in the left column to label $`y`$ in the right column exactly when $`(x,y)\in J`$. Within each column use $`H`$, and allow no edges between nonconsecutive columns. The strip may be an induced subgraph of any finite host, with all outside attachments confined to its two end columns.

For every $`z>0`$ there is a fixed label $`x`$ and a fixed margin $`m`$ such that two copies of $`x`$ in adjacent columns at least $`m`$ from the ends each have conditional occupancy at most $`1/2-\eta`$ for some $`\eta>0`$. The conditioning is on any feasible exterior and end-column trace. The law weights an independent dominating set by $`z`$ for each selected strip vertex, and allows arbitrary nonnegative weights on those traces. The label, margin and deficit depend only on $`H,J,z`$. In a bipartite host this proves Frankl's graph condition whenever the strip is long enough, by taking $`z=1`$. The interface can be nonsymmetric and may include every same-side pair, which need not be a Cartesian-product interface.

## The two-column gluing argument

For $`D\subseteq V`$, let $`J^+(D)=\{y:\exists x\in D,(x,y)\in J\}`$ and $`J^-(D)=\{x:\exists y\in D,(x,y)\in J\}`$. A pair $`(A,B)`$ is compatible if $`A,B`$ are independent in $`H`$ and $`J^+(A)\cap B=\varnothing`$. Given compatible $`A,B,C`$ in order, the middle column is dominated exactly when
```math
B\cup N_H(B)\cup J^+(A)\cup J^-(C)=V.
```
A pair is a state if it is compatible, admits at least one independent predecessor compatible with $`A`$ and making $`A`$ dominated, and admits at least one independent successor compatible with $`B`$ and making $`B`$ dominated. These are one-step requirements, so no assertion about extendibility of an entire word is built in. Any pair of consecutive internal columns in a global independent dominating set is a state.

Build a weighted transition matrix as in the Cartesian case: $`(A,B)\to(B,C)`$ if the middle column is dominated, with weight $`z^{|C|}`$. For states $`(A,B),(Y,Z)`$, choose a feasible successor $`C_0`$ of $`(A,B)`$, and extend it to a maximal independent $`C`$ of $`H-J^+(B)`$. Then $`B`$ remains dominated, and $`C`$ is already dominated by $`B,C`$. Choose a feasible predecessor $`X_0`$ of $`(Y,Z)`$, and extend it to a maximal independent $`X`$ of $`H-J^-(Y)`$. Then $`Y`$ remains dominated, and $`X`$ is already dominated by $`X,Y`$. Choose $`W`$ maximal independent in $`H-(J^+(C)\cup J^-(X))`$. It is compatible with $`C,X`$, and its full column is dominated by $`C,W,X`$. The word $`A,B,C,W,X,Y,Z`$ proves five-step positivity exactly as in the Cartesian case: all middle columns are dominated and each intervening pair therefore has the required predecessor and successor. In particular this argument never uses $`J=J^\mathsf T`$.

Fixing the exterior trace and the first three and last three column sets again leaves a walk between the two internal boundary states. The only conditions not tested in the walk concern the already fixed exterior or boundary columns. The weighted bridge ratio for a label filter $`E`$ at distances $`a,b`$ is $`(T^a E T^b)_{s,t}/(T^{a+b})_{s,t}`$. Five-step positivity gives uniform convergence to its stationary Perron marginal $`\pi(E)`$ as $`a,b`$ tend to infinity, and the same convergence holds after averaging boundary data. The argument works for edge or pair filters at any fixed number of successive positions: for a transition event use its filtered transition matrix where the product otherwise uses $`T`$, and divide the limiting expression by the Perron root for that transition.

## Strict rarity

If $`H`$ has an edge, $`(L,\varnothing)`$ is a state: prepend $`R`$ to dominate $`L`$ and append $`R`$ to dominate the empty middle column. These triples are compatible because $`J`$ is color-preserving, and the diagonal covers all required vertices of the opposite-color columns. Thus the limiting probability $`\delta`$ of an empty column is positive. For any edge $`xy`$ of $`H`$, at least one of $`p_x,p_y`$ is at most $`(1-\delta)/2`$. The diagonal of $`J`$ gives an edge on that label across successive columns; both ends converge uniformly to this same $`p_x`$ or $`p_y`$.

If $`H`$ has no edges, then $`V`$ is independent and $`(\varnothing,\varnothing)`$ is a state: prepend and append $`V`$, using diagonal coverage for the two empty columns. It has positive stationary probability. Each label $`x`$ is forbidden from appearing in both consecutive columns by the diagonal entry, so $`2p_x\le 1-\pi_{(\varnothing,\varnothing)}`$. Thus any label works in this case. For both cases, wait until the uniform occupancy errors are at most one quarter of the exhibited stationary deficit to obtain the strict conditional bound.

## An effective margin in terms of the finite state count

Let $`q`$ be the number of states, $`w=|V|`$, $`\alpha=\min(1,z^w)`$, $`M=\max(1,z^w)`$, and $`\varepsilon_0=(\alpha/(qM))^{10}`$. Positive transition weights are between $`\alpha`$ and $`M`$. Since $`T^5`$ is positive, its entries are at least $`\alpha^5`$; the Perron root is at most $`qM`$. For a positive right Perron vector $`u`$, $`\lambda^5 u_j\ge\alpha^5 u_i`$ for all $`i,j`$. Hence the stochastic similarity $`P_{ij}=T_{ij}u_j/(\lambda u_i)`$ satisfies
```math
(P^5)_{ij}=\frac{(T^5)_{ij}u_j}{\lambda^5 u_i}\ge\varepsilon_0 .
```
It follows that each stationary mass is at least $`\varepsilon_0`$. For completeness, $`P^5`$ is the sum of the constant matrix with entries $`\varepsilon_0`$ and a nonnegative matrix with row sums $`1-q\varepsilon_0`$. Thus applying $`P^5`$ contracts total variation distance by at most $`1-q\varepsilon_0`$. At distance $`d`$ every row is within $`(1-q\varepsilon_0)^{\lfloor d/5\rfloor}`$ total variation of stationarity.

For both bridge margins at least $`m`$, put $`\tau=(1-q\varepsilon_0)^{\lfloor m/5\rfloor}`$. If $`\tau\le\varepsilon_0^2/32`$, a bridge event at the cut differs from its stationary probability by at most $`3\tau/(\varepsilon_0-\tau)<\varepsilon_0/4`$. Indeed in the stochastic bridge numerator replace the last transition distribution by its stationary endpoint mass (error at most $`\tau`$), then replace the first cut event probability by its stationary value (error at most $`\tau`$); the bridge denominator differs from the stationary endpoint mass by at most $`\tau`$ and is at least $`\varepsilon_0-\tau`$. The same ratio is obtained from $`P`$ as from $`T`$, since the similarity factors cancel. Thus one can use this explicit margin and $`\eta=\varepsilon_0/4`$ in both cases.

## Literature and limitation

The graph formulation and known unconditional graph classes are from [Bruhn, Charbit, Schaudt and Telle](https://arxiv.org/abs/1212.4175). [Nived J M](https://dmtcs.episciences.org/en/articles/14730/download) studies arbitrary bipartite graph decompositions under a different separator hypothesis. Classical transfer counts for maximal independent sets on grids appear in [Euler, Oleksik and Skupień](https://pldml.icm.edu.pl/articles/30146434.pdf); the present assertion concerns arbitrary repeating interfaces and arbitrary end attachments, with a strict uniform probability bound. Searches found no earlier claim in this exact scope in the checked sources. The theorem places no restriction on counterexamples without the repeated-layer structure.
