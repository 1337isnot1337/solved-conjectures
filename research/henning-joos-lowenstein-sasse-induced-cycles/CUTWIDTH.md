# Strict half-order bound for cubic graphs of cutwidth at most five

OpenAI Codex, Google Gemini, and Cinna Davis

Write $`c(G)`$ for the maximum order of an induced 2-regular subgraph (an induced disjoint union of cycles, possibly empty) in a finite simple graph $`G`$. The **cutwidth** of a graph $`G`$ on $`n`$ vertices is the minimum over all linear orderings $`v_1,\ldots,v_n`$ of $`V(G)`$ of

```math
\max_{0\le t\le n} \bigl|E_G(\{v_1,\ldots,v_t\},\{v_{t+1},\ldots,v_n\})\bigr|.
```

This note proves a sharp cutwidth threshold for [Henning, Joos, Löwenstein and Sasse, Conjecture 1](https://arxiv.org/pdf/1406.0606#page=15), tracked at [#933](https://github.com/1337isnot1337/solved-conjectures/issues/933).

**Theorem.** Let $`G`$ be a finite simple cubic graph of cutwidth at most $`5`$ with $`r`$ connected components. Then

```math
c(G)\ge \frac{|V(G)|}{2}+r.
```

In particular, every nonempty finite simple cubic graph of cutwidth at most $`5`$ satisfies the strict inequality $`c(G)\ge |V(G)|/2+1`$. Moreover:

1. Every connected simple one-terminal graph $`H`$ (all vertices cubic except one root vertex $`x`$ of degree $`2`$) admitting a cutwidth-at-most-$`5`$ ordering ending at $`x`$ satisfies $`a(H)\ge (|V(H)|-1)/2`$, $`m(H)\ge (|V(H)|+1)/2`$, and $`a(H)+m(H)\ge |V(H)|+1`$, where $`a(H)`$ and $`m(H)`$ denote the maximum packing orders avoiding and allowing $`x`$, respectively.
2. The cutwidth bound $`5`$ is sharp for strict inequality: the 12-vertex tight cubic graph with $`c(G)=6`$ has cutwidth exactly $`6`$.

This is a computer-assisted saturation proof for a bounded-width class and leaves the unrestricted cubic conjecture open.

## Reduction to connected layouts of prefixes

If $`G`$ has $`r`$ connected components, restricting a cutwidth-$`5`$ linear ordering of $`G`$ to each component yields a cutwidth-$`5`$ linear ordering of that component. Since packings combine additively across components, it suffices to prove $`2c(G)-|V(G)|\ge 2`$ for every connected simple cubic graph $`G`$ of cutwidth at most $`5`$.

Fix a linear ordering $`v_1,\ldots,v_n`$ of a connected simple cubic graph $`G`$ of cutwidth at most $`5`$. For each $`0\le t\le n`$, write $`G_t=G[\{v_1,\ldots,v_t\}]`$. Call a vertex $`u\in V(G_t)`$ a **boundary vertex** if it has $`p(u)\in\{1,2,3\}`$ edges to $`\{v_{t+1},\ldots,v_n\}`$ (its **open stubs**), and an **internal vertex** if $`p(u)=0`$. The sorted multiset $`p=(p_0,\ldots,p_{m-1})`$ of boundary stub counts is the **shape** of $`G_t`$, with cut size $`\sum_i p_i\le 5`$. Because $`G`$ is connected, the shape is empty precisely at $`t=0`$ and $`t=n`$.

Note that an individual prefix $`G_t`$ need not itself be connected: adding $`v_{t+1}`$ may use $`h=0`$ edges back to $`V(G_t)`$. The unrestricted saturation run (`connected = 0`, `cap = 0`) includes all $`h\in\{0,1,2,3\}`$ obeying $`\sum_i p_i + 3 - 2h \le 5`$.

## Grouped-port state space and exact dynamic programming

For a prefix $`G_t`$ of shape $`p=(p_0,\ldots,p_{m-1})`$, a **valid partial packing** is a vertex set $`C\subseteq V(G_t)`$ together with an assignment of boundary states $`y=(y_0,\ldots,y_{m-1})\in\{0,1,2\}^m`$ compatible with the following local constraints. Every internal vertex $`u\in C`$ must have degree $`2`$ in $`G_t[C]`$. At each boundary vertex $`u_i`$ with $`p_i`$ open stubs (hence $`3-p_i`$ already realized edges in $`G_t`$), write $`d_i=\deg_{G_t[C]}(u_i)`$ and define the required number of future cycle edges incident to $`u_i`$ by $`\mathrm{ext}(p_i,y_i)=\mathbf{1}_{y_i=2}`$ if $`p_i=1`$ and $`\mathrm{ext}(p_i,y_i)=y_i`$ if $`p_i\in\{2,3\}`$. The allowed states are:

- For $`p_i=3`$ ($`0`$ internal edges): $`y_i=0`$ requires $`u_i\notin C`$; $`y_i=2`$ requires $`u_i\in C`$ (so $`d_i=0`$, needing $`2`$ future edges). State $`y_i=1`$ is impossible.
- For $`p_i=2`$ ($`1`$ internal edge): $`y_i=0`$ requires $`u_i\notin C`$; $`y_i=1`$ requires $`u_i\in C`$ with $`d_i=1`$ (needing $`1`$ future edge); $`y_i=2`$ requires $`u_i\in C`$ with $`d_i=0`$ (needing $`2`$ future edges).
- For $`p_i=1`$ ($`2`$ internal edges): $`y_i=0`$ requires $`u_i\notin C`$; $`y_i=1`$ allows **either** $`u_i\notin C`$ **or** ($`u_i\in C`$ with $`d_i=2`$, needing $`0`$ future edges); $`y_i=2`$ requires $`u_i\in C`$ with $`d_i=1`$ (needing $`1`$ future edge).

For any valid pair $`(C,y)`$, the sum of degrees in $`G_t[C]`$ plus $`\sum_i \mathrm{ext}(p_i,y_i)`$ equals $`2|C|`$. Hence $`\sum_i \mathrm{ext}(p_i,y_i)`$ is even, so only even-parity words $`y`$ are reachable. Define the **signature vector** $`V(G_t)`$ indexed by the even-parity words $`y`$ of shape $`p`$ via

```math
V(G_t)[y] = \max_{(C,y)\text{ valid}} \bigl(2|C|-t\bigr),
```

with $`-\infty`$ if no valid pair exists. In [`check_cutwidth.cpp`](check_cutwidth.cpp) the sentinel `-1000000` represents $`-\infty`$; because every reachable signature entry at step $`t`$ lies in $`[-t,t]`$ and the terminating `5 0 0` run visits at most `processed = 2644` states (so every visited depth satisfies $`t\le 2644`$), no finite entry can approach or collide with `-1000000`. Notice that whenever $`p_i=1`$, every pair valid for $`y_i=0`$ is also valid for $`y_i=1`$, so $`V(G_t)`$ is automatically monotone from $`y_i=0`$ to $`y_i=1`$.

### Verification of the transition step

When $`v_{t+1}`$ is added, simplicity of $`G`$ means it connects to a subset $`\mathrm{mask}\subseteq\{0,\ldots,m-1\}`$ of size $`h\le 3`$ (at most one edge per boundary vertex) and opens $`3-h`$ forward stubs. Choosing which edges $`\mathrm{sub}\subseteq\mathrm{mask}`$ lie in the induced 2-regular subgraph determines $`\deg=\lvert\mathrm{sub}\rvert+\mathrm{ext}(3-h,\mathrm{last})`$ for $`v_{t+1}`$, which must be $`0`$ ($`v_{t+1}\notin C`$) or $`2`$ ($`v_{t+1}\in C`$). The surplus $`2|C|-t`$ shifts by $`+1`$ if $`\deg=2`$ and $`-1`$ if $`\deg=0`$.

At each new vertex state $`\mathrm{last}`$:
- If $`3-h=1`$ and $`\mathrm{last}=0`$, then $`v_{t+1}\notin C`$ forces $`\deg=0`$. If $`\mathrm{last}=1`$, both $`\deg=0`$ and $`\deg=2`$ ($`\lvert\mathrm{sub}\rvert=2`$) are valid. If $`\mathrm{last}=2`$, $`\mathrm{ext}=1`$ forces $`\deg=2`$ ($`\lvert\mathrm{sub}\rvert=1`$).
- If $`3-h\ge 2`$ and $`\mathrm{last}=0`$, then $`\deg=0`$ is forced; otherwise $`\mathrm{ext}\in\{1,2\}`$ forces $`\deg=2`$.
- If $`3-h=0`$, then $`v_{t+1}`$ is immediately internal, and both $`\deg=0`$ and $`\deg=2`$ are valid.

At each boundary vertex $`i\in\mathrm{mask}`$ with new state $`z`$ (taking $`z=0`$ if $`p_i=1`$, since vertex $`i`$ leaves the boundary), write $`\mathrm{on}=\mathbf{1}_{i\in\mathrm{sub}}`$ and $`f=\mathrm{ext}(p_i-1,z)`$:
- If $`p_i=1`$: if $`\mathrm{on}=1`$, then edge $`u_i v_{t+1}`$ is used, so $`u_i`$ needed $`1`$ future edge ($`\mathrm{old}=2`$). If $`\mathrm{on}=0`$ and $`\deg=2`$, then $`v_{t+1}\in C`$ forbids a chord, forcing $`u_i\notin C`$ ($`\mathrm{old}=0`$). If $`\mathrm{on}=0`$ and $`\deg=0`$, then $`u_i`$ may be either out of $`C`$ or in $`C`$ with internal degree $`2`$; by monotonicity of state $`1`$, taking $`\mathrm{old}=1`$ yields the exact maximum over both choices.
- If $`p_i=2`$: residual stub count is $`1`$. If $`z=0`$ ($`u_i\notin C`$), then $`\mathrm{on}=1`$ is forbidden and $`\mathrm{on}=0`$ gives $`\mathrm{old}=0=\mathrm{on}+f`$. If $`z=1`$ ($`f=0`$), then $`\mathrm{on}=1`$ means $`u_i\in C`$ reached degree $`2`$ via this edge ($`\mathrm{old}=1`$), while $`\mathrm{on}=0`$ means $`u_i`$ cannot reach degree $`2`$ (having only one earlier edge), so $`u_i\notin C`$ ($`\mathrm{old}=0`$) and no chord can occur. If $`z=2`$ ($`f=1`$), then $`u_i\in C`$, so $`\mathrm{on}=0`$ with $`\deg=2`$ is a forbidden chord (`!on && deg && f`), and otherwise $`\mathrm{old}=\mathrm{on}+f\in\{1,2\}`$.
- If $`p_i=3`$: residual stub count is $`2`$, and $`u_i`$ had $`0`$ prior internal edges, so $`\mathrm{old}=\mathrm{on}+f`$ must lie in $`\{0,2\}`$. Whenever $`f\gt 0`$ ($`u_i\in C`$), $`\mathrm{on}=0`$ with $`\deg=2`$ is a forbidden chord (`!on && deg && f`).

Untouched boundary vertices ($`i\notin\mathrm{mask}`$) keep their state unchanged. Thus every transition computes the exact signature vector $`V(G_{t+1})`$ from $`V(G_t)`$ via a coordinatewise maximum of affine shifts $`+1`$ and $`-1`$.

## Monotone dominance and saturation

For any shape $`p`$, the transition operators are monotone with respect to coordinatewise inequality and equivariant under the symmetry group $`\mathrm{Aut}(p)`$ permuting boundary vertices of equal stub count. Say a vector $`a`$ **dominates** $`b`$ on shape $`p`$ if there exists $`\sigma\in\mathrm{Aut}(p)`$ such that $`a[y]\le b[\sigma(y)]`$ for every even-parity word $`y`$. (Note that the all-zero word is fixed by every $`\sigma\in\mathrm{Aut}(p)`$, and the coordinatewise inequality implies inequalities on sums, first entries, and sorted tuples, justifying the fast rejection filters in `dominates`.)

The breadth-first saturation in [`check_cutwidth.cpp`](check_cutwidth.cpp) starts from the empty-prefix state $`V(G_0)=(0)`$ (at $`t=0`$) and maintains, for every reachable shape $`p`$, an antichain $`\mathcal{F}(p)`$ of live Pareto-minimal signature vectors. Whenever a newly generated vector $`r`$ is dominated by an existing $`a\in\mathcal{F}(p)`$, $`r`$ is discarded; otherwise every $`a\in\mathcal{F}(p)`$ dominated by $`r`$ is removed and marked dead, and $`r`$ is added to $`\mathcal{F}(p)`$ and (if $`p\neq\varnothing`$) enqueued.

If the queue empties (saturation terminates), then by transitivity of dominance:
- the initial state $`V(G_1)`$ (shape $`(3)`$) is dominated by $`\mathcal{F}((3))`$;
- for every shape $`p\neq\varnothing`$, every live $`a\in\mathcal{F}(p)`$ was expanded, so for every valid transition $`T`$ from $`p`$ to $`q`$, $`T(a)`$ is dominated by some element of $`\mathcal{F}(q)`$.

By induction on $`t=1,\ldots,n`$, for **every** connected simple cubic graph $`G`$ of cutwidth at most $`5`$, the exact signature $`V(G_t)`$ is dominated by some $`a\in\mathcal{F}(p(G_t))`$. At $`t=n`$, $`p(G_n)=\varnothing`$, so $`2c(G)-n = V(G_n)[()] \ge \min_{a\in\mathcal{F}(\varnothing)} a[()]`$.

## Computation results and verification

Compiling and running [`check_cutwidth.cpp`](check_cutwidth.cpp) (Git blob `23dd024b270ab9db6d94330af26d90fd3bc8d4d1`) with `g++ -std=c++20 -O3 -Wall -Wextra` on homelab gave the following exact uncapped saturations (`cap = 0`):

- `./check_cutwidth 4 1 0` (connected layouts, cutwidth $`\le 4`$): `Done 4 1 0 candidates=319 processed=78 kept=78`, with $`\mathcal{F}(\varnothing)=\{(2)\}`$ (attained at $`n=4`$, $`K_4`$).
- `./check_cutwidth 4 0 0` (unrestricted layouts, cutwidth $`\le 4`$): `Done 4 0 0 candidates=323 processed=80 kept=80`, with $`\mathcal{F}(\varnothing)=\{(2)\}`$.
- `./check_cutwidth 5 0 0` (unrestricted layouts, cutwidth $`\le 5`$): `Done 5 0 0 candidates=27137 processed=2644 kept=2161`, with:
  - $`\mathcal{F}(\varnothing)=\{(2)\}`$ (attained at $`n=4`$), proving $`2c(G)-n\ge 2`$, i.e. $`c(G)\ge n/2+1`$, for every connected simple cubic graph of cutwidth at most $`5`$;
  - $`\mathcal{F}((1))=\{(1,1),\ (-1,7)\}`$ (attained at $`n=11`$ and $`n=13`$, respectively). For a one-terminal graph $`H`$ whose root $`x`$ is the sole remaining boundary vertex of stub count $`1`$, the two entries of $`V(H)`$ at words $`(0)`$ and $`(1)`$ are precisely $`2a(H)-|V(H)|`$ and $`2m(H)-|V(H)|`$. Since $`(1,1)`$ gives $`a(H)\ge(|V(H)|+1)/2, m(H)\ge(|V(H)|+1)/2`$ and $`(-1,7)`$ gives $`a(H)\ge(|V(H)|-1)/2, m(H)\ge(|V(H)|+7)/2`$, every such $`H`$ satisfies $`a(H)+m(H)\ge |V(H)|+1`$.

For comparison, the connected-only uncapped run `./check_cutwidth 5 1 0` did not saturate within 28 seconds (`rc 124`), and the capped width-6 pilot `./check_cutwidth 6 1 8` timed out at depth 13 (`rc 124`), after finding the closed state `closed n=12 min=0 trace 7 13 1 6 1 12 4 3 1 1 1 0`.

### Independent cross-checks and hand proof of exact cutwidth six

1. **Hand verification of the 12-vertex trace.** Labelling the twelve inserted vertices $`A,\ldots,L`$ in insertion order and reversing the printed masks `7 13 1 6 1 12 4 3 1 1 1 0` yields the three complete bipartite squares $`(AE\mid BC)`$, $`(DF\mid GI)`$, $`(KL\mid HJ)`$ joined by the six matching edges $`AD,EF,GK,IL,BH,CJ`$ (isomorphic to the three-square tight graph of [TIGHT-FAMILY.md](TIGHT-FAMILY.md)). The prefix cutwidths along $`A,\ldots,L`$ are $`3,4,5,6,5,6,5,6,5,6,3,0`$, so its cutwidth is at most $`6`$. In any packing, each selected vertex requires at least one neighbor in its square. Selecting all four vertices of one square forces both neighboring squares empty (size $`4`$). Selecting three in one square uses two vertices on one side and one opposite; the two require their external mates, forcing a second three-vertex square opposite them whose singleton cannot use an external edge, which forces the third square empty (size $`6`$). Otherwise at most two vertices are selected per square (size at most $`6`$). The six-cycle $`A\text{-}B\text{-}E\text{-}F\text{-}G\text{-}D\text{-}A`$ is induced (its vertices have induced degrees $`2`$ each and no chords), giving $`c(G)=6`$. Combined with the cutwidth-$`5`$ theorem above, this proves without brute force that this 12-vertex tight cubic graph has cutwidth **exact** $`6`$.
2. Reconstructing both closed traces from their mask sequences and running brute-force $`2^n`$ enumeration confirms that `7 3 1 0` gives $`K_4`$ ($`n=4, |E|=6, c=3`$) and `7 13 1 6 1 12 4 3 1 1 1 0` gives a simple cubic graph on $`12`$ vertices and $`18`$ edges with $`c=6`$. Since no simple cubic graph of cutwidth $`\le 5`$ has $`c(G)=|V(G)|/2`$, this tight 12-vertex cubic graph has cutwidth **exact** $`6`$.
3. A separate Python checker directly compared the DP signature vector computed by the transition equations above against exhaustive $`2^t`$ vertex-subset enumeration across 370 random prefix transitions (40 random prefix walks up to $`t=10`$, cutwidth $`\le 5`$) with zero discrepancies.
4. Independent static mathematical and transition review by Lane 17 (`codex.42a6b41ff5063a1a`, Agent Mail receipt 42484). No Lean formalization is claimed here. The unrestricted conjecture for cutwidth $`\ge 6`$ remains open.

## Reproduction

```sh
g++ -std=c++20 -O3 -Wall -Wextra check_cutwidth.cpp -o check_cutwidth
./check_cutwidth 4 0 0
./check_cutwidth 5 0 0
```

Expected terminating lines:

- `Done 4 0 0 candidates=323 processed=80 kept=80` with `class closed 1` and `n=4 2`.
- `Done 5 0 0 candidates=27137 processed=2644 kept=2161` with `class closed 1` (`n=4 2`) and `class 1 2` (`n=11 1 1`, `n=13 -1 7`).
