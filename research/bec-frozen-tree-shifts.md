# Freezing constrained shifts in heavy red trees

**Status:** Exact-threshold structural partial of Bollobás–Eldridge–Catlin. Direct written self-audit only. No independent review, Lean certification, unrestricted resolution or priority claim.

Use the [heavy-tree palette model](https://github.com/1337isnot1337/solved-conjectures/blob/803dad9b0cf38045ae4dc0b445487d3af71a2852/research/bec-heavy-tree-palette-congestion.md). The original pieces have size L and labels modulo L. In a group, its supplied tree defines the relative-shift variables; each variable has a nonempty allowed set making every red edge on its heavy interface safe.

Fix the shifts on an arbitrary subset of tree edges to allowed values. For every non-tree red edge within the group, substitute the fixed shifts into its path equation. If no free variable remains, require that the fixed choices make its endpoints different in color. Otherwise let $`P_C`$ be the nonempty set of free path variables of that conflict C. Let $`B_e`$ be the number of allowed values for free variable e, and put

~~~math
p_C=\frac1{\max_{e\in P_C}B_e},\qquad
W_e=\sum_{C:e\in P_C}p_C .
~~~

If $`\sum_{e\in P_C} W_e\le1/4`$ for every remaining C, then the group has a proper joint palette. One simpler sufficient condition is $`eKM\le B`$: every test uses at most K free variables, each free variable is used in at most M tests, and each test has at least one variable with at least B choices. In that simpler inequality e denotes the base of natural logarithms. Neither test applies a lower bound on the allowed-set size of a frozen variable.

## Proof

With frozen shifts held constant, sample the free variables independently and uniformly from their allowed sets. The equation for C still has coefficient plus or minus one on every member of $`P_C`$. Condition on all but a free variable of greatest allowed-set size. At most one value of it is bad, proving the probability bound $`p_C`$. The variable dependency graph for the remaining tests uses only their free supports. For event C, the sum of neighboring local-lemma weights $`x_D=2p_D`$ is at most $`2\sum_{e\in P_C}W_e\le1/2`$, and every weight is below one since its own $`p_D`$ occurs in some such sum. The product of all neighbor factors is therefore at least $`1/2`$, proving the asymmetric local-lemma condition. The simpler criterion follows directly from the symmetric variable local lemma, counting closed dependency neighborhoods by KM. All fixed-only tests were already verified, and tree-interface red edges are safe for every allowed shift. This is a proper group palette. Group compression, intergroup relabeling, and the frugal packing bridge then apply exactly as before.

## Exact equality with forced shifts

Use the same 512 nearly equal groups on s original red pieces of size $`L=s+2`$ as in the [heavy-path example](https://github.com/1337isnot1337/solved-conjectures/blob/803dad9b0cf38045ae4dc0b445487d3af71a2852/research/bec-heavy-tree-palette-congestion.md#linear-size-heavy-paths-at-the-exact-threshold). Each group has a path on its pieces. The light edges connect all pairs of pieces in different groups and pairs in the same group at path distance at most 128, using four light edges per selected pair and at most six light edges per vertex across at most three other pieces.

Alternate forced interfaces and diffuse interfaces along every heavy path. At a forced interface choose one safe shift residue not used by its four light edges. Add $`h=s-20`$ whole shift matchings, excluding that safe residue and excluding the at most four shifts occupied by the light edges. There are at least $`L-5`$ available, so this is feasible. There remain at most $`L-1-h=21`$ unsafe residues not covered by these matchings. In each such residue not already occupied by a light edge, add one red edge. Choose these extra edges one at a time with distinct endpoints on either side: a specified shift has L candidate edges and earlier choices forbid at most 40 of them. Thus the safe residue is the only allowed shift, and these extra edges cost at most one additional edge per vertex of this interface.

At a diffuse interface add just two whole shift matchings avoiding its light edges. At least $`L-6`$ shifts are allowed there. Freeze every forced shift. Any non-tree chord has path length at least two and therefore includes at least one diffuse edge. A free path edge is used by at most $`2K(K+1)`$ tests with $`K=128`$, by the path-cut count in the earlier example. The simpler local-lemma test therefore passes for sufficiently large s, although the earlier uniform lower bound on all allowed sets is exactly one and does not certify any nonempty chord family.

These alterations leave the intergroup bound $`6\lceil s/512\rceil<L/32`$ and the frugality bound $`t\le6`$ unchanged. A vertex lies in at most one forced interface and at most one diffuse interface if it lies in a forced one, so the maximum red external degree $`D_*`$ is at most $`h+1+2+6=s-11`$ for large s. Add connected internal circulants of degree $`s-D_*`$ as before. Red is connected, reaches degree s, and has heavy paths of linear length with alternating almost-complete and diffuse interfaces. Take the same clustered blue family of actual maximum degree s and external degree $`d=2\lfloor s/200\rfloor`$, giving $`4edt<s`$ and $`(s+1)^2=Ls+1`$. The supplied palette decomposition still matters; this is not an unrestricted BEC solution.

## Audit and scope

Checked that frozen values enter only the constants in the chord equations, that dependencies through frozen variables are absent, and the count and distinct endpoints of the extra edges on each forced interface. The older shift criterion and standard variable local lemma supply the framework. The claimed gain is a heterogeneous residual support test including forced interfaces, not a priority claim. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and the [strong-coloring comparison](https://github.com/1337isnot1337/solved-conjectures/blob/a3a07960cff55e40927b7459b9dbe75fe1c56b44/research/bec-compressed-prefix-palettes.md#strong-coloring-comparison-and-audit) retain their stated scopes.
