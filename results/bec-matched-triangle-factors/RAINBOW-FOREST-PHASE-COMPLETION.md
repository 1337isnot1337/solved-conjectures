# A forest certificate for linked BEC palette cacti

**Status:** Constructive structural partial for prescribed palettes. Written self-audit only. No independent review, Lean, unrestricted resolution, or priority claim.

Apply the [cactus phase test](PRESCRIBED-CACTUS-PHASE-COMPLETION.md) for four shifts. Assume the affine phase equations are consistent. For its exact signed not-all-equal formula, discard clauses containing both signs of one variable, since those clauses are automatically satisfied. Collapse repeated uses of the same signed variable within a remaining clause. If a clause has just one distinct variable after this operation then it is unsatisfiable. For each other clause i let $`V_i`$ be its set of free affine components, now with one sign per variable in that clause.

**Forest criterion.** If every nonempty subfamily J satisfies
$`\left|\bigcup_{i\in J}V_i\right|\ge |J|+1`$,
then the phases can be completed and the usual palette bridge applies whenever its graph assumptions hold. The criterion is polynomial-time testable and yields an assignment for arbitrary signs, with no bound on the number of cycle positions touched by one affine component.

## Proof and algorithm

On the free variables form a multigraph with one copy of every pair of distinct vertices in $`V_i`$ for every clause i. Give that copy the color i, so two clauses using the same pair have different parallel edges. A selection of one edge of every color that forms a forest suffices. On each selected edge demand that the two corresponding literals differ. This is one binary difference equation, whose right-hand side is determined by the two signs. The equations are simultaneously soluble on a forest by propagation from a root in each component. Every retained clause then has a pair of opposite literal values; the discarded tautologies need no condition.

For a subfamily J, let H be the union of all its colored cliques. Ignore unused variables. Each clause is contained in one connected component of H because its own clique is connected. In a component on W, the collected clauses there have union W, so the assumed inequality gives that the number of those clauses is at most $`|W|-1`$. The graphic matroid rank of their union is $`|W|-1`$. Sum over components to get rank at least $`|J|`$ for the union of the colors in J. Rado's independent representative theorem now gives a rainbow forest. Conversely, a rainbow forest restricted to the edges of J has $`|J|`$ edges on at most $`\left|\bigcup_{i\in J}V_i\right|`$ vertices and at least one tree component. Therefore the inequality is necessary **for the forest certificate**, not for phase feasibility.

One can find the forest by polynomial matroid intersection on the edge copies, with graphic independence and at most one edge per clause. There are at most quadratically many copies per clause. Alternatively the rank inequalities can be tested with ordinary bipartite matching alone: for each free variable, delete it from the clause-variable incidence graph and ask whether a matching covers all clauses. The stated inequality ensures Hall's condition after each deletion. Conversely for any nonempty J delete some variable from its nonempty union; Hall in that graph implies the original union exceeds the number of clauses by at least one. Once the forest is obtained, lift the phases using the cactus phase test.

## Exact-threshold example beyond the two-incidence rule

For any $`m\ge3`$ take the m clauses on sets $`\{h,v_i,v_{i+1}\}`$, with indices cyclic and all $`v_i`$ distinct. A nonempty set of J clauses uses at least $`|J|`$ vertices of the ordinary cycle on the v's, since its corresponding cycle edges induce a graph of maximum degree two. The additional variable h gives the required one-unit reserve. Every v is used twice and h is used m times; no clause has a private variable. Arbitrary signs work.

Realize a clause as a nonlinear triangle with missing residue zero on all edges. Use distinct vertices for its three literal positions and connect all occurrences of each variable by a path of parity-coset constraints, adjusting the cosets to implement their prescribed signs. Give every affine relation and nonlinear edge fresh subdivided interiors as in the [four-shift exact-threshold realization](PALETTE-FEASIBILITY-HARDNESS.md#realization-at-the-exact-bec-degree-product). Then the free affine variables and clauses are exactly those stated above, and the exact degree-product packing follows from the forest certificate. The two-incidence rule cannot certify these examples when m exceeds two.

## Sources and audit

This is an application of Rado's independent transversal theorem (stated in [Welsh's original paper on transversal theory](https://doi.org/10.4153/CJM-1969-145-0)) and the hyperforest criterion of Lorea as developed by [Frank, Király and Kriesell](https://doi.org/10.1016/S0166-218X(02)00463-8). No novelty is asserted for either combinatorial ingredient. The scope is the phase reduction and its specific constructive use in the BEC palette model. The audit checked repeated or opposite literal signs, edge copies, graphic rank component by component, both directions of the forest-certificate condition, and the degree-product example. This does not resolve unrestricted BEC, and no independent review or priority is claimed.
