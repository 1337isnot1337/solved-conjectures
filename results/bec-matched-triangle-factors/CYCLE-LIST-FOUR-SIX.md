# Four- and six-vertex list components in the constrained packing reduction

**Status:** Audited restricted hardness theorem, not a resolution of Bollobás–Eldridge–Catlin. No independent review, formal verification, or priority claim. This extends the [eight-vertex reduction](https://github.com/1337isnot1337/solved-conjectures/blob/e750020773cd3ac0cabc99dfd77a5ce538d9bbd5/research/bec-cycle-list-eight-hardness.md) using its grid/list model and missing-bank singleton convention.

**Theorem.** Simultaneous red-column and blue-row list packing is NP-complete under either restriction:

1. Both edge sets are matchings, and allowed components are singleton edges or alternating cycles on at most six vertices.
2. Red edges form a matching, every blue component is an isolated vertex, an edge, or a two-edge path, and allowed components are singleton edges or alternating cycles on four vertices.

Both have separate padded versions with exact BEC degree-product equality. These are about hard placement lists only.

## Three banks with a one-use exception on the red side

Start with arbitrary 3-SAT. For each clause with literals in positions 1, 2, 3, make a fresh bank-A copy for its first literal, a fresh bank-B copy for its second, and a fresh bank-A copy for its third. For the clause's third position introduce a fresh bank-C variable $z$. Replace the original clause by the conjunction of:

- the ternary clause with its original first and second literal signs on their respective copies, and the positive literal $z$;
- the binary clause with $\neg z$ and the original third literal sign on its copy.

For fixed red-copy values, the two clauses admit a value of $z$ exactly when the original three literals are not all false. Link the copies of each original variable with a directed cyclic chain of implications. Insert a new copy of the opposite bank between any two consecutive copies in the same bank, including the wraparound. A single occurrence needs no chain. All implication clauses are A-B binary clauses, and cyclic implication forces all copies of an original variable to agree. Supply missing banks by forced-false singletons, not free variables. Thus satisfiability is preserved in both directions. Each real A or B variable appears in at most one clause involving a real C variable. Each real C variable appears in exactly two clauses, with opposite signs. The construction is linear in the formula size.

## Share columns for implication clauses

Let $m$ be the number of resulting mixed clauses. Use $s=6m+8$ rows and $L=s+2$ columns as before. Give clause $t$ its own two red rows $\alpha_t,\beta_t$, used in the blocks of its A and B variables or its forced dummies. Reserve one column $C_z$ per real C variable and a **shared** fixed C column for the missing C bank in all implication clauses. On the B side use one shared fixed-row column for all implication clauses and a different shared fixed-row column for the other clauses. The C zone and B zone are disjoint. In any missing-B block the designated B placement is forced.

Consequently each real A block needs at most two designated target columns: at most one real C column, and the shared column for binary implications. Each real B block needs at most two: the two shared B columns. Put each block's designated targets into a two-target swap, padding with a spare column if there is only one target. The allowed graph of a swap is a four-cycle. In either bit there is exactly one color at each target, and each color reaches a given target in exactly one bit. Build the red clause edge out of the corresponding false-test vertices, one in each of its private rows. Thus red edges remain a matching even if the same color serves several clauses. All other placements are singleton edges.

Reserve fixed blue B endpoints at the appropriate shared B columns, each in its own row $\beta_t$. For an implication clause, fix its C endpoint at row $\alpha_t$ in the shared dummy C column. These endpoints are distinct even though they share columns. For each real C column $C_z$, its two clauses prescribe two different A rows, with opposite false bits.

- For conclusion 1 use those two rows and one spare row in a three-target cyclic component, with the spare inserted at the transition from the requested 0 target to the requested 1 target. A target of index $j$ needs source $j$ for bit 0 and source $j-1$ for bit 1. The selected sources differ because the prescribed 0 target is not immediately followed by the prescribed 1 target. It follows that both blue C endpoints are distinct.
- For conclusion 2 use the two designated rows in a two-target swap. The two tests select the same blue C source because the false bits are opposite. Give that source both edges to its corresponding fixed B endpoints, forming one two-edge path. There are no other incident edges. Distinct C columns have disjoint sources and all B endpoints have distinct rows.

Join each chosen blue C endpoint to the B endpoint of its own clause. All moving C sources use exclusively A or spare rows. For the second construction a common C source moves between the two A rows, which is exactly what the opposite tests require.

## Collision audit and equality padding

For a red edge of clause $t$ to collide, its endpoint in row $\beta_t$ must match the unique blue endpoint in that row incident with any blue edge. This is the fixed B endpoint of that clause and it has degree one in both versions, including when two blue edges share their C endpoint. It follows that only the same clause's blue edge can collide. The other red endpoint must reach its specified C column and the appropriate blue C source must reach $\alpha_t$. Therefore the collision is exactly the conjunction of three literal-false tests, including any forced dummy test. Reuse of columns and the shared blue source do not introduce constraints between unrelated clauses. Every truth state is realized by the independent allowed factors and every packing specifies a truth state. The array has polynomial size, and checking the chosen matchings and all edge collisions is polynomial.

The logical construction uses at most $m+3$ designated columns, plus an optional spare for red swaps (reusable across blocks), and uses at most $2m+1$ designated or spare rows. Hence the prescribed dimensions leave four untouched singleton-only columns for the disjoint-star padding of the original reduction. It gives maximum degree $s$ on both sides and $Ls+1=(s+1)^2$. The unpadded four-cycle version has blue maximum degree two. The four-cycle cap is the smallest nontrivial alternating-cycle cap in simple bipartite allowed graphs. Whether one can simultaneously insist on four-cycles and two matchings is not proved here.

## Source comparison

[Győri–Kostochka–McConvey–Yager](https://arxiv.org/abs/1501.02488) use general forbidden pairs for a single bijection; [Puleo](https://doi.org/10.1016/j.ipl.2016.05.005) studies two disjoint matchings in a single bipartite graph with saturation requirements. Neither formulation gives the independent row/column restrictions used here directly. This is a bounded comparison, not a claim of novelty. [Kim–Liu](https://arxiv.org/abs/2612.10346v1) address the unrestricted conjecture asymptotically, not the decision problem in this note.
