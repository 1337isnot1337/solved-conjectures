# Bounded alternating-cycle hardness for two-sided packing lists

**Status:** Complete addendum for the restricted decision problem, not a result on unrestricted Bollobás–Eldridge–Catlin. Direct written audit; no independent review, formal verification, or priority claim.

The [earlier reduction](https://github.com/1337isnot1337/solved-conjectures/blob/1437860bce51450bf166ac1496d8af100e1268d2/research/bec-cycle-list-complexity.md) remains valid when **every nontrivial allowed-list component is an alternating cycle with at most 20 vertices**. Both graphs can still be matchings with isolated vertices. The same fixed-star padding also gives the separate restriction with maximum degrees both equal to the row count and exact BEC degree-product equality.

## Three-bank SAT with at most five occurrences per variable

Start from ordinary 3-SAT, with three literal positions per clause. For each occurrence of an original variable, introduce its own variable copy in the bank of that position. Use the copy with the original literal's sign in the clause.

For each original variable with at least two occurrences, form a cyclic list of its copies, inserting one new copy in a different bank between any consecutive copies in the same bank, including at the wraparound. Require a directed implication from each cyclic entry to the next. A cyclic Boolean sequence satisfying all these implications is constant: any true entry forces every entry to be true, and otherwise every entry is false. An original variable with only one occurrence needs no implications.

Each implication uses two different banks. Write its binary clause as $D$ and replace it by $(D\vee z)\land(D\vee\neg z)$, where $z$ is fresh and belongs to the third bank. This conjunction holds exactly when $D$ holds; each resulting clause contains one literal from each bank. An occurrence copy participates in one original clause and in at most two directed implications, each contributing two occurrences. An inserted cyclic copy occurs at most four times, and a fresh third-bank variable occurs exactly twice. The construction has linear size, preserves satisfiability in both directions, and has the claimed occurrence bound.

## Localize the targets of each list factor

Apply the earlier packing reduction to the resulting $m$ clauses. Keep its distinct rows $\alpha_t,\beta_t$, columns $C_z,D_t$, two available spare columns per distinguished column, and enough spare rows in each blue column. Keep all logical edges and their two false-literal tests on the red side and one on the blue side. Change which targets participate in each alternating cycle:

- In an A-variable block, include only the distinct $C_z$ columns of its clauses.
- In a B-variable block, include only the $D_t$ columns of its clauses.
- In a C-variable blue column, include the $\alpha_t$ rows of its clauses, as before.

Each factor now has between one and five designated targets. Put one private spacer after every designated target in its cyclic sequence; when there is only one designated target, use two spacers so that there are at least three targets in the sequence. With target sequence $p_0,\ldots,p_{q-1}$, source $i$ has the two options $p_i,p_{i+1}$, with indices taken modulo $q$. Here $3\le q\le10$. The component is a single cycle on $2q$ vertices with exactly the two intended perfect matchings. At target $p_j$, the two candidate sources have indices $j$ and $j-1$. Their inactive targets are neighboring spacers. The candidate pairs are disjoint for different designated targets because no two designated positions are adjacent. All other placements are singletons. It is legitimate to reuse spare columns across different red blocks, and spare rows across different blue columns, because those are distinct matching factors.

## Audit of the unchanged collision test

The red edge for clause $t$ still has a B endpoint in row $\beta_t$. The only blue edge endpoint that can occupy that row is the fixed endpoint in $(\beta_t,D_t)$: all moving endpoints in all C columns use A rows and spare rows, while other B rows are distinct. Therefore only the blue edge of clause $t$ can collide, and the collision occurs exactly when the three corresponding literals are false. Localization does not add a possible blue edge endpoint or move the fixed B endpoint. Multiple A occurrences using the same $C_z$ can use the same candidate color without reusing a red vertex, because their rows are distinct. Blue endpoints for different clauses within one $C_z$ are distinct by the disjoint candidate-pair property. The fixed-star padding uses untouched singleton-only columns and adds no new collision.

Thus the constrained problem remains NP-complete under the claimed cycle cap. This sharpens the distinction between the number of independent factors in a collision and the lengths of the factors: the three-factor hardness does not require long matching cycles. No conclusion about unrestricted graph packing follows.

Related source context: [Tovey, bounded-occurrence satisfiability](https://doi.org/10.1016/0166-218X(84)90081-7) concerns an occurrence bound without the three-bank condition; the short reduction above supplies the simultaneous bank condition. [Győri–Kostochka–McConvey–Yager](https://arxiv.org/abs/1501.02488) study a general forbidden-bijection list model, not the independent alternating-cycle factors imposed here. This is a bounded comparison, not a priority claim.
