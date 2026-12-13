# Uniform rectangle: six minimum two-ear costs cannot all be shortest

**Conditional Erdős–Gyárfás progress.** Self-audited, no independent review, priority claim, or resolution.

Assume there is no power-of-two cycle. In the uniform three-edge-arm conformal core and notation of the [rectangular obstruction](RECTANGULAR-EXCHANGE-OBSTRUCTION.md), take $`a=r_{00},b=r_{01},c=r_{10},d=r_{11}`$ and fix two left input ports. It is impossible for all six choices of a destination pair from $`a,b,c,d`$ to admit disjoint exterior ears of minimum total length eighteen. Equivalently, they cannot all have optimum matching cost ten, or eight active exterior blocks. This is a local exclusion on the optimum portfolio, not a lower bound for all core patterns.

Choose optimum matchings $`N_0,N_1,N_2`$ for destination pairs $`ab,bd,ac`$, respectively, minimizing $`|N_0\triangle N_1|+|N_0\triangle N_2|`$ among these triples. Each symmetric difference has just one path (between the replaced ports) and possibly cycles. Each cycle can flip in either direction with no cost change: the two original optima each admit the flip without changing their endpoints, so both cost changes must be nonnegative and they are negatives of one another. Flipping such a cycle in $`N_1`$ or $`N_2`$ would reduce the discrepancy, hence there are no cycle components. Write the resulting paths $`A:a\leadsto d`$ and $`B:b\leadsto c`$.

Each path has half-length six. To see this for $`A`$, the common destination $`b`$ has one exterior neighbor, necessarily an exterior left vertex: a port chord either could not be used or would force its paired input to be matched to $`b`$ in all feasible solutions, contrary to feasibility for all six pairs. That edge is fixed in both optima. Its exterior matching block is active in both packs, and its left vertex is not on the symmetric-difference path. Hence two additional active-block contributions are available beyond the path count. The switch inequality gives a combined count at least $`r+1+\epsilon+2 \ge r+3`$ for half-length $`r`$. The two optima use sixteen blocks in total, so $`r\le13`$; the diagonal core constraints exclude all such values except six. The proof for $`B`$ uses common destination $`a`$. The paths cannot be disjoint, because their lengths twelve each and the two disjoint core column paths of length four each close to a 32-cycle.

Use the directed residual graph with edges of $`N_0`$ directed right-to-left and other edges left-to-right; both $`A,B`$ are directed as written. Give an arc weight equal to minus its matching edge cost if it is an $`N_0`$ arc, and plus its cost otherwise. A directed simple cycle is an admissible single matching flip and has nonnegative weight by optimality. Both return paths have weight zero, because their respective endpoint exchanges preserve cost and there are no other difference components. Cut both at a shared vertex and swap suffixes. The two directed walks now go from $`a`$ to $`c`$ and $`b`$ to $`d`$ and have total length twenty-four and total weight zero. Erase directed simple cycles to make both returns simple. Each resulting directed return flips $`N_0`$ to one of $`bc,ad`$, also optimum cost ten; its weight is thus nonnegative. The discarded cycles likewise have nonnegative weight. Consequently every discarded cycle has weight zero.

At least one cycle was erased. Indeed the column pair $`a,c`$ has core paths of lengths $`4,8,12,14,18`$, and so does $`b,d`$ by symmetry. An exterior column return that participates in two paths of total length twenty-four has half-length at most nine: the minimum possible half-length is three, since one and two close a forbidden cycle with a listed core path. Below or at nine the only half-lengths surviving the individual core tests are three, five and eight. No two of these sum to twelve. Hence the two returns before erasing cycles cannot both already be simple. The column witnesses are listed below.

Any erased simple cycle lies in the union of the directed paths $`A,B`$. It cannot lie in either path alone, and therefore switches paths at some common exterior vertex. The unique incident edge of $`N_0`$ there lies on this directed cycle (at a left vertex it is the unique incoming edge, at a right vertex the unique outgoing edge) and on both original paths. That matching edge is absent from both $`N_1`$ and $`N_2`$. Flip the zero-weight cycle in $`N_0`$. For any removed $`N_0`$ edge on the cycle, at least one of $`N_1,N_2`$ already omits it, so the summed discrepancy does not increase; at the shared matching edge it strictly decreases. Any newly added edge on the directed cycle already belongs to at least one of $`N_1,N_2`$, so it also cannot increase the sum. The flip preserves the $`ab`$ optimum and strictly reduces the chosen discrepancy, a contradiction.

The calculation uses a length-preserving flip on an actual graph cycle; it does not assume every pair of returns can be made disjoint. It rules out just one low-cost portfolio configuration and does not establish an appropriate low-cost portfolio exists.

Column path witnesses for $`r_{00}`$ to $`r_{10}`$:

```text
4: r00 l00 R0 l10 r10
8: r00 L0 r01 l01 R1 l11 r11 L1 r10
12: r00 L0 r01 l01 R1 l21 r21 L2 r20 l20 R0 l10 r10
14: r00 L0 r01 l01 R1 l21 r21 L2 r22 l22 R2 l12 r12 L1 r10
18: r00 L0 r01 l01 R1 l11 r11 L1 r12 l12 R2 l22 r22 L2 r20 l20 R0 l10 r10
```
