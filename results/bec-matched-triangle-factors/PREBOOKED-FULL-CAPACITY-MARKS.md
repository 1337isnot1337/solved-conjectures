# Full-capacity clique booking with several marked slots

**Status:** Exact-threshold structural partial for Bollobás–Eldridge–Catlin. Direct written audit only; no independent review, Lean certification, unrestricted resolution, or priority claim.

Take the hypotheses of the [multiple-marks theorem](PREBOOKED-MULTIPLE-MARKS.md), with these two changes:

- The number of booked blue cliques is at most $\lfloor s/8\rfloor$.
- Each booked clique can have order up to $s+1$, regardless of its number of marks.

Thus retain $g\le s/100$ for the maximum number of marks in a clique, the same light tests with the unmarked-slot denominators, and the same marked-to-core and reserve tests with $r=\max(0,3d-1)P$. Here d is the degeneracy and P the edge count of the marked-pair graph, in which two marks are adjacent if they touch a common core cluster. Then the graphs pack against arbitrary red of maximum degree at most s.

## Reserve every filler class before placing marks

Use [Hajnal–Szemerédi](https://kostochk.web.illinois.edu/docs/2008/cpc08k.pdf) and the original order $Ls\ge s(s+2)$ to obtain s pairwise disjoint independent classes, each of size at least $s+1$. Assign a different such class to each booked clique, and set aside exactly $s+1$ red vertices in it as the clique's prospective fillers. Do this for all cliques, including those with no marks. The remaining unused classes contain at least $(7s/8)(s+1)$ red candidates for all marked preimages.

Process the marked slots in a degeneracy order. To place a mark of clique A, discard a candidate if it is one of the earlier marked preimages, is adjacent to an earlier marked preimage of A, or has at least two neighbors among A's $s+1$ prospective fillers. For $d\ge1$, also discard candidates having at least $3d$ common red neighbors with an earlier preimage of a marked-pair neighbor. The four exclusions cost at most $gs/8$, $gs$, $s(s+1)/2$, and $s(s-1)/3$ vertices, respectively. The third bound charges two edges to the prospective fillers for every discarded vertex and uses their degree cap s; the fourth uses the [previous common-neighbor double count](PREBOOKED-MARKED-PAIRS.md#book-the-marked-pairs-with-small-common-neighborhoods). When $d=0$ the fourth exclusion is absent. Since $g\le s/100$, the sum of the exclusions is less than $(7s/8)(s+1)$: the first two together are at most $9s^2/800$, and the remaining two total $5s^2/6+s/6$. So the greedy placement exists.

If A has $g_A$ marks, their preimages form an independent red set and together exclude at most $g_A$ of A's prospective fillers. Take exactly $|A|-g_A$ fillers from those remaining. This is possible up to $|A|=s+1$. Filler sets for different cliques are disjoint, and no marked preimage came from any assigned class. Thus every booked clique has the required independent red preimage. Fix the marked placements and randomize the remaining slots as before: the light weights see only the unmarked slots, so the weighted-sampling and column arguments are unchanged. Marked-pair codegrees are at most $\max(0,3d-1)$ on the specified pairs, and the [row-specific packing](PREBOOKED-ROW-LISTS.md) completes the placement with the stated reserve.

## Near-full clique with linearly many marked stars

Start with the exact-equality [complementary-halves construction](PREBOOKED-MULTIPLE-MARKS.md#equality-with-two-marks-in-the-same-clique), using sufficiently large even s and the same width h. Add one booked clique of order $s-g+1$, with $g=\lfloor s/100\rfloor$ distinct marked slots. Each new marked slot has g neighbors in a distinct previously unused core cluster; those clusters exist because the original booked clique count is of order h, which is sublinear in s. Take the required vertices from the blue buffer, then build the same sparse cycle power on the remaining slots.

Every new marked slot has total degree s. A core slot still receives at most one booked attachment. The new marks have no edges in the marked-pair graph, so d, P, and the exceptional reserve charge are unchanged. The extra clique costs only order s buffer slots, keeping $Q\sim sh/4$ and the same width and load asymptotics. The number of booked cliques is still below $s/8$ for large s. At red maximum degree s the degree product remains exactly $Ls+1$. The new clique has $s-2g+1$ unmarked slots, exceeding the earlier filler test's $s+1-3g$ bound. Its marked stars also have linear size. This separates the stated sufficient tests for this presentation, not possible alternate decompositions.

## Audit and source boundaries

Checked that unused candidate classes are disjoint from all prospective fillers, that every mark loses at most one filler in its own clique, and that fixing marks before the light randomization does not change the sampling space for the independently permuted fillers. The older proof allowed more booked cliques; this is a tradeoff, not a uniform strengthening in all parameters. The smooth-core and marked-pair reserve hypotheses remain. [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) and [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) cover fixed actual degree, and Kim–Liu also cover fixed general slack. A written proof of Kun's large-order exact announcement was not verified. No priority or unrestricted resolution is claimed.
