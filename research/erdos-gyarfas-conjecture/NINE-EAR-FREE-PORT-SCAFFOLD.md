# Exact free-port geometry for a single nine-edge ear

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)), written partial theorem.** Self-audited, no independent review or priority claim. The exact classification below is for the short-ear scaffold plus a single added ear, not a solution of the conjecture.

Use the shortest conformal four-divisible rim $C$, witness perfect matching, size-$`k`$ short-ear runs, and free sites from the [ear structure](LEAST-CONFORMAL-CYCLE-EARS.md) and [seven-ear exclusion](SEVEN-EAR-MIDDLE-BLOCK.md). Let $n=|C|$, $P$ be the next dyadic length, $t=(P-n)/2$, $m=P/4-1$, and $D=t-1$. Here both sharp equalities are assumptions. The run count is $r=n/2-P/4$, necessarily positive and even, and exactly two rim sites are uncovered. The **old scaffold** contains the rim and just its short ears. Its only nonlocal cycle lengths lie in $[n,P-2]$; local run cycles are two modulo four, by the [short-ear scaffold theorem](SHARP-SHORT-EAR-SCAFFOLD.md).

Let a nine-edge exterior alternating ear join two free sites, with interior disjoint from every short-ear interior. The endpoint blocks of the ear automatically have this disjointness; it is a separate hypothesis on its internal blocks. By conformal minimality the ear has a rim arc of length $`d\in\{1,5,9\}`$: the other closure uses the four-divisible cycle and must have length at least $n$. These choices are unique in a four-divisible rim because their complementary arcs are three modulo four.

**Result.** The scaffold augmented by this ear has a power-of-two cycle except in the following four families, where that augmented scaffold is in fact dyadic-free:

1. $d=1$ and $n=P-4$.
2. $d=9$ and the permitted arc passes all the way outside one run, joining its two free sites through the other run (which is a singleton); there are exactly two runs.
3. $d=9$, the two endpoints are uncovered, and the arc brackets either a size-three run or two singletons with nothing uncovered between them.
4. $d=9$, exactly one endpoint is uncovered, and the arc bypasses a size-two run before reaching the **near** free site of a second run of size one or two. The gaps before, within, and after the bypassed size-two run are either $(2,3,4)$ or $(3,3,3)$.

In particular there is no five-edge permitted arc for a nine-ear of this type in a dyadic-free graph. The negative conclusions concern the scaffold alone: the actual cubic completion may introduce other cycles, and some negative configurations may fail additional shortest-conformal constraints in that completion.

## An interval test for long disjoint ears

This part applies to any odd ear length $p$ and permitted rim arc length $d\le p$ congruent to $p$ modulo four. Set $\delta=(p-d)/2$, an even number. Suppose the two arc endpoints are uncovered or in distinct runs. Choose the enclosing macro by adding the portions of the endpoint runs up to their outward terminals. The runs strictly between the endpoints of the ear are bypassed. Outside the macro, untouched runs contribute every half-gain from zero up to their ordinary total $U$. At a run of size $k$ whose free endpoint is *near* its outward terminal, the turn lengths are $1+4a$ for $0\le a\le k$. If it is *far*, the path lengths are $2k+2a$ for $0\le a\le k$. An uncovered endpoint adds neither length nor choices. These templates and their physical disjointness appear in the [seam and seven-ear notes](FIVE-EAR-SEAM-BRIDGES.md). The spans outside the ear itself have unchanged baselines. Thus the following set of half-gains is realized by simple cycles:

```math
[\delta,\delta+W]+\{0,2,\ldots,2K\},\qquad
W=U+\sum_{\text{far ends}}k,\quad K=\sum_{\text{near ends}}k .
```

If $W>0$, the integer sum is the full interval through $\delta+W+2K$; if $W=0$, it is the even interval through that endpoint. Since $t$ is even, in either case $\delta\le t\le\delta+W+2K$ suffices. This statement does not silently count the ordinary gains of bypassed runs. For an arc within a single run between its free sites, the two near-side turns can be supported on disjoint end subruns with sizes $a,b$ whenever $a+b\le k-1$. They produce even half-gains through $2(k-1)$ before adding $\delta$ and the untouched gains. When both ports belong to the same run but the permitted arc lies outside that run, the two-turn construction is not used; see family 2 below.

For convenient comparison, put $f=\sum(k-1)$ over all runs in the macro. Restoring local half-gain $f+1$ gives $P$ with every outside run at its ordinary maximum; local gain $f+2$ also works when $f$ is even, since then $D-f$ is odd and positive and can be shortened by one.

## The cases that force a dyadic cycle

**Arc one.** Its bypassed edge lies outside the runs or between the free sites of a singleton. The extra half-gain is four without reducing $D$, so the target is realized whenever $t\ge4$.

**Arc five.** The six gap geometries of the [five-ear note](FIVE-EAR-SEAM-BRIDGES.md) exhaust the choices. Here $\delta=2$. The gains below use the preceding test; they are relative to the ordinary rim macro.

| Geometry | New local gains available | Old $f$ |
| --- | --- | --- |
| Internal size-three run | $2,4,6$ | $2$ |
| Full inter-run gap of five, near ports of sizes $k,l$ | $[2,2+k+l]$ | $k+l-2$ |
| Full gap four plus a singleton step, other run size $l$ | $[2,l+4]$ | $l-1$ |
| Full gap three plus a singleton step at each end | $2,4,6$ | $0$ |
| One uncovered endpoint, a two-step gap plus size-two internal step | At least $2$ | $1$ |
| Both uncovered sites around a singleton | $2$ | $0$ |

In each row the appropriate $f+1$ or $f+2$ is available.

**Arc nine with no uncovered endpoint.** Between successive free sites, a full seam gap is $3+u$ with $u$ uncovered sites, and each step inside a run is odd, $2k-1$. At most two whole seam gaps are possible. If there is no seam, the size is five, $f=4$ and two disjoint end turns with total size three give gain six. If there is one seam, its gap is three, four, or five. The remaining within-run lengths are respectively $(1,5),(3,3),(5,1)$; a single five; or $(1,3),(3,1)$. In the two-step cases both ends are near their outward terminals, and even gains include the needed $f+1$ or $f+2$. In the single-five case the size-three run supplies near gains $0,2,4,6$, and the opposite run of size $l$ supplies far gains $[0,l]$, giving $[0,l+6]$ against old $f=l+1$.

With two seam gaps, the only arrangements are listed below. The fourth column refers to distinct flanks; the repeated-flank case is treated separately.

| Seam gaps | Internal run size | Additional within-run steps at the flanks | Available local gains |
| --- | --- | --- | --- |
| $3,3$ | two | none | $[0,k+l]$, old $f=k+l-1$ |
| $3,3$ | one | one on each side | $0,2,4$ available, old $f=0$ |
| $3,4$ in either order | one | one at one flank | $[0,l+2]$ with far-choice flank size $l$, old $f=l-1$ |
| $3,5$ in either order, or $4,4$ | one | none | $[0,k+l]$, old $f=k+l-2$ |

The table exhausts the two-gap case because the middle odd step is at least one. If the flanks coincide, there are two runs, all uncovered sites are in these two seams, and only the last row applies.

**Arc nine with exactly one uncovered endpoint.** Traverse from the uncovered endpoint. The first gap is two or three. With no full seam further along the arc, the only possibility is two followed by seven (size four); take the terminal turn of half-gain four versus old $f=3$. If one full seam follows, there must be at least one within-run step first. Its gap sequence is one of $(2,3,4)$, $(3,3,3)$, $(2,1,3,3)$, or $(2,3,3,1)$. Two more full seams would cost at least ten. In the last two patterns, the endpoint is the second free site encountered in its run, hence it is near the macro's outward terminal. The first run is skipped; the second runs a near-side turn at that outward terminal. The sizes are one and two, so the near choices include the needed gain two versus old $f=1$.

In the first two patterns a size-two run is skipped, and the target free site in the final run of size $l$ is the near site. The cycle formed on the bypass side by the nine-ear and the route to that site has length $20+4a$ for every $0\le a\le l$: take the size-two maximum, adding two edges to the old nine-edge span, and a near-site turn. It therefore contains length 32 if $l\ge3$, regardless of the next dyadic $P$. Otherwise this is family 4.

**Arc nine with both endpoints uncovered.** They are in different seams; the initial and final gaps are both two. Between them there is either one size-three run (its within-run length is five), or one within-run step of one on each side of an empty seam of gap three. These exhaust the possibilities and give family 3.

## Why the four surviving geometries really can miss every dyadic length

The following checks analyze all simple paths between the ear endpoints in the **old** scaffold. Adding the fresh ear creates no other new cycles. One of the ordinary paths along each side always exists, so the cases are not failures of reachability.

1. **Adjacent and $t=2$.** An adjacent free pair is either the middle edge of a singleton or the two adjacent uncovered sites. In the former case local new cycles have lengths 10 or 14; in the latter case one local cycle of length 10 is added. All routes winding around the ring and using the ear add eight beyond the ordinary length $n$ or $n+2$, because the rest of the short-ear supports is unchanged. These are $P+4,P+6$, both below $2P$ and above $P$.
2. **Repeated flank.** Let the outer run size be $k$, so $n=2k+8$ and $P=4k+8$ by the sharp count. A path between its two free sites entirely within the run has length in $[2k-1,4k+1]$ and cannot have length $4k-1$. The latter hole was proved in the [circular seam scaffold audit](FIVE-EAR-SEAM-BRIDGES.md). Thus after adding nine these cycles range from $n$ up to $P+2$, but miss $P$. Any other path between the free sites uses the outer terminal-to-terminal connection of length seven (the two seams and the singleton). Its two pieces in the big run are either two same-side turns or a cross-pair of through paths. Same-side turns have lengths one modulo four: appending their unused one-edge rim link gives an internal run cycle. This yields a cycle of length two modulo four after adding seven and nine. In the cross-pair, the two through paths are forced by the two left ports $0,1$: one must take the first short ear and the other the next rim edge, then iterate. They span the run and have total length $4k$; hence the new cycle is $P+8$, not dyadic. This also shows that the scaffold has no even four-divisible cycle shorter than its conformal rim.
3. **Two uncovered endpoints.** Each has degree two in the old scaffold. Between them one side contains either one size-three run with gain up to two or two singletons with gain zero; the other side is the rest of the ring. Any path must choose a side and cannot switch except at an endpoint. The first side gives lengths 18,20,22 at most after adding nine; the second gives the ordinary long-cycle interval with the skipped gain removed, still contained in $[n,P-2]$.
4. **One uncovered endpoint.** A path from the uncovered site must enter the final run from one of its two terminals. The bypass side gives lengths $18+4a$ and $20+4a$ for $0\le a\le l$, where $l\le2$. It has no dyadic length. The complementary side has ordinary half-gain at most $D-l$ outside the final run (remove the skipped size-two gain and the final run's ordinary gain), plus at most $l$ for the far-site terminal path in the final run. Thus its new cycles are in $[n,P-2]$. These $l$ bounds are exact: any far-site path starts and ends at the same bipartite color and so uses at most $4l+1$ of the $4l+2$ vertices; and any near-site path forms a cycle with the one-edge rim link unless it is that edge itself.

The result is a geometric obstruction and a reproduction target for future cubic completion work. The [replay](verify_nine_ear_scaffold.py) explicitly enumerates old paths for small exhaustive layouts and deterministic additional layouts, checking 4,648 fixtures in total, including 3,792 forced cases with physical witnesses and 856 dyadic-free exceptions.

## The exceptional scaffolds retain their least conformal rim

In every exception the added ear's even set of interior vertices can be matched along the ear. Together with the short-ear interior matchings, this keeps the original rim conformal. The exception analysis already excludes shorter four-divisible cycles for families 1 and 2, and for family 3 when the arc covers two singletons. The only remaining possible shorter four-divisible cycles are the near-side cycles in family 3 with a size-three run (length 20), and the bypass-side cycles in family 4 of lengths $20+4a$. In each case, such a cycle must take a terminal path in the skipped run that is exactly two edges longer than its rim segment: the size-three path in family 3, and the size-two path in family 4.

Compress each short ear to a weighted edge of length three. Because each edge's weight is its absolute rim displacement, a terminal path exceeding its rim span by two has exactly one backward unit step, which is a rim edge. The previous step must be a forward short ear into the upper endpoint (otherwise the lower endpoint would already have been visited); the next step must be a forward short ear out of the lower endpoint (the reverse rim edge would repeat a vertex). In a size-two or size-three run this selects two consecutive short ears and no other short ear can participate without a second backward step. Thus the path omits the free site at the start-side of this pair if it starts with the first ear, or the free site at the end-side if it ends with the last ear. In the size-three case either the first or last ear belongs to the pair, and in the size-two case both do. The omitted free site has both rim neighbors in the path. It has degree two in the augmented scaffold: it is not an endpoint of the nine-ear. It is therefore isolated after removing the cycle. That cycle is not conformal. No exception gives a shorter conformal four-divisible cycle on the scaffold. The same isolation need not survive cubic completion, which is precisely the remaining gap.

### The adjacent exception is not bounded in multiplicity

In family 1 the equations give one size-two run and all other runs singletons. Insert separate nine-ears between the free sites in **every** singleton run, with disjoint fresh interiors. The number of such ears is $r-1=P/4-3$, unbounded. The same local calculation gives only lengths six, ten, and fourteen inside any modified singleton. Every winding cycle has length $n+8b+a$ with $`a\in\{0,2\}`$, where $b$ counts the modified singletons traversed using their long path. Since $n=P-4\equiv4\pmod 8$, these lengths are four or six modulo eight and cannot be dyadic at or above eight. The rim remains shortest four-divisible and conformal. This shows why the restriction $t\ge4$ in the routing bound cannot be dropped by merely limiting the number of adjacent disjoint nine-ears on the scaffold. It does not construct a cubic counterexample.

## Routing consequence and what is still missing

In a hypothetical cubic counterexample under the same sharp hypotheses, use the [reserved short-block routing](SEVEN-EAR-MIDDLE-BLOCK.md). Let $E$ be the number of exterior matching blocks, $F=n/2-m$ the number of free sources (also sinks), and let $s$ count free routes with four exterior blocks that use at least one short-ear block. If $t\ge4$, the disjoint nine-ear classification gives

```math
2E\ge m+5F-6-s.
```

Indeed, at most one free route uses just two blocks (a five-ear), and none uses one or three. Apart from the $s$ shared nine-ears, a four-block route must be an exceptional disjoint nine-ear. The adjacent exception is unavailable when $t\ge4$. At most two reserved-routing paths can use uncovered sites (there are only two sites), so the two uncovered exception families together account for at most two paths. The repeated-flank family accounts for at most one path since there is only one possible nonsingleton run in that geometry and each free port is used once. Compared with five block visits per free route, subtract at most three for the five-ear and at most $3+s$ for the nine-ears. Add the $m$ reserved visits and use the two-visit capacity at each exterior block. The bound does not assert $s=0$: controlling shared nine-ears remains necessary, and the supplied examples do not give cubic completions.

## Relation to published work

The unrestricted problem is [Erdős problem 64](https://www.erdosproblems.com/64), from [Erdős's original paper](https://doi.org/10.1016/S0012-365X(96)00173-2). [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594) and the recent [MathLab's December 10 manuscript, with Chengyi Fang listed as research sponsor](https://hexagonmath.org/pdf/2612.01080v1) have different partial scopes (counterexample structure and small orders; covers and low pathwidth, respectively). Neither supplies this rim classification or a general resolution. This is a bounded source check and does not establish priority.
