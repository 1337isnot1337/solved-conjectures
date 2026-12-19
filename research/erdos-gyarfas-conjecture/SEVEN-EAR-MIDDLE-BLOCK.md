# Seven-edge free-port ears are excluded at sharp saturation

**Erdős–Gyárfás, [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296).** Partial theorem, self-audited but not independently reviewed. Not a resolution or priority claim.

Use the shortest conformal four-divisible rim $C$, its witness perfect matching, and its short-ear runs from [the least-cycle argument](LEAST-CONFORMAL-CYCLE-EARS.md). A three-edge alternating exterior ear is short; a free port is a rim vertex not used by a short ear. Write $n=|C|$, $P$ for the next power of two, $t=(P-n)/2$, $m$ for the number of short ears, and $D$ for the sum of the run sizes minus the number of runs. Assume both sharp equalities $m=P/4-1$ and $D=t-1$ from the [five-ear seam supplement](FIVE-EAR-SEAM-BRIDGES.md). Thus exactly two rim sites are uncovered by the disjoint run supports.

**Theorem.** In a finite simple cubic bipartite graph with no power-of-two cycle under these hypotheses, there is no seven-edge alternating exterior ear joining two free ports. For general rim lengths the overlap proof gives a literal $P$-cycle, and the disjoint proof below is uniform. The two small modular boundary lengths in the overlap proof use a finite, independently rerunnable physical certificate.

## Shared middle block: offset reduction

Call the short ear $0-\alpha-\beta-3$, numbering rim sites cyclically. Reverse the rim if needed so that the exterior seven-ear follows $x$ to $\alpha$ in three edges, then $\alpha\beta$, then to $y$ in three edges. The five-edge alternating sub-ears have endpoints $(x,3)$ and $(0,y)$. Whenever an alternating exterior ear has odd length $p$, its two rim closures are conformal, and exactly one is four-divisible. The rim arc in that closure has length at least $n-p$. The complementary arc therefore has length at most $p$ and is congruent to $p$ modulo four. For $p=5$ this leaves arcs of length one or five; for $p=7$ lengths three or seven. In particular

```math
x\in\{-2,2,4,8\},\qquad y\in\{-5,-1,1,5\},\qquad
y-x\equiv\pm3,\pm7\pmod n .
```

For $n\ge24$ there is no wrap in this last comparison (the absolute coordinate difference is at most 13). Reflect the rim and reverse the path, which sends $(x,y)$ to $(3-y,3-x)$. The surviving cases each have a representative with $x=2$, $y=1$, or $`(x,y)\in\{(-2,-5),(-2,5)\}`$. This is read directly from the four candidate coordinates on each side, not from a search over graph orders.

The two outer three-edge pieces have disjoint internal vertices and do not meet any other short-ear block: an exterior matching block touched by a free rim site cannot have both attachment orientations, whereas a short-ear block has both. Every splice below therefore uses fresh interiors except at the intentionally shared $\alpha$ or $\beta$. Extra edges outside the displayed subgraph are irrelevant.

## Shared middle block: the detours

**An inner free site.** If $x=2$, the central short ear is last in its run; otherwise site 2 would be the next short-ear start. In the maximum zigzag path through that run, replace its final three-edge short ear $0$ to $3$ by the path $0\to\alpha\to x\to3$, of lengths one, three, and one. The earlier zigzag never visits the free site 2. The replacement adds exactly two, so the maximum old full-rim splice of length $n+2D=P-2$ becomes $P$. If $y=1$, reflect: the short ear is first, and the new path uses free site 1 before going through $\beta$ to 3. The same calculation applies.

**A free site two steps before the run.** If $x=-2$, the short ear is first in its run because the preceding step-two start would occupy $-2$. Let $k$ be this run size. The part of the run after the first ear can be used without its interior block: follow the rim to the second start, then use the suffix zigzag, or just use the entire rim segment. Compared with the canonical maximum, losing the first ear costs exactly two when $k\ge2$, and zero when $k=1$. These statements follow from the run formula $4k-1$ and the suffix formula $2+(4(k-1)-1)$.

There are only two positions for free site $-2$: the previous run's nearest free site (the seam has one edge), or the first of the two uncovered sites in the seam (the seam has three edges). A two-edge seam would put $-2$ at the occupied previous terminal. There are at least two runs here: the maximal-count equations give $n=P/2+2r$, where $r$ is the number of runs, so $r$ is positive and even.

- If $-2$ is the previous run's free site, take its longest terminal-to-near-free path from [the seam templates](FIVE-EAR-SEAM-BRIDGES.md), one edge longer than the old maximum to its terminal. Then take the four-edge path $x\to\alpha\to0$. In place of the original single seam edge this is an increase of three more. Omitting the first short ear loses at most two, for a net increase of two or four over the old maximum. For an exact increase of two when $k=1$ (net increase four), shorten the previous terminal-to-near-free path by two; that interval always contains the next-shorter value. This gives $P$.
- If $-2$ is uncovered and $y=-5$, the previous terminal is at $-3$, its nearest free site at $-4$, and the only way that $-5$ is free is that the previous run is a singleton. Its starting terminal is $-6$. Start there, go one rim edge to $y$, take the whole seven-ear in reverse to $x$, and then follow the rim via $-1$ to 0. This adds four in place of the old singleton and seam segment, whose maximum is its rim length. Omitting the first short ear of the current run again loses two when $k\ge2$. In the case $k=1$ the gain is four, but both affected runs were singletons. The unchanged runs still have total half-gain $D=t-1\ge1$, so shorten their joint splice by two. In either case the length is $P$.
- If $-2$ is uncovered and $y=5$, then the current run is a singleton, because a next start at 2 would occupy its end 5. The two uncovered sites have both been used on the incoming seam. Therefore $5$ is the next run's nearest free site across a one-edge outgoing seam. Reflect the previous-run case, using the four-edge partial path on the outgoing side and shortening the neighboring longest terminal-to-free path by two as prescribed there.

All the constructions give one simple cycle by replacing a single contiguous rim segment (or two neighboring run supports and their seam), and independently choosing legal paths on the other supports. In particular, no used portion of the short-ear block appears in the truncated run elsewhere.

## Modular boundary certificate

The remaining admissible rim lengths below 24 are 12 and 20: a dyadic rim already violates the hypothesis. The sharp equalities force exactly two runs, with short-ear counts summing to 3 and 7 respectively. The uncovered sites are distributed between the two seams in one of three ways. Thus, after rotating the rim so the first run starts at zero, the [finite certificate](verify_seven_ear_middle_block.py) enumerates all positive ordered run splits, all three seam distributions, each choice of the shared block, and all free endpoints satisfying the full modular filter above. For each of the 222 configurations it exhibits a simple cycle of length 8, 16, or 32 in precisely the subgraph used in the proof: the rim, its short ears, and the two new three-edge pieces. It expands the weighted edges to physically distinct vertices before checking length and simplicity. A cycle using a new piece is found in every row. The same script checks 122 disjoint-ear controls at these two boundary lengths. This is a finite boundary of the uniform offset theorem, not a claim about all graphs of those orders or a substitute for the general argument.

## Middle block disjoint from every short ear

The first and last matching blocks of the new ear touch free ports and thus cannot support short ears. If the middle block also does not support a short ear, the seven-ear is entirely internally disjoint from all short ears. Its allowed short rim arc has length three or seven by the conformal closure calculation. The two seam formulas below give a direct exclusion for every such position.

Use the term **local gain** in half-length units, relative to the entire replaced rim arc. The old maximum $f$ on this arc is the sum of $k-1$ for the runs it covers. The unchanged runs give the full interval $[0,D-f]$. In the following displays it is sufficient to produce new local gain $f+1$; when $f$ is even it also suffices to produce $f+2$, because $D=t-1$ is odd and then $D-f\ge1$. Reduce the unchanged gains by one in the latter case.

A path between a run terminal and its near free site has lengths $1+4a$ for $0\le a\le k$. For $a=0$ this is the rim edge. For positive $a$ restrict to the prefix of $a$ ears: the two disjoint through paths obtained by alternating the forced rim edge and the next short ear together span all $4a+2$ vertices of that prefix; add the end rim edges to make a cycle, then delete the near edge. This gives the desired simple path, supported only on the chosen prefix. The mirror holds at the other end. A path from a run terminal to its far free site has lengths $2k+2a$ for $0\le a\le k$ as in the [seam templates](FIVE-EAR-SEAM-BRIDGES.md). When used from a macro's outside terminal, the near-site choice adds even half-gains $0,2,\ldots,2k$ over its one-edge baseline, and the far-site choice adds every half-gain $0,\ldots,k$ over its $2k$-edge baseline. The intermediate runs, if any, are bypassed completely. Thus all below are literal path splices.

**Three-edge rim arc.** The exhaustive geometries are:

| Free endpoints in the short rim arc | New local gain and old maximum |
| --- | --- |
| Inside a run of size two | Take one rim edge at each end and the seven-ear, giving length nine in place of five; gain two, old maximum one. |
| Two nearest sites across a seam with no uncovered site | Use the two far-site intervals. Replacing three by seven contributes two half-steps, so for sizes $k,l$ the new interval is $[2,2+k+l]$ and $f=k+l-2$. If $f=0$ use gain two, otherwise $f+1$. |
| An uncovered endpoint three steps from the nearest free site of a run (via the other uncovered site) | Use the far-site interval of that run. New local interval $[2,k+2]$; $f=k-1$. If $k=1$ use gain two. |
| An uncovered endpoint two steps from the nearest free site of a singleton and one further step to the far site | Use one rim edge after the seven-ear; gain two, old maximum zero. |

There cannot be two uncovered endpoints on a three-edge arc: within one seam they are adjacent, and across a run the minimum is five. With no uncovered endpoint, the only gaps of length three are an internal size-two gap or the completely empty seam. With one uncovered endpoint the initial gap to a free site is two or three; only the first can be followed by a singleton's one-edge gap. This proves completeness of the table.

**Seven-edge rim arc, no uncovered endpoint.** Between consecutive free sites in runs a full seam with $u$ uncovered vertices contributes $u+3$, while each within-run step has odd length $2k-1$. If the arc is wholly inside a run, its size is four. Take a near-site turn at each end, each supported on an end subrun. Taking altogether two short ears in those turns is possible with disjoint support (their total size may be at most three). It gives local gain four instead of old maximum three. Otherwise there are at most two full seams, with the following possibilities:

| Seam pattern and other contributing gaps | New local gain and old maximum |
| --- | --- |
| Gap three plus within-run steps one and three | Two far-end sites in adjacent runs of sizes one and two. From the macro's outside terminals both are near-site turns. Gain two is possible, old maximum one. |
| Gap four plus one within-run step of length three | From the outside terminal of the size-two run use a near-site turn with gains $0,2,4$; from the other run of size $l$ use its far-site interval $[0,l]$. This gives $[0,l+4]$; $f=l$. |
| Gap five plus two within-run steps of length one | Two near-site turns in singletons; gain two is possible, old maximum zero. |
| Two gaps of length three separated by a singleton's step of length one | Bypass the middle singleton. From the outside terminals use far-site intervals on both flanks, of sizes $k,l$. This gives $[0,k+l]$; $f=k+l-2$. The flanks cannot be the same run: then these would be the only two seams and both have no uncovered site, contrary to the two uncovered sites. |

For a single seam, the indicated supplement of zero, one or two within-run steps exhausts seven by parity; two seams cost at least six with an intervening odd step, so equality forces the fourth row.

**Seven-edge rim arc, at least one uncovered endpoint.** First suppose exactly one endpoint is uncovered. The initial gap to the first free site in a run is two or three. What follows is an odd within-run step and, if needed, a full seam (length at least three). The possible totals of seven are exactly:

| Consecutive free-site gaps after starting at the uncovered site | New local gain and old maximum |
| --- | --- |
| Two, then five inside a size-three run | Use the near-site turn from the other terminal. Local gain four, old maximum two. |
| Two, then one, then three across a seam, then one | Two singleton runs; use the near-site turn in the second, producing gain two, old maximum zero. |
| Three, then one, then three across a seam | The first run is a singleton; use a far-site turn in the second run of size $l$. Gain $l$ is possible, old maximum $l-1$. |
| Two, then one, then four across a seam | The same far-site interval, with the second uncovered site inside the crossed seam. |

Here an arc cannot cross two full seams after entering a run because the cost would exceed seven. All path lengths use the seven-ear in place of the stated seven-edge rim span, so no baseline gain or loss is hidden in the table. If both endpoints are uncovered and seven rim edges apart, the minimal cost through two entire runs is nine; through one run the distance is $2k+3$, requiring a size-two run. Its ordinary maximum splice between the uncovered endpoints has length nine, so that splice together with the internally disjoint seven-ear forms a simple 16-cycle. These possibilities finish the disjoint case.

## A vertex lower bound from routing all free ports

Put $L=n/2$, let $E$ count exterior matching blocks, and let $F=L-m$ be the number of free rim ports on either color. The overlap theorem and the disjoint theorem together imply

```math
2E\ge m+4F-2,\qquad |V(G)|\ge 6L-3m-2.
```

Orient each nonmatching edge in the bipartite graph from left to right, then contract the witness matching on the exterior. Retain each rim attachment as an edge from a distinct source port or to a distinct sink port. Every exterior block has two incoming and two outgoing edges, counting rim attachments. Each short block has precisely one rim source and one rim sink: the least-cycle argument gives uniqueness of the endpoint attachments to any block supporting a three-edge ear. Reserve the direct pairing of these two attachments at every short block. At all blocks pair the remaining incoming and outgoing edges arbitrarily in a bijection. Following that bijection gives edge-disjoint port-to-port routes and a collection of closed directed walks. A source route cannot enter a closed walk, since every edge continuing at an exterior block has a unique paired predecessor. Erase closed subwalks from each open route to get a simple directed path without altering its endpoints; the total number of visits to any one block remains at most two.

Exactly $m$ port routes are the reserved one-block short ears, one for each short block. The other $F$ are free-to-free. A path through $j$ exterior matching blocks lifts to an alternating ear of length $2j+1$. It cannot have just one block because its endpoints are free; the five-ear geometry allows at most one two-block path; and the theorem above excludes three blocks. Hence the free routes use at least $4F-2$ block visits in total. Adding the reserved visits and using the two-visit capacity gives the inequality. The second form follows from $|V(G)|=2L+2E$. This restriction improves the earlier $4L$ bound when $2L>3m+2$; it is not an upper bound on the possible order of a counterexample.

## A nine-edge obstruction to the next extension

The seven-ear theorem cannot be extended to nine by this local scaffold argument alone. For every dyadic $P\ge16$, let $n=P-4$. Set $m=P/4-1$ and $r=P/4-2$, arrange one size-two run and $r-1$ singleton runs with the two uncovered rim sites in seams, as in the [sharp subcubic scaffold](SHARP-SHORT-EAR-SCAFFOLD.md). Here $t=2$ and $D=1$, so both sharp equalities hold. Add a fresh nine-edge ear between the two adjacent free sites of any singleton run. The graph is simple, bipartite, and subcubic. Matching all ear interiors shows that the rim is still conformal.

The modified singleton has exactly two terminal-path lengths, three and eleven. Its internal cycles are the pairwise unions of the three free-to-free paths of lengths one, five, and nine, so their lengths are six, ten and fourteen. All other internal run cycles are two modulo four. Every nonlocal cycle must wind all the way around the ring, and has length in $`\{n,n+2,n+8,n+10\}`$: the size-two support adds zero or two, and the modified singleton adds zero or eight. None is dyadic, and all four-divisible cycles in the ring have length at least $n$. This gives actual dyadic-free scaffolds of unbounded order containing a nine-ear at two free ports. Their degree-two vertices make them obstructions to a transfer argument, not cubic counterexamples.

## Scope and attribution

The result does not force a seven-ear or a matching with the postulated extremal rim. It is a restriction for a subsequent cubic-completion argument; it does not exclude seven-ear endpoints that are already occupied by short ears. A companion restriction at $D=t-1$: an exterior alternating ear of odd length $p$ with $3\le p\le P-n+1$ cannot join adjacent free ports **if none of its blocks supports a short ear**. Its positive half-gain $(p-1)/2$ lies in $[1,t]$, and the ordinary short-run interval supplies the remainder $t-(p-1)/2$. The bypassed edge either lies outside all runs or is the middle edge of a singleton, which can be left on the rim. Free endpoints alone do not imply the disjointness needed for this companion restriction. The overlap theorem above instead handles the specified shared block explicitly.

Broader results have different hypotheses: [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [the odd-order Cayley result](https://arxiv.org/abs/2611.05060). The [December reduction-core preprint](https://www.clawxiv.org/abs/clawxiv.2612.00053) explicitly does not resolve problem 64. A bounded search for shortest conformal rims, alternating ears and dyadic lengths did not show an earlier equivalent theorem or a verified full resolution.
