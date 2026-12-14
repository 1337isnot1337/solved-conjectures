# Shared eleven-edge ears on the sharp rim

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)), structural partial theorem.** Direct written self-audit and supplemental finite replay; no independent review, priority claim, or resolution of the conjecture.

Use the least conformal four-divisible rim $C$, its witness matching, and its runs of three-edge exterior alternating ears (“short ears”) from the [least-cycle argument](LEAST-CONFORMAL-CYCLE-EARS.md). Put $n=|C|$, let $P$ be the next dyadic length, and let $t=(P-n)/2$. Assume both sharp equalities: the short-ear count is $m=P/4-1$ and the ordinary half-gain is $D=t-1$. In particular $r=n/2-P/4$ is positive and even, and exactly two rim sites are not covered by the runs. A free port is a rim site that is not an endpoint of a short ear.

**Theorem.** Suppose a free-to-free eleven-edge exterior alternating ear shares a matching block with a short ear. It forces a dyadic cycle unless the following geometry holds, up to reversal and reflection. We have $t=2$; the only shared block is the second block along the eleven-ear; its short ear starts the unique size-two run; both uncovered sites lie immediately before that run; and the eleven-ear goes from the first uncovered site to the first run free site. In this exceptional geometry the actual augmented subcubic scaffold is dyadic-free and retains its shortest conformal four-divisible rim for every $P\ge16$. The exception is not a cubic counterexample.

In the routed cubic exterior, for $t\ge4$ the conclusion and the [disjoint eleven-ear theorem](ELEVEN-EAR-FREE-PORT-SCAFFOLD.md) imply the stronger bound

```math
2E\ge m+6F-6,\qquad |V(G)|\ge 8L-5m-6,
\quad L=n/2,\quad F=L-m ,
```

where $E$ counts the exterior matching blocks. With at least four runs the same bounds hold with the terminal subtraction six replaced by four.

## Setup and an arbitrary-length entry gate

Index the matching blocks of the eleven-ear by $0,1,2,3,4$ in traversal order. The two outer blocks cannot support short ears because the ear endpoints are free. A shared internal block has its short-ear path $u-\alpha-\beta-v$, ordered by the direction of the alternating ear. A sub-ear from a rim source at block $i$ to a rim sink at block $j$ has length $2(j-i)+3$. Its permitted rim arc has at most that length and is congruent to it modulo four: the other closure is conformal and four-divisible, so it has length at least $n$.

Whenever **block 1** is shared, reflect and rotate so that its short-ear rim sites are 0 and 3. With $x$ the initial free site, the prefix gives $`x\in\{-2,2,4,8\}`$ modulo $n$. The following claims are uniform for $n\ge36$, and do not use any block after block 1. If $x=2$, use $0\to\alpha\to x\to3$ as in the [nine-ear overlap proof](NINE-EAR-SHARED-BLOCK-EXCLUSION.md); it adds two to the canonical run path. If $x=4$, the four-edge partial path $x\to\alpha\to0$ plus the four-edge rim return gives an 8-cycle. If $x=-2$ and the preceding seam is empty, the [same near-port splice](NINE-EAR-SHARED-BLOCK-EXCLUSION.md) adds exactly two to the maximal ordinary path, using only $x\to\alpha\to0$ and a truncated central short-ear run. If $x=8$ and the block's short ear is not the first of its run, the preceding short ear joins $-2$ to 1. The cycle uses rim $-2$ to 0, $0\to\alpha\to8$, rim 8 back to 1, and the preceding short ear back to $-2$, for length 16.

Thus either **(U)** $x=-2$ is the first of the two uncovered sites just before the first short ear of its run, or **(F)** $x=8$ and the shared short ear is first. This inlet restriction also applies to any longer ear at the same matching-block position. The mirrored outlet restriction applies at block 3 of an eleven-ear. If both outer internal blocks are shared, they cannot both have type U: they would consume the two slack sites in the same three-edge seam, giving adjacent free endpoints, whose permitted arc would have to be $n-1>11$.

For $n\ge36$, the allowed coordinate tests below can be read as ordinary integer distances, not additional modular matches. For example, among all the maximum distances used in the prefix, suffix and interior tests, each represented difference plus its permitted length cap is at most 28. The modular boundary is handled explicitly at the end.

## Exactly one shared block, at an outer internal slot

By reversal use slot 1. In the coordinates above, the nine-edge sub-ear from 0 to $y$ requires $`y\in\{-9,-5,-1,1,5,9\}`$, and $|x-y|$ must be 3, 7, or 11. Thus the rows are:

| $x$ | possible $y$ |
| --- | --- |
| $-2$ (type U) | $-9,-5,1,5,9$ |
| $8$ (type F) | $1,5$ |

The suffix from $\beta$ to $y$ has seven edges and is fresh except at $\beta,y$. Write $k$ for the central run's size. After excluding its first short ear one can use the straight rim to the second start and then its suffix run; the ordinary half-gain interval for that truncated part is $[0,\max(0,k-2)]$.

**Type U.** Both uncovered sites are before the central run. If $y=-5$, the eight rim edges from $y$ to 3 and the eight-edge suffix via $\beta$ give a 16-cycle. If $y=5$, the central run must be a singleton (otherwise site 5 is occupied by the next short ear). Using $x\to\alpha\to0$ instead of two rim edges adds two with no loss in the singleton.

For $y=-9$, either it is the far free site of the preceding size-three run, or the far free site of an earlier singleton with one intervening singleton. To check this, the preceding terminal is $-3$; its nearest free site is $-4$, its far free site is $-3-2l$ for size $l$. With no other uncovered sites, if the preceding size is at least two then any earlier free sites are before $-9$; for size one the only way for $-9$ to be free earlier is another singleton. Enter $y$ by its near turn from the macro's outward terminal, follow the fresh path $y\to\beta\to\alpha\to0$ of length nine (equal to the substituted rim distance), and use the truncated central run. For the size-three predecessor the local half-gains are $`\{0,2,4,6\}+[0,\max(0,k-2)]`$, and the old maximum was $k+1$. If the integer interval has zero width, the even target is still in the resulting even interval after adding any untouched gains. For the two-singleton predecessor the local maximum becomes $2+\max(0,k-2)$ instead of $k-1$; for $k=1$ the local gain two can be paired with one less untouched gain. These ranges reach $t$.

For $y=9$, $k=1$ is already excluded by the partial inlet; inspection of the free positions with no slack after this run leaves $k=3$ and $y$ the nearest free site of the next run. Indeed for $k=2$, site 9 is occupied by the terminal or first ear of the next run; for $k=4$ it is the central terminal, and for $k\ge5$ it is not a free site in the run. Use both disjoint partial shortcuts $x\to\alpha\to0$ and $3\to\beta\to y$, with the straight rim between 0 and 3. Their lengths are four, three, and eight, respectively. Through the final run of size $l$ the old macro has baseline $2l+11$ and ordinary maximum half-gain $l+1$, while the new maximum has half-gain $l+2$. This gives exactly the missing two edges.

For $y=1$, $k=1$ is again excluded by using the partial inlet and the ordinary singleton rim. For $k\ge2$ take rim $x\to0\to y$, go from $y$ to $\beta$ and then to 3, step back to 2, and take the truncated tail consisting of the final $k-1$ short ears. The prefix to 2 has length 12 instead of four. Thus this produces local half-gains $[4,k+2]$; the other runs contribute $[0,t-k]$. This reaches $t$ whenever $t\ge4$. If $t=2$, then $D=1$ forces $k=2$, giving exactly the announced exception.

**Type F.** First take $y=5$. The central run must be a singleton. If its next seam has one uncovered site then 5 is occupied; if the seam is empty, 5 is the next run's first free site; if it has two uncovered sites, then 5 is the second uncovered site. These constraints leave just the following possibilities for $x=8$: far free of a size-two next run across an empty seam; uncovered immediately after a singleton next run across an empty seam; or far free of a singleton next run across a three-edge seam. In the first, the 16-cycle follows rim $0,1,2,3,4$, short ear $4$ to 7, rim 7 to 6, short ear 6 to 9, rim 9 to 8, and the four-edge path $8\to\alpha\to0$. In the second, use rim $4\to5$, the seven-edge path $5\to\beta$, the matching edge to $\alpha$, the three-edge path to 8, rim 8 to 7, then the short ear 7 to 4. In the third, start at 5, use rim to 6, short ear to 9, rim to 8, and the new exterior path $8\to\alpha\to\beta\to5$. Each sum is 16.

For $y=1$ the geometry is exhausted by the table, using the free sites $1,2k$ of a run with terminal $2k+1$ and at most two slack sites beyond it. An occupied site cannot be $x=8$. In the path column the omitted notation “rim” denotes consecutive vertices; an arrow labelled $S$ is a short ear. Write $S(a,b)$ for that traversal.

| Geometry at $x=8$ | Dyadic-cycle witness or replacement of the ordinary macro |
| --- | --- |
| Central size four, its own far site | The rim $0\to4$, $S(4,7)$, rim $7\to6$, $S(6,9)$, rim $9\to8$, and $8\to\alpha\to0$ give 16. |
| Central size three, 8 an uncovered site | From 0 use rim to 1, the seven-edge route to $\beta$, edge to 3, and rim to 8. Length 14 replaces old maximum 12. |
| Central size two, empty seam, next singleton | Use $0\to3$ on the rim, $3\to\beta\to\alpha\to8$, rim $8\to6$, and $S(6,9)$. Length 13 replaces old maximum 11. |
| Central size two, one uncovered in seam, next near site | Rim $0\to7$, $S(7,10)$, rim $10\to8$, and $8\to\alpha\to0$ give 16. |
| Central singleton, empty seam, next size two | The same 16-cycle listed for this geometry with $y=5$ uses only the inlet, so still works. |
| Central singleton, two uncovered in seam, next singleton | The length-13 path of the third row replaces old maximum nine (half-gain two); take one less untouched half-gain. |
| Central singleton, empty seam, next singleton followed by uncovered site 8 | Rim $0\to1$, seven-edge suffix to $\beta$, edge to $\alpha$, then three-edge inlet in reverse to 8. Length 12 replaces old maximum eight; take one less untouched half-gain. |

The only possibilities for site 8 beyond the central run arise by its being an uncovered position, the nearest free site of the next run, or the far free site of that run. In the one case it lies just after a next singleton. Any third run would begin no earlier than 8, with first free site at least 9. This explains completeness of the table, without imposing any restrictions on the other runs.

## Exactly one shared block, at the middle slot

Both exterior pieces $x\to\alpha$ and $\beta\to y$ have length five. Normalizing the short ear to 0,3, the allowed pairs are $(-4,-7)$, $(-4,7)$, and $(10,7)$. The first gives length 16 by closing the six-edge suffix via $\beta$ along the ten-edge rim span from $-7$ to 3, and the third is its reflection.

In the middle pair, $x=-4,y=7$. There is at most one short start before 0 in its run, and at most one short end after 3, or one of these sites would be occupied. Let $`a,b\in\{0,1\}`$ be those counts, $k=1+a+b$. If $a=1$, site $-4$ is either the preceding nearest free site across an empty seam or is uncovered across a three-edge seam. If $a=0$, it is either the far site of a preceding singleton across a two-edge seam or the nearest free site across a three-edge seam. These statements follow by listing the previous terminal and its two free sites; the reflected alternatives give the same facts for $b$ and $y$. For distinct attached flanks, use the two partial paths $x\to\alpha\to0$ and $3\to\beta\to y$ (length six each) and the three-edge rim between them. The new baseline is four above the replaced baseline. An attached flank contributes its full terminal-to-free intervals. This loses the old $k-1$ central gain, but gains two from the baseline and at least one more at any attached flank (the far-free turn increases its maximum by one; a near-free turn at a singleton increases its maximum by two). If $k=3$, there has to be an attached flank because the two possible uncovered configurations would require four uncovered sites on distinct seams. If $k=2$, at least one flank is attached because the side with count zero always attaches. Thus the maximum new half-gain is at least $D+1$; the minimum is two and the range contains every even value between, by the same turn-sum rule. With $k=1$ the same argument uses only the baseline and attached turns (both seams have one uncovered site and each neighbor is a singleton).

The only repeated-flank case is $k=2$ with both endpoints attached and both seams spanning the same other run: $r=2$, the zero-count side takes the two uncovered sites (a three-edge seam), the other seam is empty. The two partial paths and rim form an outer path of length 15 between that other run's free sites. For its size $l$ we have $n=2l+10$, $D=l$, and its internal free-to-free path of length $2l-1+2(l-1)$ closes the new outer path at $n+2(l+1)=P$. This path exists by the [seam templates](FIVE-EAR-SEAM-BRIDGES.md). Other repeated-flank patterns are impossible: when $k=1$ both neighbors would be the same singleton (incompatible with sharp count), and when $k=3$ both seams would be empty.

## Two or three shared blocks

By reversal the shared slots can be taken as $(1,2)$, $(1,3)$, or $(1,2,3)$. The first short ear is normalized to $0,3$; call the next one $(p,q)$ with matched interior $\gamma,\eta$. For each pair of shared slots and both free endpoints apply the permitted-arc test $`d\in\{p_0,p_0-4,\ldots\}`$ for sub-ear length $p_0$. Retain $`x\in\{-2,8\}`$ from the entry gate, and apply the reverse gate if slot 3 is shared. In the table “rim” means any indicated consecutive rim segment; the complementary external lengths follow from the edge counts between the matched blocks. When the third block is present in the last row, its short-ear endpoints are $(4,7)$.

| Slots | $(x,p,q,y)$ | Explicit closure or contradiction |
| --- | --- | --- |
| 1,2 | $(-2,2,5,-5)$ | Rim $y$ to $q$ (10), and $q\to\eta\to y$ (6): 16. |
| 1,2 | $(-2,8,5,1)$ | Rim $x$ to $p$ (10), and $p\to\gamma\to\beta\to\alpha\to x$ (6): 16. |
| 1,2 | $(-2,2,5,9)$ | Rim $2\to3$ and $3\to\beta\to\gamma\to2$: 4. |
| 1,2 | $(8,-2,1,5)$ | Rim $p$ to $x$ (10), and $x\to\alpha\to\beta\to\gamma\to p$ (6): 16. |
| 1,3 | $(-2,-4,-7,-9)$ or $(-2,-4,-7,1)$ | Rim $q$ to 3 (10), and $3\to\beta\to\gamma\to\eta\to q$ (6): 16. |
| 1,3 | $(-2,-10,-7,-5)$ | Rim $p$ to 0 (10), and $0\to\alpha\to\beta\to\gamma\to p$ (6): 16. |
| 1,3 | $(-2,10,7,5)$ or $(8,10,7,5)$ | Rim 0 to $p$ (10), and $p\to\gamma\to\beta\to\alpha\to0$ (6): 16. |
| 1,3 | $(-2,4,7,9)$ | Both normalized inlets are of type U, already excluded. |
| 1,2,3 | $(-2,2,5,9)$ | Same four-cycle through slots 1 and 2. |

For completeness, for slot 2 the candidate $q$ lies in $`\{\pm1,\pm5\}`$; for slot 3 it lies in $`\{\pm3,\pm7\}`$. Set $p=q\pm3$, require distinct rim endpoints and free sites, and test the remaining differences against the displayed sub-ear rule. If slot 3 is shared, its reverse normalized inlet is $(p-q)(y-q)/3$, which must be $-2$ or 8; for three shared slots apply this to the third pair. These substitutions give exactly the displayed tuples, and are reproduced as a separate algebraic check. They do not assume any order of unrelated short ears on the rim.

## The genuine exceptional family and the finite modular boundary

For any dyadic $P\ge16$ take $n=P-4$, with one size-two run and all other runs singletons, and both uncovered sites immediately before the size-two run. Put $x=-2$, $y=1$, $u=0$, $v=3$ in that run. Add the three-edge path $x\to\alpha$ and seven-edge path $\beta\to y$ with new disjoint interiors. This is the stipulated eleven-ear through the first short block. The modified macro is the path from $-2$ to 5 and both original short ears. Its terminal-path lengths are exactly 7, 9, 13, 15, 17; its internal cycle lengths are exactly 6, 10, 14. One direct check compresses the final $3\to4\to5$ to a two-edge exit and the other short ear $2$ to 5 to a three-edge exit. In the remaining core the path spectra from $-2$ to 2 and 3 are respectively $`\{4,6,12,14\}`$ and $`\{5,7,11,13\}`$; the 2-to-3 spectrum is $`\{1,5,9\}`$, and core cycles have lengths 6, 10, or 14. The attached replay verifies these small core assertions with physical expansion; the construction itself is uniform in $P$. Winding cycles have lengths $n,n+2,n+6,n+8,n+10$, none dyadic, and all shorter cycles are two modulo four. Pairing the internal vertices of the old and new pieces shows that the original rim is conformal.

Below 36 the admissible nondyadic rim lengths are 12,20,24,28. The [replay](verify_shared_eleven_ears.py) enumerates all sharp splits and slack placements, all possible shared slots and oriented short ears, and all free ports passing the full modular rule. It physically expands the dyadic cycles in 74,988 of the 75,068 placements. Of the remaining placements, 32 give the exceptional family and 48 give explicit shorter conformal cycles. The only other cases are the announced exceptional family and a wrapped case at length 28: in normalized coordinates $x=8,y=19$ with slot 1 shared (or its reversal). The latter has a shorter conformal 12-cycle. Use rim 0 through 8 and the four-edge route $8\to\alpha\to0$. In its complement match along the path from $\beta$ to $y$ (seven edges, eight vertices), match rim sites 9 through 18 and 20 through 27 consecutively, and match all other ear interiors by the witness matching. This explicitly excludes the wrapped case under least conformality, even though its bare scaffold may miss dyadic cycles. This is only the modular boundary of the uniform proof, not a finite-order approximation to the original problem.

## Counting free routes

Use the two-visit capacity and reserved short-block routing from the [seven-ear theorem](SEVEN-EAR-MIDDLE-BLOCK.md). At $t\ge4$, no shared eleven-ear survives, and the disjoint exceptions at that length all touch uncovered sites. Every generic routed free ear therefore uses at least six blocks, and any savings come from a five-, nine-, or eleven-ear (three and seven are forbidden). A five-ear uses both uncovered sites and saves four block visits. Otherwise at most two routes can touch uncovered sites, and each saves at most two visits. The only extra possibility is the two-run wrap from the nine-ear theorem, saving two; it is unavailable when $r\ge4$. Thus the maximum total saving is six, or four when $r\ge4$. Add the $m$ reserved one-block visits and use the two-visit capacity to obtain the stated lower bound. It is not an upper bound on counterexample size.

## Literature boundary

Compare [Erdős's original question](https://doi.org/10.1016/S0012-365X(96)00173-2), [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [MathLab’s two-terminal and sparse-graph work](https://hexagonmath.org/pdf/2612.01080v1). The sources give different structural and finite results; the bounded check did not locate an equivalent shared-eleven classification or a verified general resolution. No priority claim.
