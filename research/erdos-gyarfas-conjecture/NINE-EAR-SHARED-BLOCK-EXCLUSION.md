# Nine-edge free-port ears cannot reuse a short-ear block

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)), structural partial theorem.** Self-audited, not independently reviewed; no priority or full-resolution claim.

Use the least conformal four-divisible rim, witness matching, and short-ear runs from the [least-cycle argument](LEAST-CONFORMAL-CYCLE-EARS.md). Let $n$ be the rim length, $P$ the next power of two, $t=(P-n)/2$, $m=P/4-1$, and $D=t-1$. The last two equalities are hypotheses. The number of runs is $r=n/2-P/4$, positive and even; exactly two rim sites are uncovered. An endpoint not belonging to a short ear is free. The [previous classification](NINE-EAR-FREE-PORT-SCAFFOLD.md) concerns a nine-ear disjoint from the short-ear interiors. Here the shared blocks are handled.

**Theorem.** Under these hypotheses in a finite simple cubic bipartite dyadic-free graph, a nine-edge alternating exterior ear between two free sites shares no matching block with a three-edge alternating exterior ear. Either one or both of its middle blocks may be shared in the statement being ruled out. The proof is uniform for $n\ge28$; a finite physical-path certificate covers the smaller modular boundary.

## Orienting the shared block

Name the nine-ear blocks $A,B,C,D_0$ in traversal order. A block receiving a free rim endpoint cannot support a short ear, so $A,D_0$ are not shared. Reverse the nine-ear if necessary to make $B$ shared. Put its short ear at rim positions $0,3$, reflecting the rim if needed. The local paths are

```text
short ear: 0 -- α -- β -- 3
nine-ear:  x --(3 edges)-- α -- β --(5 edges)-- y .
```

The first three-edge piece uses only block $A$ internally; the last five-edge piece uses $C,D_0$ internally. Each endpoint pair of an alternating sub-ear of odd length $p$ has a permitted rim arc of length at most $p$ congruent to $p$ modulo four, since its other, four-divisible closure is conformal and has length at least $n$. Apply this to the five-ear $x$ to 3, the seven-ear 0 to $y$, and the nine-ear $x$ to $y$. For $n\ge28$, representatives can be chosen as

```math
x\in\{-2,2,4,8\},\qquad y\in\{-7,-3,3,7\},
\qquad |x-y|\in\{1,5,9\}.
```

There is no wrap in the last test because the largest represented difference plus nine is at most 24. The value $y=3$ is occupied. The resulting possibilities are $x=-2$ or $x=2$, each with $y=-7,-3,7$, and $x=8,y=7$. The residue calculations below for two shared blocks likewise do not wrap, because all represented differences have magnitude at most 16 and all tested lengths are at most nine. The modulus checks, not the proof for other sizes, are the reason for the small boundary.

## Shortcuts that do not need the second half of the nine-ear

The [seven-ear splice](SEVEN-EAR-MIDDLE-BLOCK.md) at $x=2$ uses only $0\to\alpha\to x\to3$ to replace the last three-edge short ear of its run by five edges. The resulting maximum full-rim splice gains two and reaches $P$. It is safe even if $C$ is shared, because neither the second shared block nor the suffix of the new ear is traversed; every other original short block may be used as before.

For $x=-2$ the central short ear is first in its run, and $-2$ is either the previous run's nearest free site across an empty seam or the first of the two uncovered sites across a three-edge seam. In the former case the same earlier argument uses only the four-edge path $x\to\alpha\to0$. It replaces a seam edge by four, permits the previous terminal-to-nearby pair path to lengthen by one, and costs at most two for truncating the first short ear of the current run. Relative to the canonical maximum this gives two extra edges, or four when the current run is a singleton; in that latter case shorten the previous terminal-to-free path by two. The result is exactly $P$ and no second-half block is used.

For $x=-2$ uncovered, $y=-3$ is the previous run's occupied terminal, so is excluded. For $y=-7$, the rim path from $-7$ to 3 has length ten; the suffix $y$ to $\beta$ and edge $\beta$ to 3 give an external path of length six. Together they form a simple 16-cycle. This closure uses only the rim and that suffix, so remains valid if $C$ is shared.

For $x=8,y=7$, if $B$ is not the first short ear of its run, a literal 16-cycle traverses rim $-2\to0$ (two), $0\to\alpha$ (one), $\alpha\to8$ (three), rim $8\to1$ (seven), and the short ear from 1 back to $-2$ (three). The traversed exterior pieces are disjoint even if that earlier short ear is $C$: it is used in full, and no part of the new suffix through $C$ is used.

## The remaining single-shared-block geometries

**$`x=-2`$ uncovered and $y=7$.** Both uncovered sites are just before 0. With no other gaps, the free site 7 must be the next run's first free site and the central run must have size two. To see this, its far free site is even; if its size is one, the next run starts at 4, with first free site 5, far free even, and the following run can have first free site no earlier than 9. For size at least three, site 7 is occupied within the central run or is its terminal. Size two gives central terminal 5 and next start 6.

In the macro from $x$ to the next run's far terminal, take $x\to\alpha\to0$ (four), rim $0\to3$ (three), $3\to\beta\to y$ (six), and the next run's path from $y$ to its far terminal. The latter has maximum $4l$ if its size is $l$, with the next shorter value available. The two partial shortcuts use $\alpha$ and $\beta$ separately, never their common matching edge; they are internally disjoint. The macro had old maximum $2+7+1+(4l-1)=4l+9$ and now can have $4+3+6+4l=4l+13$. Shorten the last piece by two, giving exactly the required extra two. This argument also works if the second shared block is the short ear $2$ to $5$: the path uses that ear's internal pair in the suffix, but does not use either of its attachment edges, or its main short-ear traversal. The appearance of site 2 on the new rim portion creates no overlap.

**$`x=8,y=7`$ and $B$ first**, for a single shared block. An adjacent free pair is either inside a singleton or both uncovered. If both are uncovered, the preceding run would have terminal 6. It could not be the central run (that run starts at 0 and ends at an odd position); and even the smallest intervening run would end no earlier than 7. Thus the pair belongs to a singleton supported on sites 6 through 9. Its preceding central run ends at 3 or 5, with size one or two respectively. In the size-one case, replace the macro by rim $0\to3$ (three), the suffix via $\beta$ to $y$ (six), and rim $7\to9$ (two). This gives eleven instead of the old maximum nine. In the size-two case use the same first two parts and the four-edge path from 7 to 9 via the singleton's short ear, giving thirteen instead of the old maximum eleven. Because there is just one shared block, the suffix is disjoint from the singleton short ear. Both replacements give $P$. This is the only argument above that still needs the single-overlap hypothesis.

## Exhausting the double-shared cases

If $C$ is shared, denote its short ear's oriented rim endpoints by $p,q$; then $p=q\pm3$. The intermediate sub-ears require permitted distances $1,5$ from 0 to $q$, $3,7$ from $x$ to $q$, and $1,5$ from $p$ to $y$. In particular $`q\in\{-5,-1,1,5\}`$. The four shared rim endpoints must be distinct, and neither free endpoint may be one of them. After reversing the nine-ear, normalize the second shared short ear to positions 0 and 3, with new coordinates

```math
x'=(p-q)(y-q)/3,\qquad y'=(p-q)(x-q)/3.
```

If either $x=2$ or $x'=2$, the first simple shortcut suffices. Otherwise the possible tuples, obtained by substituting the four values of $q$ and each of the two values of $p$, are:

| $p$ | $q$ | $x$ | $y$ | $x'$ | $y'$ |
| --- | --- | --- | --- | --- | --- |
| $-8$ | $-5$ | $-2$ | $-3$ | $-2$ | $-3$ |
| $2$ | $5$ | $-2$ | $-3$ | $8$ | $7$ |
| $2$ | $5$ | $-2$ | $7$ | $-2$ | $7$ |
| $2$ | $5$ | $8$ | $7$ | $-2$ | $-3$ |

In each row containing $(-2,-3)$ in either orientation, $-2$ cannot be uncovered because then $-3$ is occupied, as shown above. So the empty-seam shortcut applies. The remaining row is the $(-2,7)$ case with possible second block $2$ to $5$, already handled by the internally disjoint partial shortcuts. No new degree or matching assumption is made for double reuse.

## Modular boundary certificate

The only nondyadic positive four-divisible rim lengths below 28 are 12, 20, and 24 (a 4- or 8-rim or a 16-rim would already violate the hypothesis). In these three lengths the [attached verifier](verify_shared_nine_ears.py) exhausts each positive run split and each distribution of the two uncovered sites, each placement of the shared blocks, and the modular permitted-arc tests without any unwrapping assumption. It uses only the old scaffold and the added path pieces. All 8,692 fixtures have a dyadic simple cycle using a new piece (4,904 single-share and 3,788 double-share cases), and expands the witness's compressed edges to distinct physical vertices before checking. The small certificate is solely the modular boundary of a uniform theorem, not a finite-order claim for the conjecture.

## Consequence for the cubic exterior bound

Use the routed free ports in the [seven-ear argument](SEVEN-EAR-MIDDLE-BLOCK.md). Let $F=n/2-m$ be the number of free ports on either color and $E$ the exterior matching-block count. If $t\ge4$, there are at most two routed free ears of length nine. Indeed the present theorem eliminates shared cases and the [disjoint classification](NINE-EAR-FREE-PORT-SCAFFOLD.md) now leaves only uncovered-port cases or the two-run wrap. At most two routes can touch uncovered sites. If the wrap exists, there are two runs, of sizes one and $m-1\ge6$ since $P\ge32$; neither uncovered geometry can then occur. Thus the wrap does not add an additional third exception. At most one free ear has length five, and no free ear has length three or seven. A generic routed free ear therefore uses at least five blocks, with total savings at most three for one five-ear and two for the possible nine-ears. Adding the $m$ reserved visits yields

```math
2E\ge m+5F-5,\qquad |V(G)|\ge 7(n/2)-4m-5 .
```

As before this is a lower bound under extremal rim hypotheses, not an upper bound or a cubic counterexample. The nearby-target case $t=2$ is not covered by this stronger estimate: the older subcubic family supports arbitrarily many adjacent nine-ears there.

## Prior work and scope

The [original problem](https://doi.org/10.1016/S0012-365X(96)00173-2), [Ducoffe–Dumitru](https://arxiv.org/abs/2609.28594), [Tranquilli](https://arxiv.org/abs/2608.02675), and [MathLab's December 10 study](https://hexagonmath.org/pdf/2612.01080v1) give context for the unrestricted problem and important partial results. MathLab's ring theorem treats copies of two-terminal graphs and does not use this overlap geometry. This bounded prior-art check found neither an equivalent shared-block exclusion nor a verified general resolution. The argument still does not force the assumed sharp rim in a general counterexample or rule out all longer ears.
