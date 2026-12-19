# The disk calculation with split vertices

This proves the restriction used in the [five-vertex theorem](PROOF.md#finishing-the-proof). Fix one pseudoline $p$ with at least one split in the model of that proof. Denote by $D$ the original minimal signed graph and by $H$ the result of contracting its trees. Assume there is no totally odd subdivision.

**Restriction.** There is just one split on $p$. In one direction from this split to the crossing with its partner line there are two intervening crossings. The first of them has label one. The partner crossing has label one and all nine remaining crossings have label zero.

## Reading the disk

Cut along $p$ as in the [eleven-edge argument](eleven.md#a-disk-for-each-pseudoline). The black boundary chambers, called ports, are $i=0,\ldots,10$ in cyclic order. Number the 22 strand ends modulo 22, with end $2i$ just after port $i$ and end $2i-1$ just before it. Opposite ends belong to one strand, so crossings on $p$ are numbered modulo eleven. The exterior edge from $i$ to $i+5$ uses ends $2i-1$ and $2i+10$. It leaves $i$ at its **before** end and enters $i+5$ at its **after** end.

For a port $i$, number the other strands by $k=1,\ldots,11$ according to their forward end
```math
 r=2i+k-1\pmod {22}.
```
Their backward ends are $r+11$. A strand incident with the port's black chamber gives one side. From the before corner to the after corner along the interior boundary of the chamber, these sides are in **decreasing** order of $k$, starting at 11 and ending at 1. Here and below positions in a chamber refer to the unsplit arrangement.

To check the order, the chamber is on a fixed side of every strand. Each strand has a single interval adjacent to it, if any, since the other strands each cross that strand once. For two incident strands with indices $k<l$, their crossing is on the forward part of strand $l$ from the chamber and on the backward part of strand $k$. Indeed, going forward along the disk boundary from the port, end $k$ comes before end $l$, and each strand separates the disk. Thus the forward tails from the chamber to the forward ends are disjoint. In the region between the chamber boundary and the rest of the disk boundary their order gives the assertion.

A split at port $i$ uses an intervening strand $k$. Its partner crossing on $p$ is $r$ modulo eleven. The arc forward to it passes $k-1$ crossings. To see that this is one of the two sector choices in the [exchange](PROOF.md#exchanging-a-split-with-a-crossing), the boundary interval from the port to that end stays on the chamber side of the partner strand. The part of the strand from the chamber to that end completes the sector. Since the two sides at a split are nonadjacent, and since $k-1$ is even, the possibilities are
```math
 k\in\{3,5,7,9\}.
```
Call $(i,k)$ a site. A strand cannot occur twice at the same port. Two different tree edges cannot define the same site either. The corresponding partitions of the leaves would agree, although each intermediate vertex has another branch.

## The circuit in the actual graph

At $i$, join the two exterior contacts by their tree path. Regard the external half-edges as attached leaves when describing the tree. Every vertex on the path between the two contacts has at least one interior arm, by minimum degree. Here an arm leads to a corner of the chamber other than the two exterior corners, and its attachment to the path is the median of the three contacts. The arms are consecutive at each path vertex and their attachments respect the disk order by planarity. The edges between successive path vertices are exactly the tree edges marked by splits on this side.

Together these paths and the exterior edges give a circuit. A disk part of it is traversed from after to before when the exterior steps are $+5$. Cutting away the exterior edges leaves the rest drawn in a disk, with these paths on its boundary. This follows also by expanding each boundary chamber into its tree inside a small disk and drawing the boundary along the path between its two exterior half-edges. The homology rule gives vertex bits in the disk. Disk paths have sum the difference of endpoint bits and exterior edges have sum one plus this difference. We may complete an exterior edge by any disk route between its endpoints, since the result passes across $p$ once. The disk graph before expansion is connected and keeping the boundary paths preserves this property.

Use gates $h=1,\ldots,10$ to name arms. If the consecutive chamber sides at an interior corner have indices $l>r$, that arm serves every gate $r\le h<l$. Let $b(i,h)$ be its attachment bit. The bits change between consecutive gates exactly at the splits, since every tree edge is odd. Thus the ordered copies of port $i$ in disk order have the values encountered while reading $h$ from 10 down to 1, taking one copy per run. Gate 10 is at the before contact and gate 1 at the after contact.

The partner crossing for $(i,k)$ is the exterior edge leaving $j=i-5k$ modulo eleven, because $2j-1$ is congruent to $2i+k-1$ modulo eleven. Its known oddness says
```math
 b(j,10)=b(j+5,1).
```

## Which disk routes are available?

Temporarily retain any subset of the splits on $p$. At each retained site separate the interior arms into the groups before and after that site. For the disk network use one boundary node per resulting group, omitting the circuit edges. In the interior use $H$ without further expansion. Every component meets the boundary, since splitting boundary nodes preserves each interior vertex’s path to its first boundary contact. This network has the same 55 internal crossings as the unsplit disk. In its medial graph the old strand segment at the gap between consecutive arms has simply been cut, with its two loose ends taken out to the boundary through that gap. This is the inverse of identifying those consecutive boundary nodes. In particular the strands are lensless, being pieces of the old ones.

The following gives its medial matching using only the listed sites.

1. For each retained site $(i,k)$ insert two new strand ends between the resulting neighboring copies of $i$. These are the after end of the earlier copy and the before end of the later one. Sites at one port are taken in decreasing order of $k$.
2. All cuts on a given strand use the same forward end $r$. Indeed, fix one end of that strand. On its two sides the other ten ends from it to the opposite end occur in reverse orders, since all pairs cross. At a port touching the strand, the set of strands crossed up to the contact, starting at the fixed end, must be an initial segment of the list on that side. Indeed a strand separates the initial end from the port exactly when its endpoint occurs before that port along this side. The contact and the port are in the closure of the same chamber, hence on the same side of every other strand. These initial segments are nonempty and proper for retained cuts. Nonempty proper prefixes in the two reverse orders cannot be nested, whereas the sets along the strand are nested. Hence all cuts are on one side.
3. From the backward end to the forward end those contacts are in decreasing order of $k$. In fact there are $k-1$ crossings still to go from a contact to its forward end by the sector disk argument. For a fixed forward end, $k$ also determines $i$ uniquely. At each cut the incoming piece ends at the after end of the earlier copy and the outgoing piece starts at the before end of the later copy. For a single cut this is forced by nonalternation of the two disjoint tails, since the forward end is reached first from the port along the boundary. Further cuts just subdivide these pieces. Uncut strands still join their original ends.

Every pair of sites present must pass two necessary tests even when all other sites are ignored. The common-forward-end condition must hold. Also exactly 55 pairs of pieces have alternating endpoints, since each original pair of strands crossed once, every crossing remains, and any two pieces cross at most once. We use these only as necessary conditions.

For a noncrossing partial matching of the new nodes the [disk routing criterion](eleven.md#a-disk-routing-fact) tests the matching with all other nodes singletons. The paths obtained then avoid all other nodes. Expanding interior vertices back into their trees lifts any chosen paths. If there is a tripod center in the interior, use the median of the three contacts. We never require its bit in advance.

## Six tests at specified gates

Return to letters `a` through `k` for the **original** eleven ports. Each row asks for disjoint disk pairs and specifies a gate at each of four branch ports. In the bit column the four bits are in the order shown by the gates. The same test works for the complementary word. The six paths use either a named disk pair or one exterior step at a time.

| Pairs | Gates | Bits | Six paths |
| --- | --- | --- | --- |
| `ai bd fh` | `b5 d2 h7 i5` | `0101` | `bd bgai bh di djekfh hci` |
| `ai bd fh` | `a4 d5 f9 i2` | `0101` | `af agbd ai di djekf fhci` |
| `aj be cd fi gh` | `c5 e7 g3 j5` | `0000` | `cdj chg cifke ebg ej gaj` |
| `ai be cd fh` | `a9 c5 e7 f2` | `0010` | `af agbe aic cdje chf ekf` |
| `ai bd fh` | `a4 d5 f3 i2` | `0101` | `af agbd ai di djekf fhci` |
| `aj be cd fi gh` | `d8 e6 h6 j2` | `0000` | `dch difke dj ebh ej hgaj` |

For each row retain **all** splits at the four branch ports and none at other ports. At a branch use the copy serving the specified gate. The [checker](check_splits.py) enumerates subsets of the sixteen possible sites at these four ports satisfying the two pairwise tests. It verifies every required matching by the interval inequalities. There are respectively 3,200, 4,224, 3,744, 1,888, 4,224 and 2,560 subsets. For an unmarked port the disk path may arrive at any arm.

To use the paths, keep the circuit and the selected matching. There is at most one matching endpoint per original port. At each such port the two exterior contacts and this one arm meet at a median. At the four branches those medians have the specified bits. Elsewhere the actual bit cancels along each branch path. No two parts can conflict inside a tree, since at most three incidences are used there. In particular this table uses one symbol per original port even if it has several copies. For instance, in the first row `bgai` has two exterior steps, `bg` and `ga`, and uses `ai` in the disk. Its endpoint bits differ, so its label is one. Each listed path has label the sum of the branch bits plus its number of exterior steps. All six sums are odd for the indicated tuple. This excludes the tuple and its complement. Rotate the ports in all eleven ways and reflect as well, replacing $h$ by $11-h$ upon reflection.

## Enumeration and final witnesses

Rotate and reflect so that a split is at $(0,3)$ or $(0,5)$, then complement all bits if necessary to make $b(0,10)=0$. The verifier enumerates every pairwise admissible subset of the 44 sites extending either choice. There are 200,446 visits counting overlaps. For each, the ten remaining gate-10 bits have 1,024 assignments. A bit of a Python integer represents one whole assignment. At each port toggle the gate-10 bit once for every split above the requested gate. Intersect with the partner equalities and remove the two forbidden tuples for every transformed row.

The seven distinct survivors are below. Words now give the bits of **all copies** in disk order. A site `ik` in this table means port letter `i` and index `k`.

| Sites | Word | Disposition |
| --- | --- | --- |
| `a3` | `010111110000` | Exchange |
| `a3 i9` | `0101111101000` | Pair paths |
| `a3 j7` | `0110011011100` | Tripod I |
| `a5 j9` | `0111011001100` | Tripod I after reflection |
| `a5` | `011101100110` | Tripod II |
| `a5` | `011100100110` | Tripod III |
| `a5 k7` | `0111001001110` | Tripod IV |

Reflect the fourth row by $i\mapsto 9-i$ modulo eleven and reverse each port's copies to obtain the third. For the remaining path witnesses **reletter the individual copies** in disk order starting at `a`. Retain all splits. For example the second row has circuit order `bagmflekjdich`. On the circuit, moves within one original port have zero exterior count. The move from one port to the next counts one. The endpoint-bit formula therefore handles both kinds of step, including the actual odd tree edges.

The pair witness uses `ae bc fh jm` and the six paths `ab ae agmj bcidj bhfle ekj`.

For the tripod rows below take the indicated three leaves and the auxiliary fourth node. In their cyclic order the two diagonals cross. The checker verifies the fixed pairs together with **either** diagonal separately. Just as in the [eleven-node tripod argument](eleven.md#the-boundary-calculation), take the peripheral paths outermost away from these four nodes. Each fixed pair cuts off a boundary interval containing none of the four, and these intervals for the listed pairs have disjoint interiors. The two diagonals can then be drawn as graph paths avoiding the same fixed pairs. Use the whole diagonal that joins two leaves. From the leaf opposite the auxiliary node follow the other diagonal up to its first meeting with that path. This gives the tripod with internal center `z`.

| Case | Fixed pairs | Leaves | Auxiliary | Paths for center bit zero | Paths for center bit one |
| --- | --- | --- | --- | --- | --- |
| I | `bd fh jl` | `aei` | `m` | `hbaz hci hfl idjl iz lkez` | `ab agmflke az bdje bhciz ez` |
| II | `ac ef ij` | `dhk` | `l` | `abhz acid aglfk djek dz kz` | `fej fkz flgabh hcij hz jdz` |
| III | `be gh kl` | `afj` | `i` | `hbaz hcidj hgl jekl jz lfz` | `ab aglf az bekf bhcidjz fz` |
| IV | `ak ce gh` | `bfj` | `i` | `ab agmlfz akej bhcidj bz jz` | `cekf chg cidjz flmg fz gabz` |

All copies are now retained, so different copies of one original port are genuinely distinct vertices along its tree path. The interior connections meet that path only at the indicated copies. In each witness the six paths have distinct branch pairs, disjoint interiors, and odd label sums. The checker verifies these facts for both possible center bits.

Only `a3` with `010111110000` remains. Its odd exterior crossings have indices zero and two. Crossing two is the partner crossing, so the first intervening edge is odd and the second even. This proves the restriction used in the [exchange argument](PROOF.md#finishing-the-proof).

## Replay

Run `python3 results/gyarfas-nearly-bipartite/check_splits.py` from the repository root with ordinary assertions enabled. It uses only the Python standard library. The verifier checks a finite part of a written proof. In particular the exchange and the lift from disk connections to the original signed graph are mathematical arguments above.
