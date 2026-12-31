# Permuting the matchings on 55 prisms

Take three teams $`A,B,C`$, with coordinates in $`\mathbb Z/11\mathbb Z`$, and a prescribed root. A **schedule** consists of the eleven triples of origins

```math
v(t)=(t,b(t),c(t)),
```

where $`b,c,b-\mathrm{id},c-\mathrm{id},c-b`$ are permutations. These five permutation conditions are unchanged by translating the three teams separately. For example $`b(t)=2t,c(t)=3t`$ work. We allow nonlinear permutations.

**Theorem.** Suppose every colour of a one-factorization uses one of **at most eleven arbitrary triples of origins** and any of the $`3^6`$ matching rules below. Then the wild number is **22** at orders 33 and 34. As usual [complete at 33 in the missing colours](order-39/README.md#reduction-to-triples), or keep the singleton fixed at 34. There are at least **100 distinct failing starts from which no single exchange wins**, with a win by two exchanges on four different triples in either order. Also, for each winning partition there are at least 100 starts leading to it by two exchanges with both intermediates failing. The sets of starts may differ.

## The matching rule

A matching succeeds if it connects the graph after contracting the eleven triples of the partition and keeping the root on its own. A winning partition works for every colour.

The offset of point $`x`$ in team $`i`$ is $`x-v_i`$ at the chosen triple of origins. Use the [ordinary matching](switched-columns.md#allowed-matchings) with home $`j`$. It pairs the root with the origin at home, matches opposite nonzero offsets at home and pairs the other teams by equal offsets. It preserves six sets.

* The three origins together with the root form a four-set.
* For each $`d=1,\ldots,5`$, the points at offsets $`\pm d`$ in the three teams form a six-set. The three possible ordinary matchings on that set partition the edges of a triangular prism.

Choose the home **independently on each of the six sets**. Thus there are $`11\cdot729=8{,}019`$ choices of origin and word for an individual matching. We never need a search through full colourings.

The [schedule condition follows](WildSectorRequired.lean) from the edge covering. In each team, every point must be matched to the root by some colour, so the chosen origins attain all eleven values. Between any two teams, every difference must occur because the cross edges join equal offsets. Thus eleven triples of origins are necessary. Sorting by the first coordinate gives all five permutation conditions above.

For a fixed schedule, start with three colours at each origin triple and assign distinct homes to them on its four-set. The ordinary maps form a one-factorization. The root edges are determined by the three coordinate permutations. Each internal edge has a unique midpoint, and the differences between origins specify the translations across teams, each occurring once. Independently permute the three matchings on each of the $`11\cdot5=55`$ prisms. Each permutation preserves the union of the edges. This gives $`6^{55}`$ different labelled factorizations up to colour names **per schedule**. Indeed the root edges fix the colour names and any different permutation changes a mate in one of those colours. This count permits isomorphisms and makes no disjointness assertion between schedules.

## Why 34 partitions suffice

Suppose we have 34 candidate partitions in a list, and each possible matching fails to connect at most one entry after contraction. Then all 33 colours together can exclude at most 33 entries. The conclusion also holds if there is one candidate connecting every matching. Use any surviving partition, put two edges of a tree on each of its eleven triples and apply the [sharp transfer](WildExchangeSharp.lean) and the [two-exchange theorem](two-isolated-triples.md).

The distinguishing feature here is the order of the quantifiers. A schedule fixes the list before any of the 55 permutations are chosen. The actual winning entry and its two exchanges may depend on the colouring. The [earlier fixed moves](cycle-moves.md) use one common start and the same two moves on a different family.

## Testing a list

Fix a candidate partition, an origin and a nonempty union of triples excluding the root. For each of the six sets of the matching rule, record which of the three local matchings pair points of the union only to points of the union. The words compatible with the cut are exactly the product of these six lists. If one of the lists is empty there is no compatible word. Take the union over cuts to get the failed words.

In the Lean calculation the $`2^{11}`$ choices of a union are bits of an integer. For each local choice intersect the current collection of cuts with those respecting its two or three edges. Drop a branch when this intersection is empty. This gives a bit for each of the 729 words at that origin. Test that no bit is present for two entries in the list. Lean only needs the implication that any failure sets its bit. A one-entry list is repeated 34 times for this check, so it cannot have a single failed word.

The search for lists can use much less information than the proof. We tried partitions into triples $`(i,ri+a,si+b)`$ with nonzero $`r,s`$ and took exchanges of vertices to reduce the number of compatible cuts. In adding an entry, words already failing a previous entry received a larger cost. The certificates give the final lists and do not depend on repeating this search.

## Reduction to thirty schedules

After subtracting the values at zero, $`b,c`$ are orthogonal orthomorphisms of the cyclic group of order eleven. [Lazebnik and Thomason, Table 1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/3/7714/files/2022/02/thomlazB.pdf#page=6) give 3,441 vertices and 2,016 edges in this orthomorphism graph. In particular there are **4,032 ordered pairs**. We use this prior count for comparison. Our enumeration is self-contained.

Permute the teams, apply a common nonzero multiplier, translate the teams separately to take one origin triple to zero, and sort the resulting triples by their first coordinate. This preserves the rule. The multiplier permutes the unordered pairs of offsets $`\{\pm d\}`$ and the team permutation renames the three local matchings. There are thirty classes under these operations. The supplied data use one entry for each of the classes.

* In 13 classes there is one candidate connecting every matching.
* In 17 classes a list of 34 candidates passes the test. We do not claim that 34 is minimal.

The [independent checker](sectors.py) enumerates all 3,441 possibilities for the first row by extension. For each such row it removes possible second rows for which two differences agree. It checks that the thirty orbits are disjoint and exhaust the resulting set of 4,032 ordered pairs. It reads the layouts back from the Lean files and traverses the twelve-vertex graph for every matching. Among $`591\cdot8{,}019=4{,}739{,}229`$ connectivity tests, 23,044 fail. No matching causes two failures within a list.

## Counting across schedules

There are $`4{,}032\cdot 11^2`$ schedules with team names and all coordinates fixed. Indeed $`b(0),c(0)`$ are free. To avoid double counting between schedules require that **at every triple of origins, at least one of the five permutations is nonidentity**. Then each triple has a matching using two different homes.

Such a matching determines the whole triple of origins. An edge to the root or an internal edge in a team determines its origin by the root mate or the midpoint. Each selected home gives such an edge, so we know at least two origins. The same local matching also gives a cross edge between the other two teams. Knowing the offset at one endpoint recovers the last origin. This proves uniqueness even against descriptions using a different word. Thus the set of partner maps determines the schedule, without colour names.

Consequently the theorem covers at least

```math
4{,}032\cdot 11^2 (6^5-1)^{11} > 3\cdot10^{48}
```

labelled factorizations up to colour names. This uses the normalized count checked above. We do not count isomorphism classes.

## Lean verification

The proof in Lean does not take the orbit calculation or graph traversal as a hypothesis. It uses a different enumeration.

1. Fill a permutation, excluding previously used values and differences. The [search lemma](WildSectorSearch.lean) proves completeness using the disjointness of used and unfilled choices. The first row uses zero as a reference. The second also excludes previously used differences with the first.
2. [Reduce the first row](WildSectorRows.lean) by recentering at one of eleven positions and applying a common nonzero multiplier. Each leaf checks a hint specifying a change of coordinates to one of 51 reference rows.
3. For each reference row [reduce every compatible second row](WildSectorCatalogue.lean) to one of the thirty schedules, now also allowing permutations of teams. Each hint is tested on all eleven transformed triples. The hints are packed from the low end in the order of the successful leaves, with a final 1. A false test gives zero. Coverage follows from the search lemma whenever the final value is nonzero.
4. [Transport the matching rule](WildSectorChange.lean) and [undo the changes of coordinates](WildSectorReindex.lean). The [list proof](WildSectorList.lean) uses [cut bits](WildSectorFlags.lean), [local choices](WildSectorShape.lean) and the [word calculation](WildSectorBits.lean). Each candidate stores the points in row order and the inverse permutation, using six bits per point and the first entry at the low end. Each pair of tables is checked in both directions.

The [final theorem `eleven`](WildSectorFinish.lean) gives the two-exchange conclusions and both sharp values. The [family construction](WildSectorFamily.lean) includes the count of $`6^{55}`$ distinct choices. The [recovery proof](WildSectorRecover.lean) includes the count of $`(6^5-1)^{11}`$ choices per schedule with a nonidentity permutation at every triple and the uniqueness of the schedule in this case. The separate assertions about the numbers and sizes of orbits, the total failure count and the resulting overall numerical bound use Python.

The script checks the axioms of 255 public theorems and replays 52 modules including dependencies. The costliest parts are the list tests and the row reductions.

Run `python3 -IB sectors.py` here. From [lean/](../../lean/) run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_sectors.sh
```

## Credit and scope

This is a restricted case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6), under #155 in the [coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056). The starting points include [Krystian Boruszewski's three-team construction](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/three-teams), [independent choices on five prisms](prisms.md), [individual switches](switched-columns.md), [counting failed partitions](switch-prices.md) and the orthomorphism graph cited above. See [Kaski, de Souza Medeiros, Östergård and Wanless](https://doi.org/10.37236/3606) for switching. We make no claim of novelty for enumerating orthomorphisms. Both unrestricted cases remain open.

Clear1nsight used OpenAI Codex for the construction, proofs and checks.
