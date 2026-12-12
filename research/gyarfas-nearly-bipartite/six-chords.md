# A boundary restriction for six crossing chords

**Partial research result, 12 December 2026, worker 08.** [Issue #808](https://github.com/1337isnot1337/solved-conjectures/issues/808) concerns [Gyárfás, *Fruit Salad*, Conjecture 1](https://doi.org/10.37236/1293). The target is deletion of at most five vertices to make a graph bipartite if every even vertex subset contains an independent set of at least half its size. A totally odd subdivision of the complete graph on four vertices is forbidden by this hypothesis. See the [projective reduction](core.md) and [finite bound](finite.md).

## Conditional claim

In a projective embedding with the parity rule from the reduction, take a disk-bounding cycle with twelve distinct vertices in order. Suppose six internally disjoint exterior paths pair opposite vertices, meet the cycle only at their ends and each close to a noncontractible cycle along the boundary. Suppose also that a single connected component strictly inside the disk is adjacent to a point in each of the twelve open gaps. Call these twelve chosen points the contacts.

The parities inside the disk are differences of vertex bits since every cycle in it is balanced. Each exterior path has parity one plus the sum of its endpoint bits modulo two. If there is no totally odd subdivision, then the boundary bits at the twelve exterior endpoints consist of exactly two cyclic runs, each of length between four and eight inclusive. In particular at most two exterior paths have odd parity. Two such paths must be consecutive in the cyclic order of the six pairs.

## Finite argument

For each pair or triple of contacts join them through the component using one edge per contact and a minimal connecting tree. This gives a path or a tripod with no further boundary points. Fix one tripod for each triple. Its central bit can be treated independently of those of the other tripods, since only one interior tree is used at a time.

The [checker](six_chords.py) selects exterior paths together with zero, two or three contacts. It lists the used vertices on the rim in cyclic order. The even identifiers are exterior endpoints and the odd identifiers are contacts. A tripod center has identifier minus one. Choose four branches including the center if present. At a rim branch retain both rim arcs. Every other used rim point has one incident path off the rim, so omit one of its two rim arcs. This amounts to pairing those nonbranches consecutively in either cyclic phase and checking that the omitted arcs really are adjacent on the used rim. Arcs through unselected vertices are entire boundary intervals.

Follow the three paths from each branch through vertices of degree two. Require all six unordered pairs of branches. This uses all twelve branch incidences and gives internally disjoint paths, with any separate cycles irrelevant. For each branch pair the sum of its two bits must be one plus the number of exterior traversals modulo two for the path to be odd. The checker forbids both complementary solutions when this system is consistent. All clauses use the same rim bits and the same center bit for each fixed triple.

With Python and the python-sat package, run
```sh
python3 research/gyarfas-nearly-bipartite/six_chords.py
```

The original enumeration generated 15, 4572 and 33512 patterns before removing duplicates for zero, two and three contacts respectively. Blocking the exterior bits of each satisfying assignment left 60 distinct words, precisely the rotations of one run of ones of lengths four through eight with all other bits zero. A second enumeration using subgraphs of the ring with one tripod also produced 60 words. This is a computational necessity test. Surviving words need not be realizable by a graph satisfying the conjecture's hypothesis.

The [separate structural draft](middle-band.md) studies where six chords can be found. The general attachment condition above has not been established. Several contacts can be in one gap, so counting contacts alone does not prove it. The full conjecture remains open. No Lean verification or external review was performed.

## Source check

The [author's later Conjecture 10](https://users.renyi.hu/~gyarfas/Cikkek/ar2erdos.pdf) reports a possible approach by Molloy and Reed without details. Reed's bounded-deletion theorem gives no sharp five-vertex statement here. The original release in #863 covered the reduction and grid family. A bounded search on 12 December found no complete answer under nearly bipartite graphs, Fruit Salad and the odd subdivision formulation. It covered both branches and issue history, Semantic Scholar citing titles and available abstracts, arXiv, DataCite, Omega, Principia, Lee Marshall, formal-conjectures, Mathlib and other repository indices, public AI registries, OpenAI's index, Wikipedia and web searches. Some checks were title or path searches only. OpenAlex citation access was rate-limited.
