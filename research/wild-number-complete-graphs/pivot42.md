# Score 42 from a rainbow six-set, with one exchange

**Conditional result for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In a one-factorization of $`K_{16}`$ let $`R`$ be any six vertices whose fifteen edges all have different colours. Prescribe **any** $`z\in R`$ as root. There is a seven-set containing $`z`$ and **at least four** of the other five members of $`R`$ with no tripled colour and a legal split of score at most **42**. Keeping all five can require score **45**, even with a free choice of the seventh vertex.

This concerns starts in the [order-15 reduction](README.md) of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). We use Krystian Boruszewski's [score](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md) and [pair compatibility method for a rainbow six-set](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six). His search for winning deletions gives a ten-edge layout for at least four choices of the deleted vertex. Here the root is prescribed, and we bound both the score and the number of vertices replaced. The score alone does not certify completion of the given split. The [unconditional score bound](exchanges43.md) is 43.

The hypothesis can fail. In the [cyclic colouring](anchor.py) with root at infinity, an edge between residues modulo 15 has their midpoint as colour, and each root edge has its ordinary endpoint as colour. A rainbow six-set through infinity would give five residues whose fifteen unordered sums with repetition are distinct, by doubling the colours. Then the twenty ordered differences of distinct residues are distinct too, since $`a-b=c-d`$ gives $`a+d=c+b`$. There are only fourteen nonzero residues.

## Covering the sixty slots

Number $`z`$ as 0 and the other vertices of $`R`$ as 1 through 5. Name each colour by its edge in $`R`$. On any seven-set containing 0 discard the set if a colour occurs three times. A colour occurring twice is a double. A split partitions the six ordinary vertices into two triples. Each double meeting 0 forbids the split putting its three other endpoints together. At most six of the ten splits can be forbidden, one per edge from 0. On a remaining split the score is $`36+h+3j`$, where $`h`$ counts the doubles meeting 0 and $`j`$ counts other doubles with two endpoints in each triple.

Suppose the conclusion fails. Each exterior vertex gives a **star** of six edges to $`R`$. Enumerate six distinct colours, each free at its old endpoint. Retain the star if every legal split after adjoining it scores at least 43. No triple can arise here because $`R`$ is rainbow.

Two retained stars must differ at every old endpoint. They are **compatible** if this holds and there is a colour absent from both stars for their joining edge such that the following five tests pass simultaneously. For each ordinary vertex of $`R`$, omit it and adjoin the two centres. Require a tripled colour or minimum legal score at least 43. The actual joining edge passes every test under our supposition. In testing a pair we can skip an omission when it already passes before inserting that edge. Adding an edge can only create a triple or a double, introduce a new forbidden split or leave the test unchanged.

Each old vertex needs one exterior edge in each of ten colours. This gives **60 slots** $`(i,c)`$, one per required vertex and colour. The ten actual stars must cover every slot exactly once and be pairwise compatible. The [checker](pivot42.cpp) rules out even this necessary condition, with no consistency requirement on the joining colours of different pairs.

1. Permute the five ordinary labels, moving each colour with its old edge. This preserves compatibility. The checker calculates neighbours for the least star in each orbit, transports them by these permutations and checks symmetry of the resulting graph.
2. Order stars by increasing degree, then orbit minimum, then the star itself, using lexicographic order for colour lists. A proposed cover can be relabelled so its first star is an orbit minimum. Indeed the first two keys are invariant and sending the least member to its orbit minimum cannot move another member ahead of it. Try every such first star with all later compatible stars available.
3. After choosing a star, intersect the candidates with its neighbours. Pairwise compatibility prevents reuse of a covered slot. Reject if too few candidates remain to reach ten. Select an uncovered slot with the fewest available stars and branch over every one of them. Every cover still possible must use one. With nine stars chosen any surviving candidate fills the last six slots.

There are **25,740** retained stars in **220** orbits and **82,530,630** compatible unordered pairs. No compatible cover exists, proving the assertion.

## Why the exchange matters

The [full-core bound](exchanges.md#exchanging-a-vertex-of-the-core) gives score at most 45 for every direct extension of a rainbow six-set. The table in `sharpness` in [pivot42.cpp](pivot42.cpp) attains that worst case **on all ten extensions at once**. For $`0\le j\lt i\le5`$ the colour of $`ij`$ is $`\binom{i}{2}+j`$. Each subsequent row gives the colours to all smaller vertices in order. The example was constructed by covering the slots with stars missing score 44, then completing the exterior edges by backtracking.

The checker verifies that all fifteen colours appear at each vertex and that every extension has minimum 45. One can also read the scores from [the missed pairs](start-cuts.md). In each extension by $`x`$ the three pairs missed by the ordinary doubles form a two-edge path and a separate edge on $`1,\ldots,5`$. The three root doubles forbid exactly those same pairs as partners of $`x`$ in its triple. Every allowed pair is a nonedge, so the number of crossing edges is the sum of its two degrees. This is at least two, with equality for the two ends of the path. Thus $`h=3`$ and the minimum $`j`$ is two. After dropping vertex 5, the split $`\{1,2,14\},\{3,4,7\}`$ has score 42.

## Replay

From the repository root with a C++20 compiler, run

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/pivot42.cpp" -o "$work/pivot42"
"$work/pivot42"
```

The numbers of recursive calls after selecting one through nine stars are

```text
220  26220  804344  4083415  1276100  8538  2  0  0
```

The program checks these counts and the nonexistence of a cover. A local replay took about 16 seconds and 100 MiB. This is a written reduction with a finite C++ search. The comparison with the linked searches and the [earlier exchange argument](exchanges43.md) concerns the score and retention guarantee at a prescribed root. No independent review is claimed.

[WildPivot42.lean](WildPivot42.lean) checks the example by kernel reduction. It uses [WildTraps](WildTraps.lean) for the matching and closed-set checks. Each colour lists its eight edges as sums of endpoint bits. The four theorems check the factorization, the rainbow six-set, the minimum 45 on all ten extensions and the displayed score-42 split. On each extension, choosing the two partners of the new vertex enumerates all ten splits. Illegal splits and sets with triples receive the sentinel 100. This Lean check covers the example only. For a separate replay, continue with the same shell variables and the pinned toolchain.

```sh
cp "$dir/WildTraps.lean" "$dir/WildPivot42.lean" "$work/"
toolchain=$(cat lean/lean-toolchain)
cd "$work"
export LEAN_NUM_THREADS=1 LEAN_PATH="$PWD"
for m in WildTraps WildPivot42; do
    elan run "$toolchain" lean -j1 -s64000 -M1650 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
elan run "$toolchain" leanchecker -v WildPivot42
```
