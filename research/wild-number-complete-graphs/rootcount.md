# Winning deletions in a six-set using fourteen colours

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In any one-factorization of $`K_{16}`$, fix a six-set $`C`$ whose fifteen edges use exactly fourteen colours. **At least three vertices of $`C`$ are winning deletions.** That is, after deleting any one of those vertices, ten wild edges suffice for the resulting colouring of $`K_{15}`$.

Equivalently, among any four specified vertices of $`C`$ at least one is a winning deletion. We prove this by testing the four as candidate roots, keeping the other two ineligible as roots throughout. For completions with more than two vertex symmetries, Krystian Boruszewski’s [stronger symmetry result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/order-four/README.md#klein-four-group-actions) already gives every prescribed deletion.

This is a condition on the [order-15 case](README.md) of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). Krystian Boruszewski proved the [unrestricted order-16 result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md), including [the fourteen-colour base](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/one-repeat.md). His [prescribed-candidate search](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives four winning deletions **in a rainbow six-set**, where all fifteen colours occur. We use that result below. The new bound locates three winning deletions **in each fourteen-colour six-set**. A prescribed root may still be outside this guarantee. Even the existence of such a six-set can fail, as in the cyclic example below.

## Which seven-sets supply a winning root?

Write $`U`$ for seven vertices and $`z`$ for a candidate in $`U`$. Discard $`U`$ if any colour occurs three times. Each remaining colour used twice is a double. Split $`U\setminus\{z\}`$ into triples $`A,B`$. The split is legal if no double covers exactly the root and one triple. Define

- $`n`$ as the number of doubles and $`h`$ as the number meeting $`z`$,
- $`w`$ as the number of those $`h`$ whose opposite edge joins $`A`$ to $`B`$,
- $`j`$ as the number of other doubles meeting the sides twice each.

The [score](profile.md) is $`36+h+3j`$. The 21 edges use $`21-n`$ colours, leaving $`n-6`$ absent. Exactly $`n-h-j`$ ordinary doubles meet the sides three to one. In the table, a legal split with $`j`$ at most the given entry suffices. A dash supplies no test.

| $`h`$ | $`n=6`$ | $`n=7`$ | $`n=8`$ | $`n=9`$ | $`n=10`$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 2 | 2 | 2 | 2 |
| 1 | 1 | 2 | 2 | 2 | 2 |
| 2 | 1 | 1 | 1 | 1 | 1 |
| 3 | 0 | 0 | 1 | 1 | 1 |
| 4 | Special | 0 | 0 | 1 | 1 |
| 5 | — | — | — | 0 | 0 |
| 6 | — | — | — | — | 0 |

**Special.** At $`(h,n)=(4,6)`$ use legal splits with $`j=0`$. It suffices to have one with $`w\ge2`$ or two distinct ones with $`w=1`$.

These tests combine Boruszewski's [endgame through score 40](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#which-starts-of-score-40-finish), [two-split test](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity40.md#two-narrow-splits-on-the-same-rooted-seven-set-guarantee-ten-wild-edges), [score 41 with one crossing](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md), [score 42 with two crossings](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md) and the [score-43 completion theorem](regroup43.md) when $`n-h-j\ge4`$. In the special case a split with $`w=1`$ either already works or has one of the five remaining single-crossing profiles. Two such remaining profiles on distinct splits suffice. Regrouping can change the split but keeps the root. A successful layout gives five ordinary triples. Two edges forming a tree in each give the required ten by the [closed-pair reduction](README.md#the-test).

## Necessary exterior stars

Suppose the four specified roots all fail. Label the base $`0,\ldots,5`$ with edges $`01,23`$ in colour 0. All other edges have distinct colours $`1,\ldots,13`$ and colour 14 is absent. The two excluded base vertices can be the endpoints of one repeated edge, one endpoint of each, one endpoint and one uncovered vertex, or both uncovered vertices. Representatives are $`01,02,04,45`$ respectively.

For an exterior vertex its **star** records the six colours of its edges to the base. Of the ten exterior vertices, exactly eight have no spoke in colour 0. Indeed, precisely the two distinct mates of 4 and 5 in that colour violate this rule. Use these eight stars. Call a star carrying colour 14 a **carrier**. At least four of the eight are carriers, since the six base vertices have six distinct mates in that colour.

The [checker](rootcount.cpp) adapts the [pair and triangle search](exchanges43.md). It enumerates the six-tuples of distinct nonzero colours, each free at the corresponding base vertex. A star is retained only if the following tests pass.

1. The seven-set consisting of the base and the centre gives no win at any specified root.
2. Replacing any one base vertex with the centre gives no rainbow six-set. Such a set would contain at least four winning deletions by the cited rainbow result. At most one lies outside $`C`$, leaving at least three in $`C`$ and therefore at least one of the specified four.

For a pair of stars reject equal colours at a common base vertex. Form a **list** of possible colours of the edge joining the centres. A listed colour must be absent from both stars. For each of the six ways to omit one base vertex, combine the other five with the two centres. Require that the seven-set gives no win at any of the specified roots still present. The true joining colour must pass all six tests.

## Testing a selection

**Capacity.** On the base with $`k`$ selected centres each colour has at least $`k-2`$ edges. Of its eight edges at most $`10-k`$ can touch an unselected vertex. For $`k\ge3`$ use the possibly weaker lower bound $`\min(k-2,4)`$. Count the known edges plus one for every joining list containing that colour. This upper bound must reach the lower bound. At equality every listing of the colour is forced. Discard conflicting forces and empty lists, and remove forced colours from other lists at their endpoints. At most two lists at one centre can be confined to colours 0 and 1.

**Triangles.** For three selected centres try distinct colours from their three lists. The capacity bound for three centres requires colour 14 on some join if all three stars lack it. For each assignment combine the three centres with each of the fifteen four-subsets of the base. Require that none of these seven-sets supplies a win at a specified root still present. Reject if there is no surviving assignment. When the product of list sizes is at most twenty the program also restricts the lists to colours used by surviving assignments. A longer search can stop at its first survivor. The true assignment always survives under the failure hypothesis.

**Enumeration.** Order carriers first. Within the carriers sort by the least image of the tuple under base permutations preserving the doubled matching and the four candidate roots, then by the tuple itself. Such a permutation acts on the colours by the old edges and fixes the absent colour. In each possible selection its least carrier can be taken to be an orbit minimum. Sending that carrier to its least image preserves the orbit keys of every carrier and puts a minimum first. Order other stars lexicographically.

Search increasing sequences, requiring the first four stars to be carriers. The program precomputes lists for pairs including a carrier. On choosing a carrier, intersect the remaining candidates with the later stars having a nonempty list to it. Other pairs are tested when selected. Apply capacity before and after the triangle tests on each extension to at least three stars. These tests can only remove impossible choices. For each fixed first pair, try third carriers in reverse order. A rejection on that triple also rules out the third carrier in every later position with the same pair. Its surviving list restrictions, if any, can likewise be reused. Testing triangles separately can leave incompatible choices in the search, which is harmless for exclusion.

## Checked counts

The mask is the sum of the two excluded vertex bits, starting at bit zero. The first column of counts applies the single-star win test. Retained stars also pass the rainbow test. Pair counts concern unordered pairs containing a carrier with a nonempty joining list. The last columns count prefixes surviving after selecting the indicated numbers of stars, including the first-carrier symmetry reduction.

| Excluded | Mask | Stars | Retained | Carriers | Pairs | Six | Seven | Eight |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 01 | 3 | 37,136 | 37,064 | 5,572 | 46,396,216 | 0 | 0 | 0 |
| 02 | 5 | 37,258 | 37,190 | 5,700 | 47,908,828 | 2 | 0 | 0 |
| 04 | 17 | 40,547 | 40,469 | 5,631 | 51,118,555 | 4 | 0 | 0 |
| 45 | 48 | 46,328 | 46,112 | 6,488 | 65,463,040 | 50 | 0 | 0 |

No selection of eight survives. The actual eight stars would survive if the four specified roots all failed. This contradiction proves the theorem.

## Checking the seven-set calculations

For each possible double on seven points the program records its contributions to ten cut values per candidate root. A balanced ordinary double contributes 7. A root double making a cut illegal contributes 16. Any other root double contributes one if the opposite edge is internal to one side. All other contributions are zero. Thus on legal cuts the total is $`7j+h-w`$. A table entry $`b`$ is tested by comparing with $`7b+h`$, since $`0\le h-w\le6`$. In the special case accept one value at most two or at least two values at most three. No illegal cut passes, since the largest threshold is fifteen.

The values occupy byte fields, five per word. With at most six root doubles and ten doubles in all, a field is at most $`6\cdot16+4\cdot7=124`$. To compare with a threshold $`L`$, add $`127-L`$ and test the high bit. Empty entries use $`b=-1`$ and the largest shift is 130, so no field carries. The root-double count sits separately above the five fields.

For a pair or triangle, first omit the unassigned joining edges. An existing triple already excludes the seven-set. Otherwise the program can skip a test when it fails to produce a win even after artificially increasing $`n`$ alone by the number of unassigned edges. Indeed those edges can only create a triple or add doubles, and their colours are distinct. The artificial $`n`$ bounds the final count from above, with the last column extended constantly if necessary. For each cut the allowed $`j`$ is nondecreasing in $`n`$ and nonincreasing in $`h`$. The actual $`h,j`$ can only increase and legality can only be lost. At the special entry, if $`h`$ stays four, adding ordinary doubles leaves $`w`$ unchanged. If it rises to four, the earlier $`j=0`$ cut already suffices. If the twenty edges before a pair join have only five doubles and no triple, they already use every colour. The branch for a joining colour absent on those twenty edges is then empty.

The checker compares the packed calculation with direct split enumeration on all single stars and a deterministic sample of pairs and triangles. These are implementation cross-checks. The proof uses the full search.

## An example without a rainbow six-set

Start with the [cyclic colouring](anchor.py). For each of the four colour pairs $`(1,4),(2,7),(3,8),(5,10)`$ interchange its two colours along their alternating cycle through 0. This preserves the perfect matchings. Before the changes no six-set uses more than thirteen colours. After them exactly 92 use fourteen and none uses fifteen.

Those 92 bases contain 947 distinct four-sets. Each such four-set contains a winning deletion by the theorem. The [example checker](rootcount_examples.py) verifies that every seven-set contains at least one of those four-sets. Consequently at least **ten of the sixteen vertices** are winning deletions. This inference alone allows six exceptions. For instance, $`\{1,3,6,8,9,11\}`$ contains no such four-set. The six deletions themselves may also work.

## Replay and scope

Run from the repository root with C++20 and Python 3.10 or later.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/rootcount.cpp" -o "$work/rootcount"
"$work/rootcount"
python3 "$dir/rootcount_examples.py"
```

A single mask argument replays just that row. A complete replay requires all four. On one local replay the four separate runs took about 332 seconds in total with peak memory under 650 MiB. The four exclusions use a single-threaded C++ computation and the reduction is a written argument. The example uses the Python standard library. No Lean verification of the new search is claimed.

A separate Codex review reconstructed the four orbits and all 251,504 admissible single stars. It matched the retained sets and the example, and checked samples of the pair and triangle tests against direct split enumeration. A second full replay reproduced all four rows.

On 26 December 2026 I compared the claim with the linked one-repeat result, the prescribed-candidate rainbow search, the endgame criteria and the existing prescribed-root results in this project. The distinction is the location and number of winning deletions under the fourteen-colour hypothesis. The general problem at order 15 remains open.
