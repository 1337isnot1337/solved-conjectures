# Sources and audit for multiple inputs

[Chung, Erdős and Graham, *Minimal decompositions of hypergraphs into mutually isomorphic subhypergraphs*](https://doi.org/10.1016/0097-3165(82)90023-1), [1982, pp. 241 and 251](https://fanchung.ucsd.edu/ron/papers/82_05_hypergraph_decomposition.pdf#page=11), define the problem and give the general bounds in Theorem 5. [Chung's problem list](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/HypergraphDecomposition.html) asks for the function in general. The printed exponents for k simultaneous inputs are $`r-1-r/k`$ and $`r-1-1/k`$. The [present result](README.md) addresses orders up to constant factors, including logarithms. For $`k\ge3,\ r\ge4`$ the manuscript gives a general lower bound and proves the matching order whenever $`2k\ge r+9`$ or $`12k\ge11(r-2)`$. In uniformities at least six the upper bound for $`3\le k\lt\min\{(r+9)/2,11(r-2)/12\}`$ remains open here.

This is part of [Cinna Davis's](https://itsdavis.com/) research project with Codex. [Triple systems](https://github.com/1337isnot1337/solved-conjectures/pull/1519) and [two odd-uniform systems](https://github.com/1337isnot1337/solved-conjectures/pull/1723) have different parameters. The [simultaneous alignment argument for triples](https://github.com/1337isnot1337/solved-conjectures/blob/2378e50d2badbbd7d95405ae7813f18f0f748271/research/ulam-triple-decompositions/simultaneous.md) motivates leaving one row free. The two-input switching count gives a way to obtain weighted tails for a single target. The [dense unavoidable hypergraph proof](https://github.com/1337isnot1337/solved-conjectures/tree/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs) is an essential dependency both below the critical range and on projections. It is a written argument without independent review. The new steps here include the extension below the dense range, projection bounds on products of degrees, the equality analysis of row obstructions, and a simultaneous switching argument whose squared row counts control conflicts.

## Bounded prior-resolution search, 12 December 2026

In addition to the [source audit for two odd-uniform systems](https://github.com/1337isnot1337/solved-conjectures/blob/5665a5ee335ce1d80449e6a3a7a84dab2af68403/research/ulam-triple-decompositions/odd/sources.md) and the [unavoidability audit](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/sources.md), I checked the multiple-input quantifier in the primary paper, the tracked cases, both permanent branches and relevant open and closed issues and PRs. Queries included the DOI, authors, Theorem 5, U-decompositions, simultaneous hypergraph similarity, mutually isomorphic subhypergraphs and unavoidable hypergraphs. Checks included arXiv, cited-by records, author pages, DataCite, Omega issues and problem text, Principia, formal-conjectures, Mathlib and AI result indices, the other venues in the linked audits, GitHub searches, Hexagon and Palomar. I found no earlier determination of this order. The access limitations of the linked searches apply, in particular rate limits on forward citations and incomplete indexing. The known sunflower estimates and the older unavoidable hypergraph estimates do not contain the simultaneous logarithmic improvement.

## Proof checks

* At fixed positive profile tolerance, the retained neighbourhood has a positive proportion of the edges. Projection multiplicities are taken in the original partite input, so projected pieces lift using all those completions. The projected maps need not respect the original ordering of the b classes.
* At $`k=r`$, choosing arbitrary orders can fail to give strict inequalities. The heavy singleton of A must be avoided in the pair obstruction. The vanishing of all pair weights in an input with a triple obstruction prevents later choices from spoiling earlier ones.
* Each switching operation assigns all image coordinates in every target. The pair count includes hits with the same source edge but different target rows. Repetitions in column images and conflicts of row choices are charged separately.
* In the lower examples, the vertices within a group have a fixed role. A j-set in a block edge therefore prescribes j **different** evaluation positions. The union bound counts maps of only one block.

Run `python3 check.py` in this directory for the [finite checks](check.py). They cover 2,880 orders for the sparse extension, examples of exact equality before the column adjustment for four and six inputs, and 240 exact independent mask convolutions of three to six targets for binary cube links. The proofs for general parameters are analytic. No independent mathematical review, external refereeing or Lean verification.


The [four-set argument](four.md) uses the known four-uniform unavoidable result below its critical range. In eighths of the density exponent, the row conditions have thresholds 11, 19 and 27. The [additional finite test](four_check.py) checks all row inequalities on 31,881 ordinary triples of integer profiles and classifies two exceptional configurations in its chosen family. Run `python3 four_check.py` in this directory. The exceptional configuration has its own [link proof](four-links.md), including the loss from distributing the edges over several centres. This is a general argument for three inputs and arbitrary n sufficiently large.

## One fewer input than positions

The [q-input extension](one-less.md) uses an [asymmetric branching order](strip-order.md) below the transition. The proof charges delays to positive scores. If a potential failure would leave very little weight for the final position, the proof restarts with that position or one adjacent to it. At the transition the [row argument](one-less-rows.md) uses a two-level tree on projected pairs, a sunflower in larger projections, and the triple projection a second time to permute the mates of the one possible full marked triple. The [equality case](one-less-links.md) switches in links through a succession of fresh centres. The concentration loss from the number J of centres is included in the logarithm of the per-centre target. The powers saved by the row inequalities are uniform after taking a limiting profile and fixing a sufficiently small tolerance.

Run `python3 strip_check.py` for [6,480 ordering checks](strip_check.py) and `python3 one_less_check.py` for [row and link checks](one_less_check.py). In a finite family of supermodular profiles in five through eight positions the latter tested 1,383 ordinary cases, including 84 with a full marked triple, and four configurations of the exceptional kind. These programs check selected cases of the inequalities with exact arithmetic. The proofs of the ordering lemma and of the row choices do not assume that every supermodular profile is generated by the programs.

A further check of the title, the simultaneous formulation, [the primary text](https://combinatorica.hu/~p_erdos/1982-07.pdf) and Chung's problem list found no earlier resolution in this range. One search match, [Shu, Wu and Xue on unique subhypergraphs](https://arxiv.org/abs/2606.02546), concerns how many subhypergraphs occur uniquely within a single host. The present problem asks for isomorphic partitions across several hosts. This extension has the same limits on novelty searches and review as above.

## Three systems of five-sets

The [five-uniform result](five.md) has a computer-assisted proof. The only computational dependency is the [finite ordering lemma](five-sparse.md). In particular the [critical row inequalities](five-rows.md) have a written proof. At this scale the triple marks can compete within one input. The sum of the next projection maxima prevents simultaneous competing marks in two inputs. The complement of a row of maximum terminal increment bounds both the remaining pair weights and the remaining triple weights. The equality argument uses link sizes with two targets, one of which can lose the square of the number of centres.

On 12 December 2026 both engines returned `unsat` for all three linear-real-arithmetic formulas in [five_order.py](five_order.py) on homelab. The cvc5 run also enabled generation and internal checking of proofs. The two solvers share the same Python encoding. These checks do not constitute independent mathematical review, and the argument has no Lean verification. To reproduce the checks in an isolated Python environment, run the following from this directory.

```sh
python3 -m pip install z3-solver==5.5.0.0 cvc5==1.5.0
python3 five_order.py z3
python3 five_order.py cvc5
```

The bounds and the uncovered case use the same source and prior-resolution search as the one-fewer-input argument. The separate two-input odd proof applies to pairs. The present three-input proof concerns simultaneous partitions with a single correspondence of the pieces across all three hosts.

## Two fewer inputs than positions

The [new argument](two.md) is analytic. In the [sparser range](two-sparse.md), a consecutive run of positive scores charges the interval's total rate at every position of the run. This permits [two different initial orders](two-choices.md) near the transition and [two initially fixed positions](two-fixed.md) further away. The [seven-position order](two-seven.md) uses unequal remaining rates. Failure of every eligible choice would give a pairwise intersecting graph with no isolated vertices. Its star contradicts the total weight outside an exception.

At the transition the [row choices](two-rows.md) use the triple projection bound with the actual largest triple weight H. This is important when several four-sets obstruct the same row. Then all potentially harmful triples in an input attaining H share a position, so avoiding one column suffices. For a single four-set and a triple in different inputs the four-set is arranged first, reserving a quarter of the total weight as slack for the later permutation. The [link case](two-links.md) handles equality at one column, including a possible pair of disjoint marked triples on six positions.

Run `python3 two_check.py` for the [supplemental ordering tests](two_check.py). On 12 December the exact arithmetic tests checked 7,663 orders in seven through eleven positions, including 577 starts in the separate seven-position lemma. They check all intervals in each returned order. They sample the space of supermodular profiles and are not needed for the proof.

A fresh check of both permanent branches, the primary paper and problem list, the title, DOI, author and U-decomposition aliases, GitHub issue and repository searches, DataCite, Hexagon and Palomar found no earlier resolution in this range. The two Palomar matches to the U-decomposition query concern Steiner systems and triangle designs. The same limitations on bibliography searches and independent review apply as above. The seven-position result has five inputs and is separate from the three-input five-uniform result.

## Four systems of six-sets

The [six-position proof](six.md) uses a [single formula in linear real arithmetic](six_order.py) for the sparser portion of the deletion range, with 180 representative permutations and 65 real variables. On homelab on 12 December 2026 Z3 5.5.0.0 and cvc5 1.5.0 both returned `unsat`, the latter with proof generation and internal proof checking. The shared encoding is described in the proof. Reproduce with the same package versions as for the five-position verifier.

```sh
python3 six_order.py z3
python3 six_order.py cvc5
```

The [other sparse estimates](six-choices.md) use unequal middle rates to cover two consecutive positions. With an exception prescribed second, each unsuccessful start would supply an edge on the eligible starting positions. A family of mutually intersecting edges is too expensive in total weight. The [critical estimate](six-rows.md) uses disjoint safe pairs on five columns when the union of several obstructing four-sets covers every position. The argument distinguishes an upper bound on the weight of a column triple from an upper bound on any triple including the row. The weighted complement of the row is essential for the last comparison.

This case uses the same source and prior-resolution checks as the preceding extension. No independent mathematical review or Lean verification. The earlier study of triples concerns uniformity three, and the five-uniform result has three inputs. This four-input case leaves the order for three systems of six-sets open.

## A growing gap

The [new range](band.md) includes every fixed gap for large enough uniformity. The [one-centre tree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/bb4cecb301b4f2c2ea5a06fb36045612f568ad19/research/unavoidable-hypergraphs/sparse.md) supplies a common piece below the critical window. In the window a loss in the maximum over columns can remove an obstruction that was possible when maximizing over all positions. In particular choosing two rows of positive terminal increment limits how large the remaining marks can be, and rules out a large compulsory mark in A whenever a mark is still active in another input.

The proof uses the pair alternative with a cap on column-pair weights. If an R pair weight exceeds this cap, one of its endpoints is used as row. The uncapped estimate must still be used to determine whether a mate is allowed in the first column. The final pair average uses the vanishing of the first mean increment in every R. All of these steps are analytic.

For this extension I rechecked the [problem list](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/HypergraphDecomposition.html), [Theorem 5](https://fanchung.ucsd.edu/ron/papers/82_05_hypergraph_decomposition.pdf#page=11), both branches, issue and PR matches, the title, DOI, U-decompositions, mutually isomorphic subhypergraphs and simultaneous hypergraph similarity, including DataCite, Hexagon and Palomar on 12 December. The same two design results came up in Palomar. I found no prior determination of the order in this range. The preceding search limitations and absence of independent review or Lean verification apply.

## From a growing gap to half the uniformity plus a constant

The [half-range argument](half.md) uses the earlier source checks, including the primary statement in Theorem 5 and the [sunflower theorem](https://arxiv.org/pdf/2110.11319#page=2). In a projection on b positions the kernel is the integer part of $`(b-1)/2`$. Its size plus one is $`\lceil b/2\rceil`$, giving the denominator in (2). The [one-centre estimate](https://github.com/1337isnot1337/solved-conjectures/blob/bb4cecb301b4f2c2ea5a06fb36045612f568ad19/research/unavoidable-hypergraphs/sparse.md) suffices in this range of k even at uniformity 17.

In the exceptional pair case it matters that a pair of columns avoiding the heaviest singleton in A still avoids it after adding the A row. If the two columns use that singleton, their pair in J must differ from its maximizing pair. For large marked sets the estimate compares the full maximum with the maximum after omitting the row. It applies to every larger column set, in every order. The last average distinguishes whether the first column is excluded from the choices, included in every choice or unrestricted. This is a written proof with author checks only. No independent mathematical review or Lean verification.
