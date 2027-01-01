# A degree bound for five triples

Research checkpoint, 12 December 2026. The [coordination note for #155](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056) lists order 15 among the seven cases open at the time. The question is [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). Its upper bound must hold for **every** minimum proper colouring. The degree bound below gives a sufficient test on a particular colouring at order 15. Its sign in general is open.

The [earlier large-order result](../../results/wild-number-complete-graphs/) and [NOELOO6's subsequent work](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37) leave this order open. I use the latter's [two-block cut reduction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md), [first-triple setup](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/first-triple.md) and [count by halves](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/half-splits.md). The step here is to combine **all five choices of the first triple** with weights determined by their degrees.

[Three-point teams with exceptional colours](triple-teams.md) give sufficient conditions at all seven orders. The note includes twelve team-respecting colours at order 15 and arbitrary near-one-factorizations of nine teams with two exceptions at order 27. The unrestricted cases remain open.

[Conditional overlap bounds](conditional-overlap.md) constrain the joint blocking counts for two disjoint outside triples, including repeated closures. This is a separate test of proposed counting data.

The [rooted start bound](rooted-starts.md) guarantees at least thirty choices of the six ordinary vertices with no triple colour and at most four double colours meeting the root. Each has at least six admissible splits. Finding a successful completion on the last nine vertices remains open.

[Best split scores](start-cuts.md) use the pairs missed by doubles to score all ten cuts. At any fixed root at least 108 six-sets admit a score at most 48, and at least 904 admit a score at most 49.

### Order 15 at a prescribed root

[Five commuting colours](many_commuting.md) in the completed one-factorization give at least **43 winning partitions** and **10,449 distinct choices of ten wild edges** for every prescribed deletion. This includes arbitrary proper redraws of any ten colours of the binary factorization. The proof uses [integer certificates](many_commuting.txt) and a [standalone checker](many_commuting.py).

A start is a six-set which, together with the root, has no tripled colour and admits a legal split into two triples. The score in each row is an upper bound. The counts include all starts at lower scores.

| Score at most | Distinct six-sets guaranteed at every prescribed root | Additional information |
| ---: | ---: | --- |
| 43 | [1](exchanges43.md) | The replacement proof keeps the root. |
| 44 | [4](structure.md) | Given any one ordinary vertex, some qualifying set avoids it. |
| 46 | [16](rooted-five.md) | Every prescribed root belongs to at least 71 rainbow five-sets. |

These improve on [one at 44](exchanges44.md), [two at 45](exchanges.md), [six at 46](extensions.md) and [nine at 46](structure-count.md). Each pair of vertices belongs to at least [eight rainbow five-sets](structure.md#eight-rainbow-five-sets-through-a-prescribed-pair). A score of at most 39 always suffices for completion.

The [rainbow count](WildRootCount.lean) and the [sixteen-start bound](WildTransfer.lean) are both proved in Lean from the one-factorization and its order. The [verification notes](rooted-five.md#checks-and-scope) explain how the finite extension checks apply to an arbitrary factorization. A [particular split at score 46](regroup46.md#a-failed-minimum-at-46) can still fail to complete.

If the prescribed root lies in a [rainbow six-set](pivot42.md), a start of score at most 42 keeps the root and at least four of the other five vertices. One example has minimum 45 on every direct extension of the whole six-set. A rainbow six-set need not exist through the root.

[Four unbalanced ordinary doubles](regroup46.md) guarantee completion after possibly splitting the same six vertices differently. This holds at **any score** if no colour occurs three times on the seven points and some legal split has four or more such doubles. Each counted colour occurs twice away from the root and its four endpoints meet the triples three to one. Under the same no-triple hypothesis, eight colours on the fifteen ordinary edges suffice. A [minimum-score split at 46](regroup46.md#a-failed-minimum-at-46) can fail. In the [score-44 example](regroup44.md#a-failed-split-at-44) the unique lowest-scoring legal split fails and the smallest successful score on these six points is 50. See also the [score-43 proof](regroup43.md) and [quantitative bounds at score 42](regroup42.md).

[Five profiles at score 43](profile.md) guarantee a completion with the split fixed, using only the colours of the 21 edges on the seven points. [Regrouping](regroup.md) keeps these points and changes the split. It gives a split of score at most 48 with at least one unmarked triple through every exterior point, or a split of score at most 52 with at least two through each point. Neither property alone gives a partition into three unmarked triples. The two additional [completion criteria](regroup.md#statement-and-application) require bounds on the distribution of the marks.

The [original four completion tests](exchanges.md#completion-tests-on-the-ordinary-edges) can all fail at every root. [Additional tests](avoid.md) cover the binary and cyclic examples. On the remaining nine points, [two tests on distinct blocked triples](completion.md) guarantee completion of the chosen split. There are also [legal splits at 43, 44 and 45](completion.md#trapped-splits-at-all-three-scores) that fail until the six points are regrouped. The general order-15 case remains open.

A split of the completed $`K_{16}`$ into two teams of eight guarantees ten wild edges after **any prescribed deletion** whenever [at most four colours mix internal and crossing edges](four-mixed.md). This extends Krystian Boruszewski’s [three-exception theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/three-exceptions/README.md#what-if-the-deleted-point-is-chosen-in-advance). With four mixed colours, [seven entirely crossing colours](seven-across.md) give at least **44** distinct winning partitions at every root and [six entirely internal colours](six-inside.md) give at least **26**. For five internal and six crossing colours a [weighted count](four-mixed.md#price-test) guarantees a survivor. The [Lean reductions](four-mixed.md#what-lean-checks) use the prior theorem and external finite checks. The unrestricted order-15 problem remains open.

In [every one-factorization of order sixteen](ten.md), **at least ten vertices** can each be deleted so that ten wild edges suffice on the remaining fifteen vertices. Equivalently, any seven proposed vertices contain a winning deletion. The wild edges may differ. This strengthens the [nine-deletion theorem](nine-deletions.md), following bounds of [eight](eight.md), [seven](nine.md), [six](six.md) and [four](four.md). The [Lean reduction](ten.md#verification-and-scope) uses four prior inputs and three new finite exclusions. The prescribed-deletion question remains open.

The [weight lemma](parity.md) and [regular split lemma](regular.md) for eight proposed vertices are proved in Lean without finite searches. The [reduction to nine winners](nine-deletions.md#conditional-lean-reduction) uses three prior inputs and two C++ exclusions. In particular, [any seven-set of weight six](two6.md) contains at least three winning deletions.

The [ten-vertex reduction](seven.md) uses seven-sets that may include a point outside the ten. [Lean](nine.md#what-is-proved-in-lean) proves the counting alternative for every ten-set and the reduction to the stated prior results and three further finite exclusions. The exclusions use exhaustive C++ searches.

[Every eleven vertices contain seven with at most seven pairs of same-coloured edges](seven11.md). The threshold of eleven is sharp. [Lean](six.md#verification-and-scope) verifies this lemma, the ten-vertex example and the reduction to the earlier six-set result and three seven-set tests. The tests use exhaustive C++ searches.

In a [six-set using exactly fourteen colours](rootcount.md), **at least three of its vertices** can be deleted with ten wild edges sufficient on the remaining fifteen vertices. This uses the regrouping results above and Krystian Boruszewski’s criteria. One example without a rainbow six-set has at least ten such deletions across the whole graph. The proof combines a written reduction and four finite C++ searches.

The [four-deletion verification](four.md#lean-scope) proves that at least 28 rainbow five-sets avoid any prescribed pair and at least 11 avoid any prescribed triple. It also verifies the reduction to an abstract search in Lean. The concrete C++ exclusions are separate.

[Every eleven vertices contain a rainbow five-set](rainbow11.md). This cannot be reduced to ten. The upper bound uses a seven-vertex covering argument and a finite search. [Lean](WildFourTen.lean) verifies an explicit one-factorization with a ten-vertex set containing no rainbow five-set.

The [Lean replay for starts and regrouping](verify_extensions.sh) checks 150 supporting declarations across 18 modules. From `lean/` run `lake env bash ../research/wild-number-complete-graphs/verify_extensions.sh`. Each linked proof distinguishes the Lean lemmas from the written reductions and the C++ or Python searches. In particular, the score-43 search uses C++ for the pair and triangle tests. Lean checks the initial counts of individual stars. At score 44 it checks the parity budget, the charge on the five matching types and the explicit example. At scores 45 and 46 it checks the arithmetic restriction on possible rows, a price identity, local losses and a second example. The assignment and cover searches use C++.

[Simultaneous closures of two triples](paired-closures.md) bound the number of splits in which both triples and their union are closed. The bound allows repeated closures and applies to every odd order from 11.

## The test

In a proper 15-colouring of $K_{15}$ each colour consists of seven edges, since the 105 edges exhaust the 15 capacities. Each vertex misses one colour and each colour misses one vertex. Complete the matchings by pairing each missed vertex with an added root in its missing colour. Call a set closed if some completed matching pairs all its points within it.

A triple of ordinary points is **eligible** if it does not form a closed four-set with the root. For each eligible triple $A$ let $N_A(d)$ count the unordered partitions of the other twelve ordinary points into four eligible triples, exactly $d$ of which form a closed six-set with $A$. Put $N(d)=\sum_A N_A(d)$ and let

```math
L = 12N(0)-18N(1)-8N(2)-3N(3).
```

**Claim.** At least $\lceil L/60\rceil$ partitions into five triples give ten wild edges, by taking a tree in each triple. In particular, $L>0$ implies the conjectured equality for this colouring.

**Proof.** For one partition into eligible triples draw a simple graph on its five triples. Join two when their union is closed. There is no multiplicity even if more than one colour closes the same set. For any completed matching, a disconnected union with the five trees would have a component containing at most three of the six blocks, counting the root as its own block. Each component is a union of matched pairs, so it uses an even number of odd blocks. A smallest component must therefore consist of two blocks. Eligibility excludes a pair containing the root. Conversely, an edge of the simple graph witnesses a disconnected union for at least one colour. Deleting the root preserves connectivity in each test since it is a leaf. Thus precisely the edgeless graphs succeed. For completeness, every component of a wild edge set on the ordinary vertices has at least three points. A singleton would remain isolated for its missing colour, and a two-point component would remain isolated for the colour of its sole edge. Thus there are at most five components and at least ten edges.

Each partition contributes once at each of its five vertices to the degree counts. It contributes 60 to $L$ if it succeeds. If it fails, let $t$ be the number of nonisolated vertices. Every nonisolated vertex has $d+1\le t$. Its coefficient in $L$ is $12-60/(d+1)$, and an isolated vertex has coefficient 12. So the partition contributes

```math
60-60\sum_{d_v>0}\frac{1}{d_v+1}\le 0.
```

Summation proves the claim. Equality in the last inequality holds exactly for a clique together with isolated vertices. In particular, fixing the isolated coefficient at 12, no individual coefficient can be increased in a bound that must hold separately on every simple graph. For degree $d>0$ use a clique of size $d+1$.

## Computing the five counts

Fix $A$. For each six-subset $S$ of its complement, let $p_S(z)$ sum one monomial per eligible subdivision of $S$ into two triples. The exponent is the number of those two triples forming a closed six-set with $A$. For the 462 unordered bisections of the complement of $A$ we have

```math
3\sum_{d=0}^4 N_A(d)z^d
=\sum_{\text{bisections }(S,T)}p_S(z)p_T(z).
```

Each partition into four triples occurs once per pairing of its four parts, giving the factor three. The two factors only test incidences at $A$.

[The standard-library checker](anchor.py) constructs the closed sets, checks the one-factorizations and evaluates the subdivision formula. Run `python3 research/wild-number-complete-graphs/anchor.py` from the repository root. The binary example colours an edge by bitwise addition modulo two in each coordinate. The cyclic example uses midpoints modulo 15 on the ordinary vertices. The third input is [NOELOO6's score-40 example](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/score40-trap.json), retaining its point labels and numbering colours from 1.

| Input | Eligible anchors | Degree counts from 0 through 4 | $L$ | Guaranteed partitions |
| --- | ---: | --- | ---: | ---: |
| Binary | 420 | 2943360, 1471680, 241920, 20160, 0 | 6834240 | 113904 |
| Cyclic | 360 | 1324020, 692220, 124260, 11940, 720 | 2398380 | 39973 |
| Score 40 | 358 | 1320441, 649612, 109662, 8070, 225 | 3250770 | 54180 |

I cross-checked these five totals for each input by enumerating the 15,400 partitions of the complement of each eligible anchor on homelab. These are tests on known examples. No independent review or formal verification is claimed.

**Why an anchor-by-anchor proof cannot work as stated.** In the last input the anchor consisting of points 2, 6 and 12 has counts 3282, 2152, 490, 50 and 1. Its contribution is $-3422$ despite the positive global sum. One needs a joint inequality or further information about which graphs occur.

## Three teams of seven at orders 21 and 22

Suppose the 21 vertices of a minimum proper colouring of $`K_{21}`$ can be divided into three teams of seven so that at least 18 colours pair the team of the unmatched point internally and pair the other teams across. The wild number is **14**. At order 22 the same value follows when some vertex deletion meets this condition.

| Hypothesis | Winning partitions, at least | Verification of the partition bound |
| --- | ---: | --- |
| [At least 19 regular colours](three-teams.md) | 228,096 | [Lean](WildThree.lean) |
| [At least 18 regular colours and exceptions in at most two homes](three-exceptions.md) | 8,451 | [Lean](WildEighteen.lean) |
| [At least 18 regular colours](distinct-homes.md) | 1,008 | [Lean](WildProjection.lean) |

For all three rows, [Lean proves both bounds directly for proper colourings](WildThreeExact.lean), including the order-22 statement on all vertices. See the [examples](three-teams.md#distinguishing-the-hypotheses) and [verification scope](three-teams.md#what-lean-verifies). The unrestricted cases at both orders remain open.

## Repairs at orders 33 and 34

Partition the 33 ordinary points into triples, keeping a prescribed singleton at order 34. Call a partition eligible when just one colour fails and its two components each meet at least two triples. The [starting count](avoidance.md) raises Krystian Boruszewski’s [guarantee](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) for winning or eligible partitions from 25,898 to **33,260 per million**.

The [repair theorem](repair.md) guarantees a win or an eligible partition with at least **36 exchanges** that fix the failed colour and break at most two others. At least eight preserve any two successful colours named after seeing the partition. The [exchange bound and examples](switch33.md) show why choosing the start matters. The [cost-one theorem](cost-one.md) removes the earlier restriction to 311 distinct forbidden triples for a repair that breaks at most one other colour.

At least **39,721 layouts per million** win or are eligible. At least **7,715 per million** win or are eligible with a repair of cost at most one, and at least **234 per million** win or are eligible with seven distinct such repairs. If there is no win, at least **468 per million** have **thirteen distinct repairs of cost one** each.

In that case the [cycles of reversible repairs](cost-one.md#cycles-of-repairs-when-there-is-no-win) allow a single isolated triple on intermediate layouts. With at most 331 distinct forbidden triples, [cycles exist entirely within the eligible layouts](cost-one.md#cycles-entirely-within-the-eligible-layouts). For [Steiner colourings](cost-one.md#steiner-colourings), a counterexample would contain a nonempty family of eligible layouts each with at least 20 such neighbours in the family.

The [two-exchange bounds](two-exchange.md) give, in the absence of a win, at least **513 centres per million layouts** with at least nine cost-one repairs each. Reverse any one of them and there are at least fifteen continuations on disjoint points that keep the first two failed colours connected at the end, with at most two other failures. The same centre has three repairs with pairwise disjoint sets of new failures. A second test gives at least **601 centres per million** with seven cost-one moves each, any one of which extends to four repairs with disjoint failure sets. Allowing all the moves to cost two gives four such choices at 14,438 centres per million, five at 95 centres per million for at most 430 distinct forbidden triples and six at 42 centres per million for at most 308. [A matching argument](two-exchange.md#five-disjoint-repairs-or-three-frequent-sole-failures) gives at least 2,037 centres per million where either five moves have disjoint failures or there are at least 42 cost-one moves across at least three failure colours.

Either at least 471 centres per million give cost-one moves isolating triples in two different colours or there are at least $`10^{14}`$ disjoint cycles of length at most 62 entirely within the eligible layouts. For at most **254** distinct forbidden triples a periodic walk can keep any three consecutive failure colours distinct. At most **203** triples allow four consecutive distinct colours throughout. [Lean checks the local implications, pruning argument and transfer to the original graphs](two-exchange.md#verification).

The [three-colour count](three-colours.md) removes the previous limit of 366 distinct forbidden triples for paths with three different sole failures. If no layout wins, at least **1,318 centres per million** have 21 or more cost-one repairs and at least 24 ordered paths of this kind using different block pairs. At least **395.4 starts per million** can reach such a third failure colour in exactly two exchanges. The [Lean transfer](WildExchangeThree.lean) proves the centre and path bounds from the aggregate estimates. The bound on distinct starts is a separate written deduction.

These are written partial results with finite checks for the [crossing bound](repair.md#replaying-the-checks) and the [cost-one refinement](cost-one.md#replay). The unrestricted cases at orders 33 and 34 remain open.

### Few distinct forbidden triples

The [order-33 calculation](order-33/README.md) gives the sharp wild number **22** on both graphs whenever the 528 rooted labels give **at most 310 distinct triples**. It guarantees at least **75,124,955,464,023 wins** and **170,738,535,146 distinct starts** requiring two exchanges. This applies at a prescribed root and includes every Steiner triple-system colouring and all redraws of up to eight colours. Under the stated incidence conditions, [counting alternating squares](order-33/steiner-redraws.md) gives the same wild number with smaller guaranteed counts for redraws of nine or ten colours, including any ten of an anti-Pasch system.

If the root is free at order 34, at least **2,610 alternating squares** suffice. At the chosen root at least **2,193,791,643,440 distinct starts** require two exchanges. [Lean proves the new square bounds](WildNearBound.lean) and [transfers the estimates at 310](WildNearApply.lean) to the graph results. An [example with exactly 310 triples](order-33/dense-pairs.md#an-example-at-310) includes two starts that reach the same win by different pairs of exchanges. The probability estimates have a [computer-assisted proof outside Lean](order-33/audit.md).

### When two exchanges win

Here are sufficient conditions for the sharp wild number **22**, on both graphs at a prescribed root. For the first two, a new perfect matching may take any edges from the union of two old ones. Different new colours can use different pairs.

| Hypothesis | Distinct winning partitions guaranteed | Two exchanges |
| --- | ---: | --- |
| [Two cyclic matchings per colour](circle-switches.md), or the more general mixture of row and split matchings | 132 | A failing start with two winning continuations after the same first move |
| [Two matchings per colour from the thirteen-move example](switch-prices.md) | 5 | A fixed list of 196 pairs of exchanges works for every such recolouring |
| [Three teams of eleven with at least 31 regular colours](three-teams-33.md) | 120,982,740,480,000 | A failing start with three winning continuations after the same first move |
| [At least 30 regular colours](three-exceptions-33.md) on three teams of eleven | 16,000,000,000,000 | Two exchanges in either order to each specified win |
| [At least 29 regular colours](four-exceptions-33.md) on three teams of eleven | 51,849,745,920 | Two exchanges in either order to each specified win |
| [At least 21 regular colours at two of the homes](two-homes-33.md) on three teams of eleven | 58,000,000,000,000 | Two exchanges in either order to each specified win |

[Lean](verify_two_exchanges.sh) proves the first two statements from the specified factorization hypotheses. The counts for teams of eleven combine written arguments with Lean checks of the [first estimates](three-teams-33.md#verification), the [bounds with three or six special colours](three-exceptions-33.md#verification) and the [four-exception bound](four-exceptions-33.md#verification). The last of these uses a separate finite enumeration when all three teams have an exception. The starts in the first and third rows can depend on the colouring. In the second row the fixed start can itself win.

[Distance exactly two](two-isolated-triples.md) follows whenever **any** winning partition exists. There are then at least **100** distinct starts from which no single exchange wins but two exchanges on four different triples win in either order. Separately, every specified win can be reached from at least 100 starts failing on two isolated triples. The [Lean proof](WildRepairDistance.lean) checks both implications.

A [bound on distinct starts](repair-density.md) holds for every factorization. If there are $`W`$ winning partitions at a fixed root, at least $`\lceil W/440\rceil`$ partitions at that root require exactly two exchanges. For instance, 29 regular colours give at least **117,840,332** such starts. The [Lean proof](WildDensityFinish.lean) also gives stronger bounds when fewer colours close the same four-set through the root.

[Five triangular prisms](prisms.md) give a family with one common failing start and two fixed exchanges on four different triples. Every single exchange fails, and the two prescribed exchanges win in either order. Each intermediate partition has exactly one failure. The [Lean proof](WildPrismRepairs.lean) checks the outcomes for all permitted matchings.

[Alternating six-cycles](six-cycles.md) give another simultaneous repair with the same pattern of failures. The [Lean proof](WildSixRepairs.lean) covers 462 partner maps. Some examples have at most 27 regular colours even if the root and the teams can be changed.

[One six-cycle change per matching](switched-columns.md) permits **all 33 colours to change**. There are at least **1,188** winning partitions and the two-exchange conclusions above apply. The [Lean proof](WildColumnWins.lean) uses an individual condition on each partner map. An example has at most three regular colours for any choice of root and teams.

[Switching at all five steps](cycle-moves.md) allows the same two exchanges to win for every choice in the family. Every single exchange fails. In one example the numbers of failures are exactly 7 initially, 2 or 5 after one exchange and 0 after both. [Lean excludes any one-switch description of that example](WildCycleExclude.lean), even with a different root and teams.

[Permuting 55 triangular prisms](sectors.md) allows the home to vary on each of six sets in every matching. At most eleven arbitrary triples of origins suffice for the [Lean theorem](WildSectorFinish.lean). It gives the sharp value **22** at both orders and at least **100** failing starts requiring two exchanges. A count using the orthomorphism graph gives over $`3\cdot10^{48}`$ labelled factorizations up to colour names.

## Further work

[Counting surviving subdivisions of nine points](surviving-subdivisions.md) turns a positive margin in the two-frame test into an explicit fraction of winning partitions. The [order-51 proof](order-51/) now covers all 225 counts above 1,050. Combined with the earlier cases, this proves the formula at orders 51 and 52 and completes the range from 47 onward.

The [order-43 proof](order-43/) gives the sharp value 29 at orders 43 and 44. The unrestricted conjecture, including order 15, is still open.

The [seven-point argument](order-37/) proves the sharp value 25 at orders 37 and 38. For each minimum proper colouring at order 37, more than one in 3,500 partitions into eleven triples and one four-set succeeds. The [component counts](order-37/components.md) and [replay](order-37/audit.md) give the quantitative margin.

The [subdivision argument](subdivision/) proves the sharp values 13 at 19 and 20, 17 at 25 and 26, 21 at 31 and 32, and 30 at 45 and 46. For the odd orders, the uniform success proportions are greater than 1 in 2,000, 1 in 400, 1 in 130 and 1 in 20,000 respectively. The [record](subdivision/audit.md) describes the sources, scope and exact checks.

The [order-39 proof](order-39/) gives the sharp value 26 at orders 39 and 40. On a passing nine-point frame it compares the [energy required for every subdivision to fail](order-39/frames.md) with an [upper bound from marking one or two exterior triples](order-39/marks.md). The [audit](order-39/audit.md) records the check over all 385 rooted cycle types.

The cases above, [Theorem 3.23 of the paper](https://arxiv.org/html/2610.22142v1#S3) and [Boruszewski's results](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37#results-by-graph-size) cover every order except 15, 21, 22, 27, 28, 33 and 34. In particular the formula holds at every order from 35 on. These are partial results on one conjecture.
