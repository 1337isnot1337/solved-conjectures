# Two exchanges at orders 33 and 34

For every one-factorization on 34 vertices with a prescribed root, either there is a winning layout or the following holds.

* At least **513 layouts per million** have a single failed colour $`c`$ and at least **nine** exchanges that repair it while breaking a single colour. Choose any of these exchanges and call the new failure $`d`$.
* From the resulting layout we can reverse the exchange and then choose from at least **fifteen** second exchanges. The two moves use four distinct points and different pairs of blocks. They leave both $`d`$ and $`c`$ connected, with at most two other colours disconnected.
* At the same centre there are **three repairs with pairwise disjoint sets of new failures**, one of cost one and the other two of cost at most two. The first may be any of the nine. From any of these three neighbours, reversing its exchange and performing either of the others repairs every colour that was failing at the start and keeps $`c`$ connected at the end.

There is also a stronger conclusion for colourings with few distinct forbidden triples. For at most **366** such triples we can keep **one failure throughout** and change its colour twice, with three different colours in succession. For at most **201** we can continue indefinitely, changing the failure at every step and always keeping the preceding two colours connected at the next layout.

These are partial results on [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The [12 December 2026 coordination note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7655134056) lists orders 33 and 34 under #155. By [root completion](order-39/README.md#reduction-to-triples) they apply to every minimum proper edge colouring of $`K_{33}`$ and $`K_{34}`$, with any specified singleton in the latter case. A win gives 22 wild edges, two on each triple. The new estimates still permit a positive number of failures after the second exchange.

## The question about two moves

Partition the 33 ordinary vertices into eleven triples. Keep the root on its own. A colour succeeds when its matching connects the blocks after contraction. A win means every colour succeeds. A layout is eligible ($`E`$) if exactly one colour fails, with exactly two components each containing at least two triples. Its failed cut has a smaller side consisting of $`k`$ triples, $`2\le k\le5`$. A forbidden triple consists of the root mate of a colour and both ends of another edge of that colour. Write $`m`$ for their number after removing duplicates, so $`176\le m\le528`$.

Krystian Boruszewski's [one-failure theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure), [repair count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/repair-distribution.md), [conditional repairs](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/conditional-repairs.md) and [order-15 swap protection](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/swap-protection) are starting points. [PR #3155](https://github.com/1337isnot1337/solved-conjectures/pull/3155) gave two repairs from the same centre with disjoint sets of at most two new failures each. [PR #3830](https://github.com/1337isnot1337/solved-conjectures/pull/3830) gave many [repairs of cost one](cost-one.md) in the absence of a win. All of those repairs could break the same colour.

Here we need a first move and a compatible continuation **at the same centre**. In particular, a sequence alternating between the same two failures does not give three distinct failure colours. We use one test to protect a colour chosen after seeing the centre, another to control two different costs simultaneously and a third to continue the process.

First assume there is no win. We will also give a bound allowing wins. Write $`P`$ for an eligible centre with failed colour $`c`$. Let $`R`$ count the exchanges repairing $`c`$ and $`T`$ the sum of their costs, the numbers of other colours they break. For each $`d\ne c`$, write $`D_d`$ for the number of exchanges across the cut breaking $`d`$, including any that fail to repair $`c`$. Then $`T\le\sum D_d`$. Write $`L`$ for the number of cost-one repairs. As every cost is positive,

```math
L\ge 2R-T.
```

If $`s`$ is a cost-one repair breaking $`d`$, the only failure on $`P_s`$ is $`d`$. Reversing $`s`$ repairs $`d`$ and breaks $`c`$. A repair $`t`$ at $`P`$ preserving $`d`$ completes the two exchanges

```math
P_s \longrightarrow P \longrightarrow P_t .
```

The start of this path is selected along with the centre. There is no claim for an arbitrary starting layout. Distinct exchanges give distinct neighbours since each changed triple retains two points from exactly one of the original blocks.

### Thirteen repairs can all break the same colour

The [example](WildExchangeExample.lean) starts with the [one-cut example from #3155](switch33.md#two-examples). We exchanged colours on alternating cycles and repartitioned the edges of three matchings. The resulting rows give the mates directly, so the search is unnecessary to check the result. Use vertices 0 through 32 in consecutive triples and root 33. The only failure is colour 12, separating the first two triples from the rest. There are 507 distinct forbidden triples.

None of the 495 exchanges wins. Precisely the 162 exchanges across the cut repair colour 12. Their costs have the following distribution.

| Cost | 1 | 2 | 3 | 4 | 5 | 6 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Exchanges | 13 | 99 | 36 | 10 | 2 | 2 |

**All thirteen cost-one repairs break colour 3.** Thus even the count of thirteen from #3830, taken as a local condition, cannot by itself force two cost-one repairs breaking different colours at this centre. The example has winning layouts, so it says nothing against that earlier global alternative.

Starting at the centre, each of the thirteen has at least eleven winning second moves using four different points and a different block pair. There are 512 such ordered pairs. For example exchange 0 with 18 and then 8 with 19. This path goes from one failure to another and then to a win. It differs from the paths starting at a neighbour in the general result.

## Protecting one colour at cost one

The first test in the [calculation below](#the-three-tests) gives eligible centres with

```math
\sum_{e\ne c}D_e + D_d < 2R-q \qquad(d\ne c).
```

Thus $`L-D_d\ge q+1`$ for **every** choice of $`d`$. This many cost-one repairs avoid $`d`$. In particular a first repair $`s`$ exists. Apply the guarantee to the colour it breaks. If $`t`$ breaks $`e`$, the successive sole failures are $`d,c,e`$, all different.

| Maximum $`m`$ | $`q`$ | Eligible centres per million layouts, at least | Choices of $`t`$ after choosing $`s`$, at least |
| ---: | ---: | ---: | ---: |
| 366 | 0 | 350 | 1 |
| 333 | 8 | 750 | 9 |
| 301 | 18 | 350 | 19 |
| 207 | 35 | 650 | 36 |
| 176 | 40 | 2,400 | 41 |

At most eight other exchanges use the same two blocks as $`s`$. From the second row on we can therefore change the pair of blocks. In the last two rows the two moves can also use four distinct points, by the count below.

## A common centre for all colourings

The second test gives at least 513 eligible centres per million layouts with the following bounds for all distinct $`d,e`$ different from $`c`$.

```math
T+9\le2R,\qquad T+2D_d+100\le3R,\qquad T+2D_d+2D_e+36\le3R.
```

In particular $`L\ge9`$. For each $`d`$, let $`N_1,N_2`$ count repairs preserving $`d`$ with cost **at most** one and two respectively. Weight each cost by adding two if the repair breaks $`d`$. It then costs at least three unless it is counted in $`N_2`$. Relative to three the possible savings are two for a repair counted in $`N_1`$ and one for a repair of cost exactly two counted in $`N_2`$. Therefore

```math
3R-N_1-N_2\le T+2D_d,\qquad N_1+N_2\ge100,\qquad N_2\ge50 .
```

Choose any cost-one repair $`s`$ and protect its new failure $`d`$. The exchange $`s`$ itself is excluded. Among all other crossing exchanges at most $`(3k-1)+(33-3k-1)=31`$ reuse one of its points. Just four more use the same two blocks while avoiding its points. Hence at least $`50-35=15`$ choices remain. In these two moves at least three blocks change. A single exchange could change only two.

If $`N_1=0`$, all $`N_2\ge100`$ choices have cost two. At most $`9(11-k)+9(k-1)=90`$ crossing exchanges touch either block of $`s`$. At least ten choices therefore use **two entirely different blocks**. Reading any of the corresponding paths backwards repairs two simultaneous failures, passes through the sole failure $`c`$ and ends with the sole failure $`d`$. All originally failed colours are then connected.

### Three repairs with disjoint failures

Keep the same $`s,d`$. The last cost bound gives

```math
N_1+N_2\ge36+2D_e\qquad(e\ne c,d).
```

Choose a **cheapest** repair $`t`$ preserving $`d`$. There are two possibilities.

* If $`t`$ breaks just $`e`$, excluding the repairs that break $`e`$ reduces the sum $`N_1+N_2`$ by at most $`2D_e`$. At least **18** repairs of cost at most two preserve both $`d`$ and $`e`$.
* If $`t`$ breaks $`e,f`$, then $`N_1=0`$. Averaging the bounds with $`e`$ and $`f`$ gives $`N_2\ge36+D_e+D_f`$. At least **36** repairs of cost two preserve $`d,e,f`$. In this case we may choose $`t`$ disjoint from both blocks of $`s`$, then a third repair avoiding the points and block pair of $`s`$.

Taking any of these third repairs gives the three neighbours in the statement. Positive costs ensure that the neighbours are distinct. The cheapest choice used here need not be one of the fifteen continuations on disjoint points.

### Allowing wins

In fact let $`w`$ be the proportion of wins and $`p`$ the proportion of eligible centres satisfying the three cost bounds and having **no** winning repair. Then

```math
497w+p\ge\frac{513}{10^6}.
```

Thus even if there are wins, whenever they account for at most one layout per million, the same conclusions about the three repairs and two exchanges hold on at least **16 centres per million**.

Indeed the [starting estimate](cost-one.md#coarsenings-of-the-components) holds for twice the proportion of wins plus the proportion of eligible centres. Test 2 gives its three inequalities without any assumption on costs being positive. Subtract the mass of eligible centres failing the test as below. This gives $`2w`$ plus the proportion of passing centres at least $`513/10^6`$. There are at most $`9\binom{11}2=495`$ centres one exchange from any particular win. Discard these neighbours for every win. All costs at the remaining centres are positive, as required.

## Keeping the choice available

Consider the graph on eligible layouts, joining two when a cost-one repair at either takes it to the other. This is symmetric by reversal. Put $`M(P)=\max_{d\ne c}D_d`$. Every fixed failure colour occurs at most $`M(P)`$ times among the neighbours.

The third test gives the following lower bound for the sum of degrees inside $`E`$, denoted by $`D_E`$. Here $`N`$ is the number of layouts, $`e=\Pr(E)`$, $`U_{mk}`$ is the normalized charge bound of this test, and $`J_m`$ bounds the proportion of layouts with a sole failure isolating a triple and exactly two components.

```math
\frac{D_E-2\sum_{P\in E} M(P)}{N}
\ge 74\left(e-\sum_{k=2}^5 U_{mk}\right)-90J_m .
```

Indeed the test bounds $`L-2M(P)`$ before excluding moves leaving $`E`$. A newly failed colour has exactly two components since adding an edge between the two exchanged positions restores connectivity. A move leaving $`E`$ must therefore isolate one triple with the root. Its reverse crosses that cut and there are only $`3\cdot30=90`$ such exchanges. Use the [isolated-triple bound](cost-one.md#cycles-of-repairs-when-there-is-no-win) from #3830. With $`V_m`$ the same upper avoidance bound on 30 points, take

```math
J_m=\frac{\lfloor(3m-528)/2\rfloor V_m}{496}.
```

The checker verifies that the displayed lower bound exceeds $`2(h-1)e`$ for the following pairs, by substituting the [starting bound](cost-one.md#coarsenings-of-the-components) $`B_m\le e`$ after collecting the terms in $`e`$. The coefficient $`74-2(h-1)`$ is positive.

| Maximum $`m`$ | $`h`$ |
| ---: | ---: |
| 201 | 1 |
| 183 | 10 |
| 177 | 13 |

Successively delete a vertex $`P`$ with current degree at most $`M(P)+h-1`$. Emptying the graph would count every edge once and give at most $`\sum_{P\in E}(M(P)+h-1)`$ edges, contradicting the strict bound. In the remaining nonempty subgraph every layout has at least $`h`$ neighbours even after excluding any one failure colour. At each step exclude the failure colour from the preceding layout. Every three consecutive failures are different. In the last two rows one can also avoid reusing the last pair of blocks. Repetition of a directed edge yields a periodic walk with the same property. The walk need not be a simple cycle.

## The three tests

Use the [crossing enumeration](repair.md#what-can-these-exchanges-break) and its notation. In particular $`Z_d`$ records the constant one, the position of the root mate, the numbers of loops on the two sides and the number of edges between distinct triples on the smaller side. The sum $`M`$ of these vectors over $`d\ne c`$ is determined by the two loop counts of $`c`$. This vector is separate from the maximum $`M(P)`$ above.

For a price vector $`Q`$, real threshold $`\sigma`$, cap $`u`$, multiplier $`w`$ and correction $`b(R)`$ use

```math
\begin{aligned}
V_d &= D_d+w(D_d-u)_+,
\\ F_d &= (V_d-Q\cdot Z_d)_+\qquad(d\ne c),
\\ F_c &= (\sigma+Q\cdot M-2R+b(R))_+.
\end{aligned}
```

All parameters are given in [two-exchange.h](two-exchange.h) and the original [All rows](repair.cpp). Price entries and thresholds are stored multiplied by 72. Caps and all exchange counts are unscaled. With $`F=\sum F_d`$, the positive parts imply

```math
F\ge\sigma+\sum_{d\ne c}V_d-2R+b(R).
```

The [marked-block calculation](cost-one.md#which-charges-can-be-discarded) uses only nonnegativity of the charges and their dependence on the matching on positions and on the sides. Both conditions still hold. In particular the charge for $`c`$ uses the same exact bridge-end counts on the two connected sides. This gives an upper bound on the expected charge contributed by eligible centres of each cut size, by summing over all labelled supports and retaining the same avoidance deductions. Each eligible centre occurs with its unique failed cut.

1. In test 1 take $`w=1`$, $`b=0`$ and $`s_k=\sigma-u`$. For any $`d`$, $`D_d\le u+\sum_{e\ne c}(D_e-u)_+`$. Hence $`F\lt s_k-q`$ gives the first test's strict inequality.
2. In test 2 take $`w=2`$, $`s_k=\sigma`$, $`q=8`$ and $`b=(\max(100+2u,36+4u)-9-R)_+`$. If $`F\lt s_k-q`$, dropping both corrections gives $`T\lt2R-8`$. Keeping the correction for one colour and using $`b\ge100+2u-9-R`$ gives $`T+2D_d\lt3R-99`$. Keeping both $`d,e`$ terms and using $`b\ge36+4u-9-R`$ gives $`T+2D_d+2D_e\lt3R-35`$. All the costs are integers.
3. In test 3 take $`w=2`$, $`b=0`$ and $`s_k=\sigma-2u=74`$. We have $`F\ge74+2M(P)-L`$. The constant 74 is the same at all four cut sizes, so we can sum this signed inequality directly.

For the first two tests divide the expected charge bound at size $`k`$ by $`s_k-q>0`$ and sum over $`k`$. Subtracting this from $`B_m`$ lower-bounds twice the proportion of wins plus the proportion of eligible centres passing the test. For test 3 divide by 74 to obtain the four numbers $`U_{mk}`$.

### Bounds for disjoint partners

In the [two-term calculation](cost-one.md#two-terms-of-inclusion-and-exclusion) fix the matching being charged. Work on the larger side of $`y=33-3k`$ points. A triple of type $`t=(r,b,\ell,f)`$ has $`r`$ root mates, $`b`$ cross endpoints, $`\ell`$ whole internal pairs and $`f`$ single ends of internal pairs. Here $`b`$ counts points, independently of the score correction above. Write $`n_b,n_i`$ for the numbers of cross endpoints and internal pairs.

Remove the forced triples consisting of the root mate together with a whole internal pair, if the root mate is on this side. For a pair containing this mate, or a whole internal pair, at most **two** remaining forbidden triples contain that pair. Indeed one of its three labels uses the matching being charged, so that label was removed or uses a point outside the side. Thus at most $`y-1`$ remaining triples contain the mate, by counting pairs through it. At most $`2n_i`$ contain a whole pair.

For a given triple of type $`t`$, refine the upper bounds on its disjoint partners of type $`u=(r',b',\ell',f')`$. Use each of these limits alongside the original type capacity.

* If $`r'=1`$, there are no partners when $`r=1`$. Otherwise there are at most $`y-4`$, by counting pairs through the mate on the remaining $`y-3`$ points. When $`b'\gt0`$ there are at most $`2(n_b-b)/b'`$ by counting the pairs with cross endpoints.
* If $`\ell'=1`$, there are at most $`2(n_i-\ell-f)`$, since $`\ell+f`$ internal pairs are unavailable.
* If $`b'\ge2`$, at most $`3\binom{n_b-b}2/\binom{b'}2`$ are possible by counting cross-endpoint pairs.
* Each of the $`f`$ available matching partners belongs to at most $`\lfloor3(y-4)/2\rfloor`$ disjoint triples, again using only the remaining points. This bounds the fee for links. When subtracting the forced triples that meet the first triple, their exact number is all of them if $`r=1`$, and $`\ell+f`$ otherwise if the mate is present.

Finally let $`L`$ be an upper bound on $`528-m`$. Through each point at least $`48-3(33-y)=3(y-17)`$ labels lie entirely on this side. Over three points, the sum of the losses when passing from labels to distinct triples is at most $`L+6`$. A forbidden triple meeting these points in $`j`$ places contributes at most $`1+\binom j2`$ times its multiplicity excess. The constant terms sum to at most $`L`$ and the three pairs each carry at most two excess labels. Thus use

```math
\max\{3(y-17),\,9(y-17)-L-6\}
```

in place of $`3(y-17)`$ in the disjoint-partner limit. In test 2, starting at $`m=464`$, use $`L=528-a`$ on each interval starting at a multiple $`a`$ of eight through 520, including 528 in the last interval. Elsewhere use 352. The same nonnegative fees from [cost-one.prices](cost-one.prices) are checked against the new one- and two-block counts in each test.

## Verification

From this directory run the three exact calculations with Bash, Python 3.8 or later and a C++17 compiler supporting 128-bit integers.

```sh
set -euo pipefail
work=$(mktemp -d)
for test in 1 2 3; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -DTWO_EXCHANGE="$test" cost-one.cpp -o "$work/check"
    "$work/check" | python3 -I -B two-exchange.py
done
python3 -I -B two-exchange-example.py
```

[The driver](two-exchange.py) recomputes the bounds for every integer $`m`$ between 176 and 528, using integer arithmetic and exact fractions. The new price choices came from numerical optimization. The proof requires only their checked inequalities.

[The example checker](two-exchange-example.py) reads the packed palette and uses the graph traversal from [switch33.py](switch33.py) to verify the counts, including all 512 winning paths with the stated restrictions.

The Lean modules use the existing [factorization definition](WildFourDefs.lean). They cover [the cost bounds](WildExchangeBudget.lean), [choosing the third repair](WildExchangeChoices.lean), [counts of overlapping moves](WildExchangePositions.lean), [the two exchanges on actual layouts](WildTwoExchanges.lean), [the finite counting implication](WildExchangeMass.lean), [the simultaneous score](WildExchangeScore.lean) and [the pruning argument](WildExchangeCore.lean). From the repository's `lean/` directory run

```sh
lake env bash ../research/wild-number-complete-graphs/verify_two_exchanges.sh
```

For the [explicit example](WildExchangeExample.lean) the [cut test](WildExchangeCuts.lean) represents all 4,096 subsets of the blocks, including the root block, as bits of a natural number. Each port marks the cuts that its edge leaves. A missing nontrivial bit is equivalent to failure in the layout definition. The Lean proof checks the factorization and the sole initial failure, rules out every one-exchange win and verifies thirteen cost-one moves with the same new failure and a winning continuation for each. It checks two distinct failed colours for each remaining crossing move. The checks use kernel reduction. The full histogram and counts of continuations use Python.

The theorem `centres_of_mass` takes the aggregate estimate on the sum of normalized scores as a hypothesis. It includes the count of neighbours of wins. The theorem `three_repairs` gives the disjointness and the 18 or 36 choices from any specified cost-one move. The labels of the positions distinguish permutations within and among triples. Every unlabelled layout has the same number of these labellings, so a proportion bound transfers unchanged. The graph enumeration, the avoidance and price calculations and the passage from proper colourings to one-factorizations remain written or computer-assisted parts of the proof. Clear1nsight used OpenAI Codex to develop the argument and verification.
