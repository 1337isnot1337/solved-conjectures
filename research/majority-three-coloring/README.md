# Majority three-coloring of digraphs

**Every finite tournament admits a majority three-coloring.** [Lean proof and verification instructions](LEAN.md) · [Written proof and algorithm](TOURNAMENT.md). The proof uses a special starting coloring and a repair that changes at most four vertices after low-degree reductions. The [deterministic construction](tournament.py) runs in polynomial time. No balance condition is imposed. The unrestricted question for directed graphs remains open here.

This addresses the tournament question in [Kreutzer, Oum, Seymour, van der Zypen and Wood, Conjecture 2 and §5 Question 2](https://arxiv.org/pdf/1608.03040v1) ([journal](https://doi.org/10.37236/6410)). A vertex violates the condition when **strictly more than half** of its out-neighbors have its color. A coloring is equitable when the sizes of the three color classes differ by at most one. Digraphs are finite and loopless with no repeated arcs. A tournament has exactly one arc between each pair of vertices.

For the computer-assisted proof, start with the [three lemmas and reproduction commands](TOURNAMENT.md). The earlier argument below provides the ordering and random triples used in the [follow-up results](#follow-up-on-issue-1762).

**[Regular digraphs (Question 4)](REGULAR.md).** Every regular degree at least 77 works for lists of three colors. The [Lean proofs](REGULAR-LEAN.md) cover degrees 0–4, 6 and at least 77, plus a [degree-five condition](REGULAR-DIGONS.md). Degrees five and six also have equitable colorings through order 17. For minimum outdegree at least 73, [repairing an initial coloring](CAPACITY-REPAIR.md) gives majority choice from arbitrary lists of three through order 4,874. At regular degree 73, [bounds on intersections or a partition into small groups](OVERLAP.md) suffice at arbitrary order for three common colors. The [short-walk theorem](REGULAR-WALKS.md) gives one sufficient hypothesis for all degrees. The regular question remains open in general.

**[Disjoint target blocks](TARGET-BLOCKS.md).** Suppose every vertex has outdegree 73 and at least 64 out-neighbors in one of a disjoint family of 73-element sets. There are at least $2.96083^n$ majority choices from arbitrary lists of three, with no bound on indegree or order. The target may vary with the vertex. The same argument gives smaller exponential bounds at 62 and 63 hits.

**[Overlapping target blocks](OVERLAPPING-TARGETS.md).** At 62 hits, each vertex may belong to two target sets. The resulting list coloring extends any prescription of up to three distinct colors on as many vertices per block and gives at least $6^{n/111}$ choices.

## Original equitable bounds

**Theorem.** Every tournament has an equitable three-coloring with at most two violations. If its minimum outdegree is at least $12$, at most one violation is needed. If it is at least $28$, none are needed. In addition, every $n$-vertex digraph with minimum outdegree greater than $7n/17$ has an equitable majority three-coloring.

In particular all regular tournaments are covered. For orders $1,3,5$, any equitable coloring works. At larger orders the degree $(n-1)/2$ exceeds $7n/17$.

[Gacitúa Fuentes et al.](https://doi.org/10.1016/j.procs.2025.10.288) previously obtained at most four violations in arbitrary tournaments and none at minimum outdegree at least $35$. See also the [literature summary by Ben-Ameur and Maddaloni](https://arxiv.org/pdf/2610.11997v1#page=2). The novelty check, scope and related results are recorded in [issue #1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762). These computations are author checks. No independent review or Lean verification.

## Order and triples

Pad the tournament to a multiple of three by adding at most two vertices that beat all original vertices. No original out-neighborhood changes. Use an ordering of the original vertices maximizing the number of arcs pointing toward earlier positions. Append the added vertices, ordered with the winner last if there are two. This maximizes the same count for the larger tournament because every additional arc points backward. The minimum outdegree cannot decrease. The empty tournament needs no argument.

Partition this order into consecutive triples, numbered from zero. Independently in each triple, assign the three colors by a uniform random permutation. The coloring on the original vertices is equitable because only the last triple can lose vertices.

Fix a vertex in triple $i$, with $j$ earlier positions in that triple. Let $c$ be its number of out-neighbors within the triple. Among the other triples, let $a,b,f$ count those containing respectively one, two and three out-neighbors. Its outdegree is

```math
d=a+2b+3f+c.
```

Write $x$ for the number of out-neighbors in strictly earlier triples. Moving the vertex to the very start cannot increase the backward arc count. It must therefore beat at least half of its $3i+j$ predecessors. At most $\min(j,c)$ of these wins are in its own triple, so

```math
2x \ge 3i+j-2\min(j,c)\ge 3i-c.
```

We have $x\le d-c$ and $x\le i+b+2f$, since each earlier triple contributes at most one win plus any second and third wins. Hence

```math
3i\le 2d-c,\qquad i\le 2b+4f+c.
```

## Local probability and summation

Condition on the vertex's color. In another triple with $s$ out-neighbors, the number of them matching the vertex is one with probability $s/3$ and otherwise zero. The contributions are independent and the own triple contributes zero. If $X$ is the total number matching, then $X-f$ has probability generating function

```math
\frac{(2+z)^a(1+2z)^b}{3^{a+b}}.
```

Thus $p(a,b,f,c)=\Pr(2X>d)$ is the sum of its coefficients above degree $\lfloor d/2\rfloor-f$. It vanishes if $d-2f\ge 2(a+b)$.

For a minimum degree bound $D$, define $M_c(D,i)$ as the maximum of these probabilities over nonnegative integers $a,b,f$ satisfying the degree identity, the two index inequalities and $D\le d\lt200$. Use zero for an empty maximum. The internal scores in a triple are $0,1,2$ or $1,1,1$. Consequently the contribution from vertices in triples $0$ through $119$ whose degrees are below $200$ is at most

```math
F(D)=\sum_{i=0}^{119}
\max\{M_0(D,i)+M_1(D,i)+M_2(D,i),\ 3M_1(D,i)\}.
```

[The finite calculation](check.py) uses integers with common denominator $3^{200}$. For fixed $b$ it multiplies the coefficient list by $2+z$ as $a$ increases. It loops over $e=d-2f$, from $a+2b$ up to the smaller of $199$ and $2(a+b)-1$. For each $c$ in $0,1,2$ with $c\le e-a-2b$, recover $f=e-a-2b-c$ and $d=e+2f$. This enumerates every possible positive term. Record it at the largest allowed index, capped at $119$, and take suffix maxima in the degree and index coordinates. This gives the following strict bounds.

| $D$ | Upper bound for $F(D)$ |
| --- | --- |
| 0 | 2.800 |
| 12 | 1.990 |
| 28 | 0.910 |

## The rest of the sum

By Markov's inequality,

```math
p(a,b,f,c)\le 2^{-d/2}\mathbb E[2^X]\le(8/9)^{d/2}.
```

Indeed the factor of $\mathbb E[2^X]$ from a triple with $s$ out-neighbors is $1+s/3\le (4/3)^s$. The own triple contributes a factor one. There are at most $360$ vertices in the first $120$ triples. In every later triple $i$ we have $d\ge 3i/2$ and $(8/9)^{3/4}\lt 11/12$. The additional expected number of violations is therefore at most

```math
360(8/9)^{100}+3\sum_{i=120}^\infty(11/12)^i
=360(8/9)^{100}+36(11/12)^{120}\lt 0.004.
```

The expected numbers are strictly below $3,2,1$ respectively. Since the number is integral, this proves the tournament claims. Removing the added vertices can only remove violations.

## The dense digraph case

Choose one uniform random equitable coloring with prescribed class sizes $k_j=\lfloor(n+j)/3\rfloor$ for $j=0,1,2$. Given that a vertex lies in a class of size $k$, its other $k-1$ class members are uniform among the $n-1$ other vertices. Equivalently, the $d$ out-neighbors sample $d$ positions without replacement. Thus $n$ times its probability of violation is

```math
\frac{1}{\binom{n-1}{d}}\sum_{j:k_j>0}k_j
\sum_{h>d/2}\binom{k_j-1}{h}\binom{n-k_j}{d-h}.
```

For $1\le n\le252$ and $7n/17\lt d\lt n$, [exact integer arithmetic](check.py) gives a maximum of $390/437$. This already bounds the expected number of violations by less than one.

For $n\ge253$, conditional on the class, any $s$ specified out-neighbors all match with probability at most $((k-1)/(n-1))^s\le3^{-s}$. Expanding $2^X$ as a product of one plus each matching indicator gives $\mathbb E[2^X]\le (4/3)^d$ without any independence assumption. The expectation of the number violating is therefore at most $n(8/9)^{7n/34}$. At $253$ this is bounded by $253(8/9)^{52}\lt1$. The ratio to the preceding term as $n$ increases is at most $(254/253)(8/9)^{7/34}\lt1$. This completes the proof.

## Check and credit

Run `python3 check.py` beside this file with assertions enabled. The script checks both finite maximizations and the rational tail estimates. The distributional argument and the ordering inequalities are in the proof above. Cinna Davis directed the research. OpenAI Codex developed this argument and checker.

## Follow-up on issue 1762

These results are from the [external contribution](https://github.com/1337isnot1337/solved-conjectures/issues/1762#issuecomment-7717414728) of 14–15 December 2026. The new tournament argument addresses Section 5, Question 2. The other results include bounds for the unrestricted problem and stronger requirements such as equitable class sizes.

| Result | What the argument gives |
| --- | --- |
| [Every tournament](TOURNAMENT.md) | Zero violations, with a deterministic [polynomial-time algorithm](tournament.py). The proof combines a reduction at two vertices of outdegree three, an expected score below 19 and a finite repair lemma. |
| [One exception in tournaments](ONE.md) | An equitable three-coloring of every tournament with at most one violation. It can have only one excess win at odd outdegree below $31$. Includes a [deterministic polynomial-time construction](construct_one.py). |
| [Equitable with zero violations](ONE.md#allowing-one-outdegree-of-21) | Exact if every odd degree is at least 23, allowing one of degree 21. This includes minimum outdegree at least 22. A terminal pair also suffices for an ordinary majority coloring by a separate argument. |
| [Removing vertices](REDUCTIONS.md) | In a smallest tournament counterexample every vertex has at least three odd-outdegree predecessors. Every pair has at least three outside odd-outdegree vertices beating exactly one member. The induced deletion handles three vertices of outdegree three. The new proof handles a pair by allowing arc reversals. |
| [Fractional majority coloring](FRACTIONAL.md) | Cost below $3.484$ on all digraphs and below $3.296$ with a directed cycle factor. The integral theorem above gives cost at most $3$ on tournaments. |
| [Eight slots when two vertices meet all odd directed cycles](EIGHT-THIRDS.md) | A sharp $8/3$ bound excluding a terminal strong component isomorphic to a directed triangle. Includes an eight-vertex example with uniform dual weights and a [three-vertex extension under degree conditions](EIGHT-THIRDS.md#three-exceptional-vertices-under-a-degree-condition). |
| [At most two large outdegrees per strong component](TWO-HIGH.md) | The same sharp $8/3$ bound when each component has at most two vertices of outdegree above two. With at most one there is also an [exact five-slot criterion](SPARSE.md). |
| [Eight slots with a repeated set and three disjoint pairs](PAIRED.md) | With the same triangle exclusion, this stronger condition holds through order eight but fails at 27. The counterexample has both a majority three-coloring and an eight-slot cover of multiplicity three. |
| [Limits of local repair](REPAIR.md) | In regular tournaments with a single violation of excess one, a specified equal-size coloring can require logarithmically many changes. An explicit example has exact distance four. |

### Reproduction and scope

Run these commands beside this file with Python 3.8 or newer, assertions enabled and a C++17 compiler. The theorem uses only the standard libraries.

#### Tournament theorem

```sh
python3 check_pair.py
python3 check_score.py
g++ -std=c++17 -O3 check_moves.cpp -o check_moves
./check_moves
python3 tournament.py 2 4 1
python3 test_tournament.py
```

[The proof](TOURNAMENT.md) gives the three checks in detail. The pair verifier covers 1,096 labeled boundary tournaments. The [score verifier](check_score.py) uses [signed weights](score-weights.txt) and [tie adjustments](score-ties.txt), and gives an expectation strictly below $18.951035146$. The [repair verifier](check_moves.cpp) covers 36,012,534 oriented layouts on at most seven initial vertices, with one more possible outside witness.

#### Other results

```sh
python3 check_one.py
python3 check_lift.py
python3 construct_one.py 2 4 1
python3 check_fractional.py
python3 check_repair.py
```

The equitable bounds are computer-assisted. [The verifier](check_one.py) uses [signed weights](one-weights.txt) and [tie adjustments](one-ties.txt) in general, and [a second table](zero-weights.txt) with [its own adjustments](zero-ties.txt) for restricted degrees. It checks the one-vertex interval inequalities using integer and rational arithmetic. The verifier and construction need no optimizer. The one-vertex and pair reductions are written proofs. The [induced deletion checker](check_lift.py) verifies 72,434 orientations on 26 layouts for the case of three vertices of outdegree three.

The fractional checker verifies the constants, eleven deficit cases, the terminal tournament estimates, 218 cases on triangles and five-cycles, 22,491 block profiles through 24 positions and all subsets of the eight-vertex equality example. The general sampling argument is a written proof. The repair checker counts successful moves on the earlier example, constructs the 219-vertex tournament and checks the witnesses excluding all smaller repairs together with one four-vertex repair. The asymptotic proof is independent of the finite examples.

Two further computations use C++17 checkers, with commands in their respective notes. The [two-root calculation](TWO-HIGH.md#finite-cases) uses [direct assignments](check_two_high.cpp) for the finite cases and a path argument for four remaining profiles. The [through-eight calculation](PAIRED.md#two-counts-and-a-witness-check) uses [a separate verifier](check_eight.cpp) with OpenMP. None of the all-orders theorems relies on the through-eight enumeration.

### Sources and review

The tournament notes build on the argument above and the [earlier forced cycle](../wrap-codex2-2-1212/repair.md). The fractional notes build on [Anastos et al.](https://arxiv.org/abs/1911.01954) and [Ben-Ameur and Maddaloni v1](https://arxiv.org/abs/2610.11997v1). Their §7 suggests adapting the sampling to odd cycles and asks about the bounds of $3$ and $8/3$. The fractional upper bounds here give no conversion to an integral three-coloring.

A targeted search on 14 December, with a follow-up on 15 December, checked the source papers and citations, both permanent branches, issues and pull requests, arXiv and author pages, Crossref, DataCite, OpenAlex, Semantic Scholar and the [listed venues](../../docs/prior-art-venues.md). Among the close matches, [Graph Theory AI](https://graph-theory-ai.github.io/graph-conjectures/arxiv/AX_majority_coloring_tournaments_3_colors/) tracks the tournament question, [other finite experiments](https://github.com/aleksanderkatan/majority-coloring-brute-attempts) address individual greedy moves, and the existing note here controls the number of violations. We found no earlier resolution of the full tournament question. Some indices were incomplete or rate-limited, and direct MathDB and Erdős pages were inaccessible. This search cannot establish priority.

Clear1nsight directed this follow-up using OpenAI Codex and two GPT-6.3-Astra research roles. The researchers exchanged drafts for cross-checks. Separate exact calculations reproduced the tournament bounds. An independent implementation of the repair enumeration in Python reproduced the orientation count and all twelve binary splits. We tested both deterministic constructions on all 2,131,020 labeled tournaments through order seven, including the empty one. A separate C++ enumeration confirmed the three-vertex deletion. An end-to-end rational calculation checked the sampling and correction on all 11,646 maximal cycle packings across 4,166 labelled digraphs through order four. For the two-root bound a separate enumeration and a generating function count gave the same 30,037,011 profiles. The through-eight verifier recomputes each accepted witness and compares its labelled total with a separate count. Two SAT solvers also checked failure of the paired condition at order 27. These are contributor checks on an external host. The [Lean verification](LEAN.md) covers the tournament existence theorem and its supporting lemmas. The separate equitable, fractional and directed-cycle results retain their stated checks. Independent human review and a maintainer replay remain welcome.
