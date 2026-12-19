# Every tournament admits a majority three-coloring

**Theorem.** Let $G$ be a finite tournament. There is a map from its vertices to three colors such that every vertex has at most half of its out-neighbors in its own color. Such a coloring can be found in deterministic polynomial time.

This is a computer-assisted proof submitted for review of [Kreutzer, Oum, Seymour, van der Zypen and Wood, Section 5, Question 2](https://arxiv.org/pdf/1608.03040v1#page=7) ([journal](https://doi.org/10.37236/6410)). Their [Conjecture 2](https://arxiv.org/pdf/1608.03040v1#page=1) for arbitrary digraphs remains open here. No balance condition on the color classes is imposed. A directed triangle requires three colors.

[The Lean proof](LEAN.md) establishes the existence statement for every finite tournament and the four-change repair lemma. It uses its own checked finite tables. The polynomial-time bound below is a written argument.

## Why the starting coloring matters

Say $v$ beats $u$ if $v\to u$. At a vertex of outdegree $d=2k+\eta$, where $\eta$ is zero or one, write $a_j$ for the number of wins against color $j$. If its own color is $i$, its **slack** is $s=k-a_i$. Our goal is nonnegative slack everywhere.

A single violation in a prescribed coloring can require [many changes](REPAIR.md). The idea is to score the vertices that could *become* violations as well. A vertex at its limit can block a new entrant to its color. A vertex with one unit left can block two entrants. For the latter we distinguish whether there is a particularly bad alternative color.

| Count | Condition | Contribution per vertex |
| --- | --- | --- |
| $T$ | Tight, $s=0$ | 2 |
| $B$ | Violation, $s\lt0$ | 5 |
| $F$ | Serious violation, $s\le-2$, already in $B$ | 3 more |
| $I$ | $s=1$ and the vertex beats $k+2$ vertices of one other color | 2 |

Write $Z=2T+5B+3F+2I$. At slack one the two other counts sum to $k+1+\eta$, so the last condition is possible only at odd degree, with all those wins in one color.

**Proof of the theorem from three lemmas.** Use induction on the number of vertices. Orders zero and one are immediate.

1. [Reduce low degrees](#reducing-low-degrees). If some outdegree is at most two, or two vertices have outdegree three, a coloring of a prescribed smaller tournament gives one of $G$.
2. [Choose the starting coloring](#choosing-the-starting-coloring). Otherwise independent cyclic shifts of consecutive triples in a suitable order give $\mathbb E[Z]\lt 18.952$. Since $Z$ is integral, some outcome has $Z\le18$.
3. [Repair this coloring](#repairing-a-score-of-at-most-18). Every coloring of score at most 18 can be made valid by changing at most four vertices.

The four-change guarantee concerns the reduced instance. The reductions can cause further changes as they are undone. A [construction](#construction-and-reproduction) below makes the choices deterministic.

## Reducing low degrees

### A vertex with at most two wins

Choose such a vertex $x$. For $y$ take its only successor, the winner of its two successors, or any other vertex if it has no successor. No outside vertex beats $y$ alone among the pair. Contract the pair to a vertex $p$, keeping all other arcs and making precisely the vertices that beat $x$ alone beat $p$.

Given a majority coloring of this smaller tournament, give $x$ the color of $p$. Give $y$ a different color. Among its outside wins at most one color occurs more than $\lfloor d_y/2\rfloor$ times, so avoid that color as well. Vertex $x$ has at most $\lfloor d_x/2\rfloor$ wins outside. A vertex beating just $x$ has replaced $p$ with a vertex of the same color. One beating both gains an allowance of one and at most one match. One beating neither is unaffected. This proves the [first reduction](REDUCTIONS.md#replacing-a-pair-by-one-vertex).

### Two vertices with three wins each

**Pair lemma.** Suppose $x\to y$ and both have outdegree three. Let $L$ be the union of their successors outside the pair. Delete $x,y$ and reverse a suitable set of at most three arcs inside $L$. Every majority coloring of this smaller tournament lifts. Use distinct colors on $x,y$ and optionally change one vertex of $L$ to the third color.

To prove this let $h$ count their common successors. The three types in $L$ are vertices beating $x$ alone, beating $y$ alone, and beating neither, in numbers $3-h,2-h,h$. Each remaining vertex in $`U=V(G)\setminus(L\cup\{x,y\})`$ beats both. On restoring the pair it gains an allowance of one. If it has the color of either member it gains one match there and cannot gain from the change to the third color. Otherwise it gains at most one match from that change. At $x,y$ require at most one match each in $L$.

It remains to check $v\in L$. For color $j$ let $e_j$ be twice the number of its wins against $j$ in $U$ minus its total wins in $U$. These quantities stay fixed through the lift. For the other wins define the **balance** at a color as their number minus twice the number against that color. If $i$ was the old color, validity in the smaller tournament gives $e_i\le b$, where $b$ is the balance at $i$ inside the modified $L$. A proposed lift using color $j$ at $v$ works precisely when $e_j$ is at most the new balance there inside the original $`L\cup\{x,y\}`$. Every balance used lies in $[-5,5]$.

Here is a short list of worst cases for the exterior. Any two coordinates of $e$ sum to at most zero. If one is positive, say $e_q$, take $a=\min(6,e_q)$. Otherwise take $a=0$ and any $q\ne i$. Start with $a$ at $q$ and $-a$ at the two other colors, then cap the old coordinate at $b$. Discard the choice if $q=i$ and $a\gt b$. For the true exterior the chosen vector is at least as restrictive in every comparison. Indeed the other coordinates are at most $-a$, and a positive coordinate above six fails every test even at six. Capping the old coordinate is justified by the old coloring.

[The pair checker](check_pair.py) tries reversal sets **before** the old coloring is known. For each set it tests all old colorings of $L$ up to color names. For each coloring it lists the proposed lifts passing the pair itself. A possible exterior vector at a vertex gives the subset of lifts passing that row. Intersect these subsets over the vertices, treating their exterior choices independently. Every intersection must be nonempty. One can drop supersets at each step because intersection preserves inclusion.

The table counts type-preserving isomorphism classes by the first number of reversals that suffices. The checker enumerates the labelled orientations and explicitly marks all relabelings of each representative.

| $h$ | Labelled orientations | 0 reversals | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 0 | 1,024 | 0 | 5 | 82 | 1 |
| 1 | 64 | 11 | 19 | 2 | 0 |
| 2 | 8 | 4 | 0 | 0 | 0 |

This proves the pair lemma.

## Choosing the starting coloring

We now have minimum outdegree at least three and at most one vertex of outdegree three. We adapt the [earlier consecutive triples](README.md#order-and-triples) and the [interval argument](ONE.md#order-and-distribution) to the new score. The finite bound uses [integer weights](score-weights.txt), [tie adjustments](score-ties.txt) and the [score verifier](check_score.py) with shared routines in [check_one.py](check_one.py).

### Order and distribution

Write $n$ for the number of vertices. Number positions from zero. At position $v$ put $e_v=\min(d_v,43)$. Starting with any order, allow two kinds of single-vertex insertions. Move a vertex in either direction if that increases the number of arcs pointing to earlier positions. Also allow a move to the left preserving that count if it crosses a vertex of strictly larger capped degree. Repeat until neither kind is possible. As verified below, each step improves the following pair of objectives lexicographically.

1. Maximize the number of arcs pointing to earlier positions.
2. Maximize $\sum_v v(n+1)^{e_v}$.

Append vertices, each beating all its predecessors, until the length is divisible by three and at least 84. No original out-neighborhood changes. We have $n\ge7$ by the average outdegree, so all added degrees exceed three. Discarding the added vertices at the end can only decrease the total score.

Read a vertex's predecessors from nearest to farthest. On each prefix it wins at least as often as it loses, as otherwise moving earlier would improve the first objective. Reading later vertices from nearest to farthest gives at least as many losses as wins on every prefix. Both properties survive appending vertices.

Call a vertex **tied** if some nonempty earlier prefix has equally many wins and losses. This cannot happen for a new vertex. Moving a tied vertex before such a prefix of length $t$ would preserve the first objective and change the second by

```math
\sum_{u=v-t}^{v-1}(n+1)^{e_u}-t(n+1)^{e_v}.
```

If a crossed vertex had larger capped degree, the change would be positive, since $t\le n-1$. This proves termination on the finite set of orders and excludes such a crossing at termination. Since $t\ge2$, both immediate predecessors of a tied vertex have capped degree at most its own.

Partition the order into consecutive triples indexed from zero. Independently in each triple assign colors by a uniform cyclic shift of $(0,1,2)$. Each vertex beats its immediate predecessor when present, so the internal outdegrees in position order are $(0,1,2)$ or $(1,1,1)$.

For a vertex with $c$ internal wins let $a,b,f$ count the other triples giving it one, two and three wins, respectively. Thus $d=a+2b+3f+c$. Let $X$ count its same-color wins. Given its color, its own triple has no match and each other triple contributes one with probability equal to its fraction of wins. Hence

```math
\mathbb E[z^X]=3^{-a-b}z^f(2+z)^a(1+2z)^b.
```

The expected contribution to $Z$ is

```math
2\Pr(X\ge k)+3\Pr(X\ge k+1)+3\Pr(X\ge k+2)+2\Pr(v\text{ counted in } I).
```

The last probability vanishes for even $d$, positive $f$ or $c=2$. Otherwise it is

```math
(2-c)3^{-a-b}\binom{a}{k-1-b},
```

with zero for an impossible lower index. Indeed, one alternative color must be absent among all wins. There are $2-c$ choices for the absent color after inspecting the own triple. Each double must have the two remaining colors, forcing its shift. Exactly $k-1-b$ singles must match the vertex and each of the rest must have the other used color. The latter color occurs $k+2$ times, so these possibilities are disjoint.

### A finite upper bound

For clarity the following describes the entire certificate computation. The weights can be chosen by numerical search. Verification only uses the supplied integers, and validity does not depend on optimality.

Use units of $1/M$ where $M=10^9$. Temporarily give zero cost to degrees at least 260. Round each other expected contribution up to an integer number of units. Subtract $640000000$ units at degree three, paying that amount back **once** at the end. The verifier checks that the resulting costs are nonnegative.

In the first $K=28$ triples make two more adjustments.

* For each pair of positions in different triples, add its signed integer weight at the winner and subtract it at the loser. The file lists pairs $(u,v)$ with $u\lt v$ in lexicographic order, omitting pairs inside a triple. These adjustments sum to zero.
* Each line of the tie file gives $v,\ell$ followed by pairs $h,w$. For each pair add $w$ at $v-\ell$ if its capped degree is below $h$. Subtract $w$ at $v$ if it is tied and its capped degree is below $h$. Here $`\ell\in\{1,2\}`$, $h\le43$ and $w\ge0$. Every subtraction has a matching addition by the earlier-prefix property. The combined adjustment is nonnegative.

We may now maximize the adjusted rows separately, keeping the orientation of each own triple consistent. For a fixed row scan the other weighted triples to each side from nearest to farthest. Track wins minus losses on the left and losses minus wins on the right. The initial surpluses from the appropriate part of the own triple, in position order, are as follows.

| Internal degrees | Left | Right |
| --- | --- | --- |
| $(0,1,2)$ | $(0,1,2)$ | $(2,1,0)$ |
| $(1,1,1)$ | $(0,1,0)$ | $(0,1,0)$ |

Try all eight win patterns in each new triple, checking the surplus after **each position**, in order $2,1,0$ on the left and $0,1,2$ on the right. Require nonnegative surpluses. In the untied case require strictly positive left surplus on nonempty prefixes and omit the tie deductions. This case is excluded for position two in a cyclic triple because the two predecessors already tie. In the tied case allow all nonnegative left walks and apply the deductions. This enlargement includes every truly tied row.

After scanning $t$ triples on a side, retain just the largest sum of signed pair adjustments at each partial count vector $(a,b,f)$. This is exact for the walk since the change from the initial surplus is $2(a+2b+3f)-3t$ on the left and its negative on the right. Future options depend only on these counts and the scan position.

Add the counts and weights from a left and a right terminal state. For each capped degree, use the largest rounded, discounted cost from a full vector $(a',b',f')$ at least as large coordinatewise, with $3\le d'\lt260$ and the prescribed $c$ and capped degree. Indeed, the unscanned triples can only add to the counts. At capped degree 43 allow zero too, accounting for the temporarily omitted costs. The table caps each count at $K-1$ and takes suffix maxima in all three coordinates. No query coordinate exceeds $K-1$, so capping preserves the test. Include the tie adjustments for that degree before maximizing over degrees, terminal states and tie cases. For each triple take the larger of the sums of the three row bounds for its two possible orientations.

For triples $28\le i\lt160$ no weights are needed. At position $r$ within triple $i$ let $g$ count wins in earlier triples and $w$ wins against the $r$ earlier members of this triple. Then $3i+r\le2(g+w)$ by the prefix condition, $2w-r\le c$ and $g\le\min(d-c,i+b+2f)$. Consequently

```math
3i\le 2d-c,\qquad i\le2b+4f+c.
```

At each $i,c$ maximize the rounded cost subject to these two inequalities, again allowing zero. Take the larger sum for the two orientations. Nonnegative bounds also cover triples absent from a shorter tournament.

### Tail and total

The row score is pointwise at most $4\cdot2^{X-k}$, including the extra case $X=k-1$. A triple with $j$ wins contributes at most $1+j/3\le(4/3)^j$ to the product for $\mathbb E[2^X]$. Hence the expected row score is at most

```math
4\cdot2^{-k}(4/3)^d\le 4\sqrt 2(8/9)^{d/2}\lt6(8/9)^{d/2}.
```

For the first 160 triples charge this at degree 260 for the omitted rows. For the rest use $d\ge3i/2$ and $(8/9)^3\lt(11/12)^4$. Summing the series bounds the omitted expectation by

```math
6\bigl(480(8/9)^{130}+36(11/12)^{160}\bigr)\lt 839223/M.
```

The integer calculation gives the following upper bounds in units of $1/M$.

| Part | Units |
| --- | ---: |
| First 28 triples, adjusted | 18,031,212,479 |
| Triples 28 through 159 | 278,983,444 |
| Restore one degree-three discount | 640,000,000 |
| Omitted expectation, strictly below | 839,223 |
| Total, strictly below | 18,951,035,146 |

Thus $\mathbb E[Z]\lt19$, as required.

## Repairing a score of at most 18

This lemma needs no degree restriction. If $B=0$ we are done. Otherwise display all the vertices counted in $B,T,I$, writing $D$ for this set. Then

```math
2|D|+3B+3F=Z\le18,\qquad |D|\le7.
```

We may later display one more vertex. In every test we start from the same original coloring, changing only displayed vertices.

### What the displayed wins guarantee

Fix a displayed vertex of old color $i$ and slack $s$. Let $p_j$ be its number of wins of old color $j$ inside the displayed set. Let $m$ be the number of its displayed wins of its proposed **final** color after the changes. Put $t=\max(s,-2)$ and require every serious violation to move.

* For a vertex staying at $i$, require $m\le p_i+t$. It has $t=s$, and only the displayed wins can change.
* For a move to $j\ne i$, with $h$ the third color, it suffices to require

```math
m\le p_j+p_h-1-t. \qquad (1)
```

Indeed, the exact condition is $m\le p_j+k-a_j$. The identity $a_j+a_h=k+s+\eta$ gives

```math
k-a_j=a_h-s-\eta\ge p_h-t-1.
```

Any stronger known lower bound on the **full** count $a_h$ may replace $p_h$ in (1).

### A possible outside obstruction

An entrant to a color is a vertex changing to that color. With at most one entrant per color, every undisplayed vertex stays safe, since it has slack at least one. Such an assignment changes at most three vertices.

We also allow two entrants to one color $j$ and at most one to each other color, changing at most four vertices. Suppose this passes the displayed tests but fails elsewhere. Any failing vertex $w$ must have old color $j$ and slack one. It beats **both** entrants to $j$ and **none** of the vertices leaving $j$.

For each possible such $w$, display it as well and seek a replacement assignment with at most one entrant per color, moving $w$. This assignment starts again from the original colors. Covering each possible witness separately suffices. If the first proposal fails, select just one failing vertex and use the replacement for that vertex. All other undisplayed vertices are then safe, even if they too would have blocked the first proposal.

The vertex $w$ was outside $I$, so each alternative color has at most $k_w+1$ wins. At least one alternative $q$ has at most $k_w$, since two counts of $k_w+1$ would exceed its outdegree. On this row we may therefore accept a move to $c$ if either (1) holds or

```math
m\le p_c-\mathbf 1_{c\ne q}. \qquad (2)
```

The checker requires a reply for each of the two possible choices of $q$.

One last case distinction is useful. If a tight vertex $x$ has no displayed win of some alternative color $h$, ask whether it has such a win anywhere. If yes, use $\max(p_h,1)$ for its third-color term in (1). If no, discard witness orientations contradicting that absence. The same question must give a successful repair in **both** branches. The assignments may differ.

### Checking all local cases

[The C++17 checker](check_moves.cpp) uses only integer operations. It enumerates the count profiles within the score and orders the displayed vertices by type, using serious violations, unit violations, tight vertices and vertices counted in $I$. Within a type it sorts the old colors. To remove color symmetry it sorts the three vectors of type counts in decreasing lexicographic order. These two relabelings preserve all the tests.

For $r$ displayed vertices the program visits all $2^{\binom r2}$ orientations. It generates the assignments by reading all base-three strings of length $r$ and filtering by the entrant limits. For a possible witness it uses length $r+1$ and checks every set of old displayed vertices beaten by the witness, subject to the conditions above. The row test counts actual displayed matches after the proposed change. If the direct tests fail, it tries the binary distinction just described.

There is one shortcut. For fixed $B,F,T$, if the entire $I=0$ test passed using only assignments with at most one entrant per color and no split, the same assignments work for every $I$. The extra slack-one vertices can all be left undisplayed. This shortcut does not assume anything about their alternative colors.

The only profiles needing a second entrant in the search are listed below. The column headed “Second stage” counts orientations not settled by the initial test with at most one entrant per color.

| $B$ | $T$ | $F$ | $I$ | Color layouts | Oriented layouts | Second stage | Binary split |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 6 | 0 | 0 | 16 | 33,554,432 | 704 | 0 |
| 1 | 5 | 1 | 0 | 12 | 393,216 | 44 | 0 |
| 2 | 3 | 0 | 0 | 12 | 12,288 | 4 | 0 |
| 2 | 3 | 0 | 1 | 32 | 1,048,576 | 358 | 0 |
| 2 | 4 | 0 | 0 | 18 | 589,824 | 1,130 | 12 |
| 2 | 2 | 1 | 0 | 10 | 640 | 2 | 0 |
| 3 | 1 | 0 | 0 | 6 | 384 | 2 | 0 |

The computation passes all 27 tested profiles, 196 color layouts and 36,012,534 oriented layouts. All accepted moves change at most four vertices. This proves the repair lemma and completes the existence proof.

## Construction and reproduction

[The algorithm](tournament.py) records reductions on a stack and undoes them in reverse order, testing the permitted lifts against the actual rows. On the reduced tournament use the insertion procedure above. The count increases at most $\binom n2$ times. Between increases the secondary integer objective strictly increases on each move and is bounded by $n^2(n+1)^{43}$. This is polynomial.

Expose each triple by choosing a cyclic shift minimizing the conditional expected score. The three conditional expectations average to the previous one. For a vertex in an unexposed triple, average over its own color, which fixes that triple. For each fixed own color count the already known wins, including its own triple. Use the distribution above on the remaining triples. For the $I$ term, use the number of alternative colors still absent among the known wins in place of $2-c$, and subtract known matches from $k-1-b$ in the binomial coefficient. With $p$ unexposed triples the common denominator is $3^p$. The integer calculations have polynomial bit length. Added sources contribute no wins to original rows, so the program can omit their costs and use just the real positions of the last triple.

Finally try the assignments on $D$ and on $D$ extended by one slack-one vertex, keeping at most four changes and checking all vertices directly. There are at most $3^8$ assignments per set and at most $n+1$ sets. Both reduction searches are polynomial as well, since the local search at a degree-three pair concerns at most five other vertices.

Run the following in this directory with Python 3.8 or later, assertions enabled, and a C++17 compiler. No external solver or mathematical library is required.

```sh
python3 check_pair.py
python3 check_score.py
g++ -O3 -std=c++17 check_moves.cpp -o check_moves
./check_moves
python3 tournament.py 2 4 1
python3 test_tournament.py
```

The first three programs verify the pair lemma, the expected score and the repair lemma. The repair checker ends with `PASS 27   196 36012534 2244 12 50263`. Its last count includes witness tests on proposals subsequently discarded. The example colors a directed triangle. Input row $i$ is an integer with bit $j$ set precisely when $i\to j$.

[The tests](test_tournament.py) include a sequence of six reductions and a 13-vertex example that ends the random-choice stage with score five. They also show why the outside reply matters. In an 11-vertex example with score 17, three unit violations and one tight vertex, all 81 assignments on those four vertices fail. Including a slack-one vertex permits a repair. Use `python3 test_tournament.py --through 7` to additionally test every labelled tournament through order seven, including the empty one.

### Scope and credit

This [issue 1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762) follow-up uses the consecutive-triple argument developed by OpenAI Codex under Cinna Davis's direction and the [one-exception certificate](ONE.md). Clear1nsight directed the follow-up using OpenAI Codex and two GPT-6.3-Astra research roles. The checkers are part of the written proof. The contributor cross-checked the arithmetic and local searches with separate implementations. The [formal proof](../../lean/Conjectures/MajorityTournament.lean) uses Lean's kernel to check its certificates directly. This research submission awaits independent human review.
