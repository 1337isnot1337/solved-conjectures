# Completing a score-42 start with four unbalanced doubles

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Fix a one-factorization of $`K_{16}`$, a root $`z`$ and a seven-set $`U`$ containing it. Assume no colour occurs three times on $`U`$. Suppose a legal split of the six ordinary points has score **at most 42** and **at least four ordinary doubles meeting the sides three to one**. Then the same six points admit a legal split that completes to ten wild edges. The split may have to change.

A **double** is a colour used twice inside $`U`$. It is ordinary if neither edge meets the root. A set is closed in a colour if that matching pairs its vertices internally. A split into triples $`A,B`$ is legal if neither $`zA`$ nor $`zB`$ is closed, where juxtaposition denotes union. Write $`h`$ for the number of root doubles. Write $`j,k`$ for the numbers of ordinary doubles meeting the sides two to two and three to one respectively. With $`x`$ absent colours the [score and counting identities](profile.md#the-inside-edge-test) are

```math
s=36+h+3j,\qquad h+j+k=6+x.
```

At score 42 the new regrouping argument handles $`(h,j)=(3,1)`$ with $`x\ge2`$. In this case **if the initial split fails, at least six layouts succeed after regrouping**. Under that same failure hypothesis the bound rises to **36** when both edges of the balanced ordinary double cross the split. A layout here consists of the split of the six ordinary points and a partition of the other nine into triples, with no order imposed on either.

The [prescribed-root bound](exchanges43.md) gives a start of score at most 43. It does not force the hypotheses here. Order 15 of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6) remains open.

## Counting across all ten splits

We use Krystian Boruszewski's cut counts and his method of searching the exterior matchings without assigning each interior mate. See his regroupings at [score 41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md#regrouping-the-six-points) and [score 42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md#regrouping). We sum the number of guaranteed successes over all exterior partitions.

This part applies to **any** $`U`$ as above without a score assumption. Write $`W`$ for the nine exterior points. Fix a partition of $`W`$ into three triples. For each exterior triple $`T`$ in it and each colour, charge ten for each closed set among $`zT,W\setminus T`$. These marks are common to every split. Also charge one for each ordinary triple $`X`$ inside $`U`$ with $`XT`$ closed in that colour. Let $`q`$ be the total over the three exterior triples and all colours.

**At least $`\max(0,10-h-q)`$ splits complete this partition.** Each root double excludes one split. Each $`X`$ occurs in just one of the ten unordered splits. The [closed-pair test](README.md#the-test) has no further conditions, since $`AB`$ cannot be closed without a tripled colour inside $`U`$. This lower bound may count a failure several times in $`h+q`$, which is harmless. Sum the bound over the 280 exterior partitions to count successful layouts.

Crucially, $`q`$ is computable from just the edges on $`W`$ and those from $`z`$ to $`W`$. For a colour let $`E`$ be its exterior edges, $`n=|E|`$, and let $`p`$ be the exterior root partner if present. The exterior points left over after removing the endpoints of $`E`$ and $`p`$ form a set $`M`$. Its points are matched to ordinary interior points. The number of edges in $`U`$ is $`n-1`$, by counting mates, so $`1\le n\le3`$. There are $`a=n-2+\mathbf{1}_{p\text{ present}}`$ ordinary interior edges.

- The common marks are $`pe`$ for $`e\in E`$ when $`p`$ is present, and the complement of the exterior edges when $`n=3`$.
- For the other charges add one if $`T\subseteq M`$, and add $`a`$ if $`T`$ consists of an exterior edge and one point of $`M`$.

Indeed $`XT`$ is paired either by three crossing edges or by one crossing edge and a matched pair on each side. In the latter case any of the $`a`$ ordinary interior edges gives an $`X`$. No identification of the six individual interior mates is needed.

## Reducing to forty odd marks

We use [Krystian Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md) for scores through 39 and for the three cases below, in each of which regrouping is allowed.

| Score | $`(h,j)`$ | Earlier argument |
| ---: | --- | --- |
| 40 | $`(1,1)`$ | [Score 40](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity40.md) |
| 41 | $`(2,1)`$ | [Score 41](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) |
| 42 | $`(0,2)`$ | [Score 42](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity42.md) |

In the remaining cases mark an exterior triple $`T`$ if at least one of $`zT,AT,BT,W\setminus T`$ is closed. Use the [thirteen profile prices](profile.md#checking-a-price) and the [blocker enumeration](completion.md#proof). If the initial split fails, its distinct marks contain a minimal blocker. Some leaf represents it up to relabelling. Its size cannot exceed $`s`$ and its maximum weight for each price cannot exceed the corresponding budget.

[regroup42.py](regroup42.py) applies these tests to the 57 arithmetic profiles with $`h\ge3`$, $`40\le s\le42`$ and $`k\ge4`$. There are 20, 21, 12 and 4 profiles for $`h=3,4,5,6`$ respectively. At $`h\ge4`$ no leaf survives, so the initial split works. For $`h=3`$, the surviving leaves each contain **all forty triples meeting a particular five-set $`S\subset W`$ oddly**. This recovers [Boruszewski's parity restriction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/Score42.lean) in this case. We now show that these forty marks force successful regroupings.

## The tight parity count

Assume $`(h,j)=(3,1)`$ and $`x\ge2`$, and suppose the split fails. Put $`L=W\setminus S`$. Count marks with multiplicity over the colours. Write $`u,v,e`$ for the counts wholly in $`S`$, meeting $`S`$ once and meeting it evenly, respectively. Since $`u+v+e=42`$ and the forty odd triples are all present, $`u\ge10`$, $`v\ge30`$, $`e\le2`$ and $`u+2e\le14`$.

Use [the eight matching types](profile.md#matching-types-and-prices). Here $`y`$ counts the root doubles whose ordinary edge lies inside one triple, and $`J`$ counts doubles with one edge in each triple. The lower bounds on the last line hold separately for every colour of each type.

| Type | O | I | C | D | J | G | F | H |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Number | $`x`$ | $`6-k-y-2J`$ | $`2-x+y+2J`$ | $`3+x-J`$ | $`J`$ | 3 | $`3-y`$ | $`y`$ |
| Minimum contribution to $`u+2e`$ | 1 | 1 | 0 | 2 | 4 | 0 | 0 | 2 |

One can check the last line by placing $`S`$ in all 126 ways on the nine points of each template, as in [WildRegroup42.lean](WildRegroup42.lean). For instance D forms four triples through one centre with the other points paired. If there is no even mark the centre must be in $`S`$ and two triples must lie entirely in $`S`$. The number of I colours follows by counting the six edges internal to the two triples. For C, nine colours have an exterior root partner, of which $`3+x`$ are ordinary doubles.

Since $`k=2+x`$, the sum of these minima is $`10+2x+y\ge14`$. Equality throughout forces $`x=2`$, $`y=0`$, $`u=10`$, $`v=30`$, $`e=2`$. In particular **every odd mark occurs exactly once**. There are two O colours, three F, three G and no H. The nine exterior root partners belong to colours of types O, I, C, D or J. For $`J=0`$ these are five D, two I and two O. For $`J=1`$ they are one J, four D, two C and two O.

Only D can contribute an even mark in equality. For J the three free mates are centres, each giving a mark with each of the three exterior edges. If the centres are on different sides of $`S,L`$, each edge gives at least one even mark. If all three are in $`L`$, at least two edges lie inside $`S`$, again impossible. If all are in $`S`$, equality requires all marks odd since one crossing edge already gives three even marks. Thus the J root partner is in $`S`$. For D the centre is its root partner. A centre in $`S`$ has an even number of crossing pairs among the other eight points, so must have zero even marks. A centre in $`L`$ cannot have four crossing pairs and must have exactly one even mark. Thus exactly two D root partners lie in $`L`$.

## The exterior assignments

Label the five points of $`S`$ first. Describe the nine exterior root partners by the types of their colours, in order. Permute labels within $`S`$ and $`L`$ to give the six rows below, according as zero, one or two O partners are in $`S`$.

[regroup42.cpp](regroup42.cpp) checks the following relaxation.

1. For each of the nine root partners enumerate the exterior matching of its colour. Choose one edge for O, two for I or C, and three for D or J. For O partition the remaining six mates in all ways into two triples. For I choose one of the four mates to be the singleton and use the other three as a triple. The [mark table](profile.md#matching-types-and-prices) now determines all marks. Keep placements attaining equality for that colour.
2. Choose one placement per partner, rejecting overlaps among exterior edges or among odd marks. The checker visits partners with fewest choices first. These nine placements use 21 exterior edges and 34 odd marks.
3. Cover each of the six remaining odd marks once by three F and three G colours. A mark must meet $`S`$ once. For F choose any three disjoint edges on the other six points, and for G choose two. At each step choose a mark with fewest remaining options. Disjointness now accounts for all 36 exterior edges. Omitting the assignment of mates to the individual interior vertices can only add possibilities.
4. For every complete assignment evaluate $`q`$ on all 280 exterior partitions.

The table gives the counts after steps 2 and 3. Its final columns are the largest minimum $`q`$ and the smallest sum of $`\max(0,7-q)`$ over the partitions.

| Root partners | After step 2 | Complete | Worst minimum | Least sum |
| --- | ---: | ---: | ---: | ---: |
| `DDDIIDDOO` | 0 | 0 | — | — |
| `DDDOIDDIO` | 6,288 | 0 | — | — |
| `DDDOODDII` | 492,384 | 34,272 | 4 | 36 |
| `JDDCCDDOO` | 0 | 0 | — | — |
| `JDDOCDDCO` | 0 | 0 | — | — |
| `JDDOODDCC` | 2,642,552 | 858,704 | 6 | 6 |

Since $`h=3`$, the last column gives the claimed numbers of layouts. In the row with two crossing edges, a single exterior partition even works with at least three different splits.

## Two trapped examples

Both nonempty rows occur in full one-factorizations. [WildRegroup42.lean](WildRegroup42.lean) records the fifteen matchings of each by edge masks. Take root 0, $`A=123`$, $`B=456`$ and $`S=\{7,8,9,10,11\}`$. Both initial splits have 42 distinct marks, including all forty odd triples. Every partition of $`W`$ contains an odd triple since $`|S|=5`$, so neither split completes.

| Example | Root partners | Completions at $`124,356`$ | One successful exterior partition |
| --- | --- | ---: | --- |
| `crossing` | `DDDOODDII` | 29 | $`\{7,8,13\},\{9,10,12\},\{11,14,15\}`$ |
| `separate` | `JDDOODDCC` | 37 | $`\{7,8,11\},\{9,10,12\},\{13,14,15\}`$ |

## Verification and scope

Run from the repository root with Python 3.10 or later, C++20 and the [pinned Lean toolchain](extensions.md#verification-and-scope).

```sh
dir=research/wild-number-complete-graphs
python3 "$dir/regroup42.py"
work=$(mktemp -d)
c++ -std=c++20 -O3 "$dir/regroup42.cpp" -o "$work/regroup42"
"$work/regroup42"
cp "$dir/WildProfile.lean" "$dir/WildTraps.lean" "$dir/WildRegroup42.lean" "$work/"
cp lean/lean-toolchain "$work/"
cd "$work"
for m in WildProfile WildTraps WildRegroup42; do
    LEAN_PATH=. lean -j1 -M2400 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
```

Lean checks the parity prices, equality arithmetic, the formula for $`q`$ on the five matching representatives and the two full examples, including one successful layout in each. The blocker and assignment searches use C++ with a Python profile check. Python independently counts completions in the examples. The reduction to the representatives, the coverage arguments and the graph implication are written proofs.

On 26 December 2026 I compared this with the [pinned endgame notes](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame), the earlier [profile](profile.md) and [regrouping](regroup.md) tests and the ongoing [score work](https://github.com/1337isnot1337/solved-conjectures/pull/2961). The earlier cases for $`h\le2`$ rely on the linked written arguments and their original computations. This check independently replays the parity reduction at $`(h,j)=(3,1)`$. The extension of Boruszewski's regrouping method here handles $`(h,j)=(3,1)`$ with $`x\ge2`$, gives quantitative guarantees by testing all 280 partitions and supplies trapped examples in both surviving rows.
