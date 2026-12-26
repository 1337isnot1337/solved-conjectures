# A winning deletion in a seven-set containing a two-double core

**Local theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).**
Fix a one-factorization of $`K_{16}`$ and a set $`U`$ of seven vertices. Suppose no colour occurs three times on $`U`$. A colour occurring twice is called a double. Either of the following hypotheses guarantees a winning deletion **in $`U`$**.

- **O6.** There are six doubles.
- **O7.** There are seven doubles, and some six-subset of $`U`$ has just two doubles.

A winning deletion leaves a colouring of $`K_{15}`$ admitting ten wild edges. There is no hypothesis on which of the nine exterior vertices are winning deletions. This strengthens the O6 and O7 exclusions in [the four-deletion proof](four.md), where the exterior set contained at most three winning deletions. The argument does not specify a particular winner inside $`U`$.

## Necessary conditions for failure on $`U`$

Assume no vertex in $`U`$ is winning. Every six-set contained in $`U`$ or formed from five points of $`U`$ and one exterior point uses at most thirteen colours. Indeed, [fourteen colours give three winners](rootcount.md) in that six-set and [Krystian Boruszewski's prescribed-candidate result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives four in a rainbow six-set. At most one lies outside $`U`$.

On any seven-set the [local split tests](rootcount.md#which-seven-sets-supply-a-winning-root) must fail at **each retained vertex of $`U`$**. We use these tests on $`U`$ itself and after replacing one or two of its vertices. As in that reference, any colour occurring three times disables the split tests on that seven-set. No exterior centre is tested as a candidate root.

A six-set with two doubles and no triple is a core. In O6 each double survives exactly three single-vertex deletions, so the seven counts of surviving doubles sum to $`18<7\cdot 3`$. Each is at least two by the six-set condition. Thus in both cases there is a core in $`U`$ under the failure assumption.

## Selecting exterior vertices

Write $`n\in\{6,7\}`$ for the number of doubles on $`U`$. For each exterior vertex $`x`$, its star is the ordered list of colours on its seven edges to $`U`$. Write $`r_x`$ for the number of those edges in colours doubled on $`U`$. Each double leaves three vertices of $`U`$ uncovered, whose mates in that colour are exterior. Hence
```math
\sum_x r_x=3n,\qquad
\sum_{x\, :\,r_x\le2}(3-r_x)\ge27-3n.
```
Give each star with $`r_x\le2`$ weight $`3-r_x`$. In O6 select stars up to total weight at least nine.

In O7 exactly one colour is absent from $`U`$. Seven stars carry it, one for each vertex in $`U`$. The two remaining centres are paired with each other in that colour. There are two alternatives.

1. Some star has $`r_x\le1`$. Begin with such a star and select up to total weight at least six. If the threshold is reached with two stars, both have $`r_x=0`$. The other seven have total $`r_x`$ equal to 21, so the pair must admit a third star with $`r_x\le3`$.
2. All stars have $`r_x\ge2`$. At least six then have $`r_x=2`$, since the positive weights sum to at least six. At most two are noncarriers. Thus four carriers of weight one can be selected.

Only the number of doubled spoke colours and the presence of the absent colour enter these quotas.

## Checking the exclusions

The [C++20 checker](ordinary.cpp) adapts the base enumeration, direct scorer and packed tests of [four.cpp](four.cpp) and [rootcount.cpp](rootcount.cpp).

**Bases.** Up to permuting colours and vertices, the core has one double $`01,23`$ and the other one of $`02,13`$, $`02,14`$, $`02,45`$, $`04,25`$. This is [Boruszewski's four-shape reduction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md#reduction-to-six-vertices). The two matchings together give alternating paths or an alternating four-cycle. To adjoin the seventh vertex try six distinct colours free at the respective core vertices. Avoid both doubled colours, and use at least one of the two missing ones since $`U`$ uses $`21-n\ge14`$ colours. Require the conditions on the seven-set and each of its six-subsets.

Identify the remaining presentations by their lists of unordered pairs of edges in equal colours. All other edges have distinct colours. Minimize the sorted encoding over vertex orders of nondecreasing incidence with doubled colours. Each representative then uses colours $`0,\ldots,n-1`$ for doubles and the next colours for single edges. Colour 14 is absent in O7.

**Single stars.** Try all assignments of distinct spoke colours free at their respective base positions with $`r_x\le2`$. Require the thirteen-colour bound on each choice of five base positions with the centre. For each choice of six base positions with the centre, test splits at the six retained base vertices. For a pair reaching the threshold in O7 enumerate the additional stars with $`r_x=3`$ in the same way.

**Pairs.** Disallow agreement at any base position. The joining colour must be absent from both stars, and in O7 it must be 14 for two noncarriers. Keep a colour if on all 21 choices of five base vertices with the two centres there is no local win at a retained base vertex. The pair is compatible if some colour remains. Choices for different pairs can be tested independently since the actual joining colours would pass all tests.

For the packed costs, byte bounds and the shortcut that first increments the double count alone, see [the seven-set calculations](rootcount.md#checking-the-seven-set-calculations). Singles and pairs also have direct split checks on deterministic samples. The complete search uses the packed costs.

**Selection.** Order the stars by increasing $`r_x`$, breaking ties by enumeration order. In O6 search increasing lists of stars of positive weight. In the first alternative of O7, try each initial star with $`r_x\le1`$ and use the remaining positive-weight stars in order. In the second alternative search only the carriers with $`r_x=2`$, up to weight four. Each selection retains only later candidates compatible with the prefix. Stop if the total remaining weight falls short. In O7 use at most two noncarriers. After a two-star threshold in O7 test **all** third stars with $`r_x\le3`$ for compatibility with both, respecting the noncarrier limit and imposing no order condition on this third star.

In the relevant case the actual stars in order survive until the threshold, and when a third star is required the averaging argument supplies one. Thus a zero survivor count gives a contradiction.

## The two pairs at the threshold

An [independent Python replay](ordinary_pairs.py) checks the only two pairs reaching weight six. Number the base vertices from zero through six. In the checker's colour labels, the successive rows of its upper triangle above the diagonal are

```text
7  8  6  0  5 13
   6  9 11  1  4
     10  2 12  3
         5  4  2
            3  1
               0
```

The two possibilities for the stars at $`x,y`$ are

| $`x`$ | $`y`$ |
| --- | --- |
| 9 10 7 8 12 13 11 | 10 8 9 7 13 11 12 |
| 9 10 7 8 13 11 12 | 10 8 9 7 12 13 11 |

Both stars lack 14, so $`xy`$ has colour 14. Let $`z`$ be the mate of vertex 0 in colour 14. It is distinct from $`x,y`$ and outside the base. This gives an alternative check that uses no bound on $`r_z`$. For either row the following counts result from direct split enumeration.

1. Assign colour 14 to $`0z`$. At each other base position choose from the seven colours free there after including both stars, keeping all seven spokes of $`z`$ distinct. There are 17,456 tuples.
2. The six-set bound on $`z`$ with each five base vertices leaves 10,461. Requiring no win on $`z`$ with each six base vertices, at the six retained roots, leaves 1,150.
3. Try every colour in $`\{0,\ldots,6\}`$ unused on the new star for $`xz`$. Apply the pair test with $`x,z`$ on each five base vertices. Zero tuples have any possible colour for this edge, even before considering $`yz`$.

## Counts and replay

The star columns give retained tuples summed over all representatives, in order of $`r=0,1,2,3`$. The last group is enumerated on demand only. Prefixes count calls to `seek`. The threshold column counts selections before the third-star check. In O7 the two pairs above are the only threshold selections.

| Family | Presentations | Representatives | Stars by $`r`$ | Prefixes | Threshold | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| O6 | 578 | 42 | 0 / 658 / 114,444 / 0 | 925,361 | 0 | 0 |
| O7 | 51,350 | 3,680 | 781 / 167,786 / 10,571,841 / 25,198 | 6,390,780 | 2 | 0 |

Run from the repository root with C++20, assertions enabled, and Python 3.10 or later.

```sh
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/ordinary.cpp" -o "$work/ordinary"
"$work/ordinary"
python3 "$dir/ordinary_pairs.py"
```

The C++ replay took about seven minutes on one CPU. The full exclusion uses the C++ search together with the cited local and six-set results. The Python script independently checks the two final pairs and prints `17456 10461 1150 0` twice. Neither executable is formally verified.
