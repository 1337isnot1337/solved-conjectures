# A reduction on ten vertices

In a one-factorization of $`K_{16}`$ let $`O`$ be ten vertices and $`E`$ the other six. Call these ordinary and exceptional respectively. Suppose no vertex of $`O`$ is a winning deletion. The [seven-set result](six.md#locating-a-winner-within-the-seven-set) gives weight at least eight on every ordinary seven-set. We derive the following three conclusions.

1. Every ordinary six-set has weight at least three. Every seven-set with one exceptional vertex has weight at least seven.
2. Some ordinary six-set has weight exactly three.
3. Every ordinary seven-set has weight at least nine.

Here $`t_c(S)`$ counts edges of colour $`c`$ in $`S`$ and $`W(S)=\sum_c\binom{t_c(S)}{2}`$. We use the [collision identities](seven11.md), the [seven-vertex win tests](rootcount.md#which-seven-sets-supply-a-winning-root) through score 43 and the [corresponding packed comparison](rootcount.md#checking-the-seven-set-calculations). In particular the local tests are required to fail at every ordinary vertex of a seven-set without a tripled colour. A six-set containing at most two exceptions uses at most thirteen colours, by the [fourteen-colour result](rootcount.md) and Krystian Boruszewski's [prescribed-candidate rainbow result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six). Its weight is at least two.

For $`x\notin S`$ write $`M_x`$ for the set of colours of the spokes from $`x`$ to $`S`$ and put
```math
R_S(x)=W(S+x)-W(S)=\sum_{c\in M_x}t_c(S).
```
A matching sends $`|S|-2t_c(S)`$ edges out of $`S`$, so
```math
\sum_{x\notin S}R_S(x)=(|S|-2)\binom{|S|}{2}-4W(S).
```
Each collision has four endpoints. Thus the weights of all $`k`$-subsets of $`S`$ sum to $`\binom{|S|-4}{k-4}W(S)`$.

The [ten-vertex example](WildSixTen.lean) shows why we use vertices outside $`O`$. For $`O=\{0,\ldots,9\}`$ in [that factorization](WildFourTen.lean), all ordinary seven-sets have weight at least eight. But $`\{0,1,2,3,4,5,10\}`$ has doubles in colours $`0,2,4,6,7,9`$ and no triple. At root $`2`$, the split $`\{0,1,5\}\mid\{3,4,10\}`$ is legal with $`h=2,j=1`$. Boruszewski's [score-41 test](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/parity41.md) already gives a winning deletion there.

## One exception and six collisions

A seven-set has weight at least six since its 21 edges use at most fifteen colours. Equality forces exactly six doubles and no triples. Consider a base $`B=C+p`$ of weight six with $`C`$ ordinary and $`p\in E`$. Put $`d=W(C)`$.

First consider bases with $`d=2`$. If an ordinary six-set $`C`$ of weight two exists, its four ordinary exterior vertices each contribute $`R_C(x)\ge6`$. The sum over all ten exterior vertices is 52. Some $`p\in E`$ therefore contributes at most $`\lfloor(52-24)/6\rfloor=4`$, producing the required base. Consequently, after excluding $`d=2`$ bases, we may impose the absence of ordinary six-sets of weight two for all bases with $`d\ge3`$.

The [checker](one6.cpp) adapts case P of [the four-deletion argument](four.md). To generate $`B`$, note that deleting one of its seven vertices leaves weights summing to $`3\cdot6=18`$, each at least two. Some deletion leaves exactly two doubles. Use the four shapes from the earlier argument for these two doubles on six vertices. Append a seventh vertex with distinct allowed spoke colours, using both missing colours and no doubles. Require all deletion weights at least two. Mark any vertex $`p`$ as exceptional and test the other six roots. Move $`p`$ to the last position, permute the others with nondecreasing collision incidence and keep the least sorted list of doubled edge pairs. This identification respects the exception.

For each exterior star on $`B`$ let $`r`$ count spokes in doubled colours of $`B`$ and $`e`$ indicate an exceptional centre. Every doubled colour has three spokes leaving $`B`$, so $`\sum r=18`$ on the nine stars. There are five exterior exceptions and
```math
\sum(3-r-e)=27-18-5=4.
```
Enumerate positive terms only. Their sum still reaches four. Each star has distinct colours avoiding those at the corresponding base positions. Require that every choice of five base vertices and this centre use at most thirteen colours on its fifteen edges. On replacing any base vertex by the centre, apply the seven-set win tests at the ordinary vertices. For an ordinary centre, if its six spokes to $`C`$ meet $`h`$ doubled and $`m`$ missing colours of $`C`$, require $`d+6+h-m\ge8`$. When $`d\ge3`$, also reject ordinary six-sets of weight two on the centre and five vertices of $`C`$.

For a pair of stars require different colours at each position. For their joining edge retain the colours absent from both stars which pass the win tests on all 21 choices of five base vertices and the centres. A pair is compatible if at least one colour remains. Enumerate pairwise compatible selections in increasing order, with at most five exceptional centres. Discard branches whose remaining available weight cannot reach four. Stop the selection when four is reached.

For $`k`$ chosen stars test the following two conditions.

* Every perfect matching has at least $`k-1`$ edges inside the $`7+k`$ vertices. Bound the unknown joins in each colour by both the number of pair lists containing it and half the number of vertices in such pairs.
* For each triangle of centres some choice of three distinct joining colours from their pair lists must pass the win tests on all 35 choices of four base vertices with those centres. For a seven-set with no tripled colour, the checker also requires weight at least eight when all seven points are known to be ordinary. Different triangles may use different witnesses.

If $`k<4`$, the $`9-k`$ remaining stars still have total $`r`$ equal to $`18`$ minus the sum already selected. Add one star with $`r`$ at most the floor of this remaining average, hence at most three. Treat this centre as exceptional regardless of its true role. Require the same thirteen-colour condition, tests at the retained ordinary base vertices and compatibility with the selected stars. Repeat the matching and triangle checks and continue until four stars are selected. An actual extension would survive.

The search gives 6,752 presentations and 429 representatives. It retains 574,927 positive star roles and visits 482,514 selection prefixes, counting the empty prefix at each base. The additional enumeration gives 317,119 stars in the bases needing it. The triangle routine is called 196 times. No selection survives. Hence every ordinary six-set has weight at least three and every seven-set with exactly one exception has weight at least seven.

## Finding a six-set of weight three

Suppose all ordinary six-sets have weight at least four. On any ordinary seven-set $`B`$, $`3W(B)\ge28`$ gives $`W(B)\ge10`$. Within $`O`$ each colour occurs between two and five times. Summing $`2\binom t2\le6t-10`$ over the fifteen colours yields $`W(O)\le60`$. Yet summing over the 120 seven-sets gives $`20W(O)\ge1200`$. Thus $`W(O)=60`$, every ordinary seven-set has weight ten and every colour has frequency either two or five. Five colours have frequency five. Call them frequent and the other ten rare.

Averaging inside any eight- or nine-subset gives weights 20 and 36 respectively. Each vertex lies in 24 collisions of $`O`$ and every pair in $`60-2\cdot36+20=8`$. Let $`S_x`$ be the four rare colours meeting $`x`$ inside $`O`$. Each colour incident with both $`x,y`$ gives one collision containing the pair, except the colour of $`xy`$, which gives its frequency minus one. Consequently
```math
8=5+|S_x\cap S_y|+3\mathbf1_{xy\text{ frequent}}.
```
Thus a rare edge corresponds to intersection size three and a frequent edge to zero. If $`xy`$ and $`yz`$ are rare and $`x\ne z`$, then $`S_x`$ and $`S_z`$ intersect, so $`xz`$ is rare too. The rare edges form disjoint cliques of degree four, two copies of $`K_5`$ on parts $`A,D`$. The sets of rare colours on the two parts are disjoint. Each part uses five rare colours twice each, and each vertex misses exactly one of its own five colours.

All ten spokes from any $`e\in E`$ to $`O`$ have distinct rare colours since frequent colours meet every ordinary vertex internally. Just five edges from $`A`$ to $`E`$ have an $`A`$-colour, one at each vertex of $`A`$. Choose $`e`$ receiving none. Its spokes into $`A`$ use the five $`D`$-colours and those into $`D`$ use the five $`A`$-colours.

Fix $`a\in A`$. Among the two edges in $`D`$ of the colour of $`ea`$, choose $`uv`$ avoiding the unique vertex of $`D`$ whose spoke from $`e`$ has the $`A`$-colour missing at $`a`$. On $`(A-a)\cup\{u,v\}`$ there is one doubled $`A`$-colour, namely the one missing at $`a`$. The cross edges give three doubles since removing $`a`$ from the five vertices leaves two of the five frequent colours single. Thus the six-set has weight four. Adding $`e`$ introduces four fresh $`D`$-colours and repeats two single $`A`$-colours. This gives weight six with one exception, already excluded.

## Eight collisions on seven ordinary vertices

Suppose $`B\subseteq O`$ has size seven and $`W(B)=8`$. We adapt the [uniform-weight generator](uniform.md#enumerating-the-bases) to enumerate $`B`$. The seven deletion weights $`d_i`$ are at least three and sum to 24. Thus their sorted sequence is one of $`6333333,5433333,4443333`$. For each collision record the complementary triple of vertices, giving a multiset of eight triples with degrees $`d_i`$. Generate by least remaining vertex and then nondecreasing mask, allowing at most three copies of a triple. Identify multisets under permutations preserving the degrees. For each triple impose one of the three matchings on its complement as an edge-colour equality, taking increasing choices for repeated triples. Start with all edges distinct and merge colour classes by these equalities. Retain precisely the proper colourings with weight eight and at most fifteen colours. All true colour identifications are among the collisions. Canonicalize under the stabilizer of the multiset and rename colours by first appearance. Test the seven ordinary roots.

The following lower bounds hold on sets having the indicated numbers of exceptional vertices.

| Size | None | One | Two |
| --- | ---: | ---: | ---: |
| Seven | 8 | 7 | 6 |
| Eight | 16 | 15 | 13 |
| Nine | 30 | 28 | 25 |

The first row is known. The next two follow by summing over single deletions and rounding up, with one refinement for nine ordinary vertices. As in the [collision argument](seven11.md#reduction-to-two-colour-frequencies), weight at most 29 on nine ordinary vertices would give total seven-set excess above eight at most $`10\cdot29-36\cdot8=2`$. Within each eight-set this excess is a multiple of four and hence zero. All nine eight-sets would have weight sixteen, contradicting $`5W=9\cdot16`$.

For a star from $`x\notin B`$ let $`r=R_B(x)`$. The three ordinary centres have $`r\ge8`$, and the six exceptional centres have $`r\ge7`$. Here $`\sum r=105-4\cdot8=73`$. Call a centre a pivot if equality holds in its own lower bound. Since $`3\cdot9+6\cdot8=75`$, there are at least two pivots. If there are $`k`$ of them, $`e`$ exceptional, the nonpivots have total excess $`k-2`$ above the respective next values nine and eight. It follows that at least
```math
3-(k-e)-(k-2)=5-2k+e
```
ordinary centres have $`r=9`$ and at least $`6-e-(k-2)=8-k-e`$ exceptional centres have $`r=8`$.

The [checker](seven8.cpp) enumerates the two kinds of pivots and, as needed, the stars at those next two values. Pick the set $`M`$ of seven spoke colours with the specified $`r`$. Let $`Q_i`$ denote the colours meeting $`i`$ in $`B`$. The colour $`c_i`$ on the spoke to $`i`$ must avoid $`Q_i`$. Writing $`b`$ for the exception indicator at the centre, require
```math
t_{c_i}(B)+|M\cap Q_i|\le d_i+r-8+b.
```
Indeed the left side counts the new collisions containing $`i`$, so replacing $`i`$ by the centre gives weight $`d_i+r`$ minus that left side. For ordinary pivots equality holds for all seven positions, since the eight-set has weight sixteen. Assign all seven colours bijectively to eligible positions. Test all six-sets formed by the centre and five base vertices, requiring weight at least $`3-b`$. Apply the seven-set win tests to all seven replacements.

For two stars with indicators $`b,b'`$ require disagreement at all positions. For each potential joining colour $`c`$ absent from both stars require the nine-set weight
```math
8+r+r'+|M\cap M'|+t_c(B)
```
to meet its lower bound. Also require every replacement of two base vertices by the centres to have weight at least $`8-b-b'`$ and to pass the local tests at the ordinary roots. For efficiency on each replacement the checker counts collisions before the join as the number of colours present at least twice plus twice the number present three times. The join can add zero, one or two collisions according to its frequency on the five retained base vertices. The [packed win comparison](rootcount.md#checking-the-seven-set-calculations) is the same as for the first search. A pair is compatible if some join survives all the conditions. Joining colours for different pairs need not be consistent in this search.

Enumerate every clique of at least two pivots by intersecting the later candidates with the neighbours of each selected pivot. Use at most three ordinary and six exceptional centres. For a selection of $`k`$ pivots including $`e`$ exceptions, require separate cliques of the prescribed minimum sizes among ordinary stars of value nine and exceptional stars of value eight. Every such star must be compatible with each selected pivot. A nonpositive requirement is automatic. The actual pivot set together with the actual stars at the next values would pass. When a selection fails either requirement, larger pivot selections are still tested.

The counts below include all cliques of at least two pivots respecting both role limits. The column **Passed** counts those cliques meeting the ordinary extension requirement. Extra stars are counted only at bases where their generation is needed.

| Degrees | Bases | Tested | Ordinary pivots | Exceptional pivots | Cliques | Ordinary extras | Passed | Exceptional extras | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 6333333 | 417 | 342 | 1,619 | 50,559 | 26,195 | 550,722 | 308 | 333,090 | 0 |
| 5433333 | 5,755 | 3,267 | 29,247 | 545,506 | 316,218 | 6,205,672 | 3,679 | 6,699,769 | 0 |
| 4443333 | 9,326 | 6,182 | 93,785 | 1,072,641 | 604,128 | 12,650,058 | 14,938 | 17,784,888 | 0 |

## Remaining alternative

Choose the forced ordinary six-set $`C`$ of weight three. Each ordinary exterior vertex gives $`R_C(x)\ge6`$ and each exceptional one gives $`R_C(x)\ge4`$. The sum is $`60-4\cdot3=48=4\cdot6+6\cdot4`$, so all ten bounds are equalities. This applies simultaneously to every ordinary six-set of weight three.

The [weight-nine argument](nine.md) uses this equality and the same distinction between ordinary and exceptional centres to exclude the remaining alternative.

## Reproduction and scope

Run from the directory containing the two files, with assertions enabled.

```sh
work=$(mktemp -d)
for name in one6 seven8
do
    c++ -std=c++20 -O3 -march=native "$name.cpp" -o "$work/$name"
    "$work/$name"
done
```

A single-threaded replay took 91 seconds for `one6.cpp` and 397 seconds for `seven8.cpp`. Each checker compares the packed win tests on deterministic samples against direct split enumeration. The exclusions rely on the complete C++ searches and the cited local rules. No formal verification of these programs is claimed.
