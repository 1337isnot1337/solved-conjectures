# Two thresholds for exterior stars

This is part of [the ten-deletion argument](ten.md) for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155). Let $`O`$ be seven prescribed vertices of a one-factorization of $`K_{16}`$ and $`E`$ the other nine. Write $`W(S)`$ for the number of unordered pairs of edges of the same colour inside $`S`$. Assume that all vertices of $`O`$ lose. We use the following bounds.

* A seven-set meeting $`E`$ in at most one vertex has weight at least eight. One meeting $`E`$ in two vertices has weight at least seven.
* Every ordinary five-set $`X`$ has weight at least one. For every $`e\in E`$ we have $`W(X+e)\ge2`$, with $`W(X+e)\ge3`$ whenever $`W(X)=1`$.

We run two tests with [one program](ten-stars.cpp).

1. **Low.** If some ordinary five-set has weight one, these hypotheses are impossible.
2. **High.** If all ordinary five-sets have weight at least two, then every colour present on $`O`$ occurs three times there.

## Bounds from the earlier stages

The [two-exception search](two7.md) supplies the extra bound at weight one. For an ordinary six-set $`Y`$ write $`d=W(Y)`$ and put $`D=W(O)`$. By the [extension sum](seven.md),
```math
60+6d=D+\sum_{e\in E}W(Y+e)\ge D+72.
```
Hence $`d\ge4`$ and $`3D\ge7\cdot4`$ by summing over the seven deletions of $`O`$.

For $`X\subset O`$ of size five and $`x\notin X`$ put $`q_x=W(X+x)`$. If $`q_e=2`$ for $`e\in E`$, its ten extensions have total weight 72. The two ordinary extensions have weight at least eight and the other eight extensions have weight at least seven. These bounds already sum to 72, so every extension attains its lower bound.

## Two thresholds

Write $`t_c`$ for the number of edges of colour $`c`$ inside $`O`$. We have $`D\ge10`$ by the six-set calculation. In the high test $`D\ge14`$ since the sum of the 21 ordinary five-set weights is $`3D\ge42`$. Also $`\binom{t_c}{2}\le t_c`$ since $`t_c\le3`$. Thus $`D\le21`$, with equality only when all $`t_c`$ are zero or three. This equality is impossible in the low test. Each of seven tripled colours remains present after deleting two vertices, so every five-set then has weight three. We check $`D<21`$ below.

For $`e\in E`$ call the seven edges from $`e`$ to $`O`$ its star and let $`M_e`$ be their colour set. Its increment is
```math
r_e=W(O+e)-D=\sum_{c\in M_e}t_c.
```
In colour $`c`$ the $`7-2t_c`$ unused ordinary vertices must have exterior partners, so the total increment is
```math
S=\sum_{e\in E}r_e=\sum_c t_c(7-2t_c)=105-4D.
```

For each integer threshold $`a`$ the small stars must contribute enough to cover the total deficit,
```math
\sum_{e\in E}\max(0,a-r_e)\ge9a-S.
```
Use $`b=\lfloor S/9\rfloor+1`$ first, keeping only $`r_e<b`$. If this leaves a possible selection, start again, keeping $`r_e\le b`$ and requiring **both** inequalities for $`a=b,b+1`$. The second threshold assigns one extra unit to every selected star. [WildTenHigh.lean](WildTenHigh.lean) proves this bound for all lower thresholds on a common family, as well as the high-case lower bound on $`D`$.

## Ordinary bases and projected stars

Enumerate the internal colours by their matchings. With $`c`$ tripled colours and $`n`$ doubled ones,
$`3c+n=D`$ and $`3c+2n\le21`$. The number of present colours is $`21-2c-n\le15`$. Choose edge-disjoint matchings of these sizes, giving each remaining edge a fresh colour.

* If $`c>0`$, the three-edge matchings are in increasing mask order and likewise for the two-edge matchings. By relabelling vertices, the first triple can be the smallest three-edge matching. Among the vertex permutations sending a triple there, keep the lexicographically least pair of sorted lists. It is safe to perform the same comparison on the list of triples alone before adjoining doubles.
* If $`c=0`$, we have $`D=n=10`$. Fix the unique singleton at the last edge. Repeatedly pair the first remaining edge with each available disjoint edge. Here the matching key orders first by the smaller edge index, then by mask. Check the local test on all seven ordinary roots and keep the least sorted list over the permutations preserving the singleton.

These normalizations include every orbit. For each omitted pair count the matchings retaining two edges on the remaining five vertices. In the low case all these counts must be at least one and at least one must equal one. In the high case every count is at least two. For each $`i\in O`$ put $`d_i=W(O-i)`$ and require $`6d_i\ge D+12`$.

For each star choose seven distinct colours with the desired increment, assigning names to colours absent from $`O`$ in order of their first appearance. Assign these colours to the spokes in all permitted ways. This projects each real star to one generated row. The program checks that every retained row has positive increment. Such a row uses at least one colour present on $`O`$, so two distinct exterior vertices cannot project to it. Their edges to the same ordinary endpoint would have the same colour.

## Extension bounds

Write $`u_i(e)=W(O-i+e)`$. These weights have sum $`3D+4r_e`$ over $`i\in O`$, by counting the three deletions preserving each internal collision and the four preserving each new one. Thus $`3D+4r_e\ge56`$. For fixed $`i`$ the sum over $`e\in E`$ is $`60+6d_i-D`$, with every term at least eight. Accordingly check
```math
8\le u_i(e)\le6d_i-4-D,\qquad u_i(e)+u_i(f)\le6d_i+4-D
```
for distinct $`e,f\in E`$. If the spoke at $`i`$ has colour $`j`$ and the colours incident to $`i`$ inside $`O`$ form $`C_i`$, then
$`u_i(e)=d_i+r_e-t_j-|C_i\cap M_e|`$. The subtractions remove the contribution of the deleted spoke and the contributions of old edges incident to $`i`$. This filters assignments before the direct checks. Apply the local test below on all retained ordinary roots of each $`O-i+e`$.

For every $`X=O-\{i,j\}`$ check $`q_e=W(X+e)`$ against the assumed bounds. Once the positions of the two omitted spokes are fixed, the weight is determined. Start with $`W(X)`$, add one per surviving spoke colour present in $`X`$ and one more per surviving spoke colour doubled in $`X`$. If $`q_e=2`$, require $`u_i(e)=u_j(e)=8`$ by the exact extension weights. When $`W(X)=1`$ the eleven extensions sum to 37, including the two ordinary extensions of weights $`d_i,d_j`$ and the nine exceptional extensions of weights at least three. Thus
```math
q_e+d_i+d_j\le13,\qquad q_e+q_f+d_i+d_j\le16.
```

## Pair test

Keep the first row fixed. For each spoke of the second row using an absent colour, try any still available absent name used by the first row or the next fresh name. This enumerates all possible identifications, up to renaming colours used by neither row. Reject equal entries at a position. Try each joining colour $`c`$ outside the two rows, using just one representative among the still unused absent colours.

For $`X\subset O`$ of size five, let $`M_e(X)`$ be the colours of the surviving spokes and $`t_c(X)`$ the number of edges in that colour inside $`X`$. The pair must give
```math
W(X+e+f)
=W(X+e)+W(X+f)-W(X)
+|M_e(X)\cap M_f(X)|+t_c(X)\ge7.
```
Equality is required if either $`q_e`$ or $`q_f`$ equals two. The last two terms count collisions using one spoke from each row, and collisions using the join. Summing over the 21 choices of $`X`$ gives the early test
```math
3D+6(r_e+r_f)+10(|M_e\cap M_f|+t_c)\ge147.
```
Indeed the three types of collision use four, three and two ordinary endpoints, respectively. These occur in three, six and ten five-sets.

For each choice passing the weight tests apply the local test at the five retained ordinary roots on each $`X+e+f`$. Two rows are compatible if some identification and join pass every test. Different pairs may choose their identifications independently. This relaxation can only increase the number of possible selections.

## Local test

If any colour occurs three times, skip this test. Otherwise the number $`n`$ of doubled colours equals the weight, at least seven. For each ordinary root $`z`$ try all ten splits of the other six vertices into triples $`A,B`$. Reject a split as illegal if a double covers $`zA`$ or $`zB`$. Let $`h`$ count doubles meeting the root and $`j`$ count other doubles meeting each side twice. A legal split suffices to certify a winner in either of two cases.

* $`n-h-j\ge4`$ by the [four unbalanced doubles theorem](regroup46.md).
* $`(h,j)=(4,0)`$ by the [score-40 test](rootcount.md#which-seven-sets-supply-a-winning-root) for $`n\ge7`$.

The second uses [Boruszewski's endgame](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md#which-starts-of-score-40-finish). In both cases the root still belongs to $`O`$, so a successful test rules out that configuration.

## Checking selections

Any real family projects to distinct pairwise compatible rows meeting the deficit inequalities. The search tries cliques in increasing row order. Rows are ordered by increasing increment. After taking a row subtract its two contributions from the remaining targets and retain only later compatible rows. Stop a branch if even the sum over all remaining rows is too small for either target. On the first pass the second target is zero. On the second pass, if the first target remains positive, a further compatible row with increment below $`b`$ is necessary. If none exists, skip all remaining rows of increment $`b`$.

## Replay

From the repository root, run with a C++20 compiler.

```sh
set -e
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic "$dir/ten-stars.cpp" -o "$work/ten-stars"
"$work/ten-stars" low
"$work/ten-stars" high
```

`labelled` counts presentations before the five-set filter. For triple-containing bases this count already fixes the first triple and minimizes the triple list whenever doubles remain to be chosen. For the case of ten doubles it fixes the singleton and applies the local test. `eligible` adds the five-set filter. `bases` counts the orbits remaining after the six-set bounds. `stars` counts retained projected rows on the first pass. `retry` counts bases requiring the second pass and `extra` counts all retained rows on that pass, including the regenerated earlier rows. `tested` and `compatible` count distinct row pairs examined and accepted within each pass, summed over both passes.

### Low

```text
D labelled eligible bases stars retry extra tested compatible survivors
10 4614183 104476 1533 230912 0 0 30688224 627403 0
11 2094658 195097 9897 99520 2681 1081594 8323087 182588 0
12 471883 106284 21836 175538 0 0 6297055 126228 0
13 161437 67969 15130 3847 359 14001 337987 9578 0
14 66181 42097 21725 1751 0 0 29711 1537 0
15 46688 37540 12669 122 0 0 1990 152 0
16 8022 7739 6159 0 0 0 0 0 0
17 2015 1814 1572 0 0 0 0 0 0
18 15796 12912 54 0 0 0 0 0 0
19 125 0 0 0 0 0 0 0 0
20 0 0 0 0 0 0 0 0 0
```

### High

```text
D labelled eligible bases stars retry extra tested compatible survivors
14 66181 8 5 3231 2 964 1516619 14804 0
15 46688 53 19 3577 0 0 437008 19755 0
16 8022 138 77 1905 27 5851 167012 12684 0
17 2015 201 151 4530 1 170 78352 13480 0
18 15796 2884 358 252 5 126 1296 439 0
19 125 125 103 1122 3 87 4819 1830 0
20 0 0 0 0 0 0 0 0 0
```

Of 91,288 bases, 3,078 require the second threshold. None admits the necessary selection. The two runs together give the external hypothesis `TenHighTest` in [WildTenHigh.lean](WildTenHigh.lean). The Lean reduction uses the counting bounds and the deficit inequalities. The C++ enumeration and local winning criteria are separate inputs.
