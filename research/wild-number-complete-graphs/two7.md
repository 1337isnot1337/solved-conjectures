# Seven collisions with two exceptional vertices

For the [ten-deletion argument](ten.md), work in a one-factorization of $`K_{16}`$ with seven ordinary vertices $`O`$ and nine exceptional vertices $`E`$. Write $`t_c(S)`$ for the number of edges of colour $`c`$ inside $`S`$ and $`W(S)=\sum_c\binom{t_c(S)}2`$. Suppose no ordinary vertex is a winning deletion. Use the following hypotheses from the preceding reductions.

* Every six-set with at most two exceptions has weight at least two. A six-set with three exceptions has weight at least one.
* Every seven-set with at most one exception has weight at least eight. A seven-set with two exceptions has weight at least seven.

The six-set rules use the [fourteen-colour theorem](rootcount.md) and Krystian Boruszewski's [four winners in a rainbow six-set](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six). For the seven-set rules see the [one-exception search](ten7.md) and [three winners at weight six](two6.md). On every seven-set examined without a tripled colour require failure of the [local tests](rootcount.md#which-seven-sets-supply-a-winning-root) at every ordinary root, including [completion with four unbalanced doubles](regroup46.md).

**Claim.** Every ordinary five-set has weight at least one. If it has weight one, every extension by one exceptional vertex has weight at least three.

## Choosing the pair

Use the [collision identities](seven.md). The seven-set weights extending any six-set $`T`$ sum to $`60+6W(T)`$. If $`T`$ has one exception, two ordinary extensions have weight at least eight and eight exceptional extensions have weight at least seven. Their total excess over these bounds is $`6(W(T)-2)`$. In particular a weight-two $`T`$ forces equality in every extension.

Write $`D=W(O)`$. An ordinary six-set $`T`$ has one extension of weight $`D`$ and nine of weight at least eight. Thus $`6W(T)\ge D+12`$, giving $`W(T)\ge4`$ since $`D\ge8`$. Summing over the deletions of $`O`$ gives $`3D\ge28`$, so $`D\ge10`$.

Let $`X\subset O`$ be a five-set with $`a=W(X)\le1`$. Put $`q_x=W(X+x)`$ for $`x\notin X`$. Suppose $`q_e=2`$ for some $`e\in E`$. Choose $`f\in E\setminus\{e\}`$ minimizing $`q_f`$. Then $`W(X+e+f)=7`$ by the equality above. Put $`b=q_e`$ and $`c=q_f`$. The eleven $`q_x`$ sum to $`30+7a`$, so
```math
 2+8c+2\cdot4\le30+7a.
```
As $`c\ge2`$, the possible $`(a,b,c)`$ are $`(0,2,2),(1,2,2),(1,2,3)`$. The checker identifies a stage by $`3a+b+c-4`$, giving indices 0, 3 and 4.

Excluding these three stages forces $`q_e\ge3`$ for every exceptional extension whenever $`a\le1`$. Then $`a=0`$ would give $`30\ge 9\cdot3+2\cdot4`$, a contradiction. The [finite tests below](#replay-and-scope) exclude all three stages, proving the claim.

## Bases

The [checker](two7.cpp) adapts [one7.cpp](one7.cpp) and [two6.cpp](two6.cpp). Start with $`X+e`$ of weight two. This means exactly two repeated colours, each occurring on a matching of size two. Choose two such matchings with disjoint edge sets and give every other edge a fresh colour. These are the [four starting types](two6.md#bases) up to vertex and colour permutations. The shared generator also produces six-sets of weight three, giving 24 types overall. Only the four weight-two types contribute to the stages used here.

Append $`f`$ in all ways attaining weight seven. Use distinct spoke colours free at their base positions, introducing new colours in order of first appearance. Require weight at least two on every single deletion. Mark $`e`$ in all six positions subject to $`b\le c\le3`$ and apply the local tests at the five ordinary vertices. Count such a marked colouring as a presentation. The checker counts edges inside $`X`$ directly when determining $`a`$.

To obtain a representative, put the five ordinary vertices first and the exceptions last. Within each group order vertices by increasing weight after deletion, then by increasing incidence with a tripled colour. Read edges $`ij`$ in increasing $`i`$ then $`j`$ for $`i>j`$, naming colours by first occurrence. Use the lexicographically least record over tied orders. For fixed $`X,b,c`$ choose the pair realizing the least such representative among all eligible pairs in the factorization. This choice will be used when one exception is replaced.

## Stars and their excesses

Write $`B=X+e+f`$. The first row of the table follows from the hypotheses and $`W\ge21-15`$ on seven vertices. For a set of size $`n`$ each collision survives $`n-4`$ single deletions. Thus to obtain the next row, sum the lower bounds for all single deletions, divide by $`n-4`$ and round up.

| Size | No exceptions | One | Two | Three | Four |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seven | 8 | 8 | 7 | 6 | 6 |
| Eight | | 16 | 15 | 13 | 12 |
| Nine | | | 28 | 25 | 23 |

For each exterior centre $`x`$, its star consists of the seven spokes into $`B`$. Write $`M_x`$ for the set of their colours and $`r_x=\sum_{j\in M_x}t_j(B)`$ for the increment over $`W(B)`$. The table gives $`r_x\ge8`$ at an ordinary centre and $`r_x\ge6`$ at an exceptional one. Each colour $`j`$ sends out $`7-2t_j(B)`$ spokes, so the nine increments sum to $`\sum_j t_j(B)(7-2t_j(B))=105-4W(B)=77`$.

Choose each seven-colour set with the desired increment and assign it bijectively to the spokes avoiding the base colours $`Q_i`$ already incident at each $`i\in B`$. If the spoke at $`i`$ has colour $`j`$, the replacement weight is
```math
 W(B-i+x)=W(B-i)+r_x-t_j(B)-|M_x\cap Q_i|.
```
The subtractions account for deleting the spoke and the old edges through $`i`$ respectively. This permits filtering assignments before completing the star. Check all seven replacements against the table and the local tests. Check all six-sets on the centre and five base vertices against the six-set bounds. Whenever one of these has one exception and weight two, require the exact extension weights on adjoining either omitted vertex.

If $`x\in E`$ replaces an exception of the same $`q`$ value and the resulting seven-set has weight seven, reject any earlier representative. Such a replacement preserves both chosen weights and the lower bound on the other exceptional $`q`$ values. A least choice therefore survives.

There are three nonnegative excesses per centre, one for the five-set and one for each of two six-sets.

1. The $`X`$ excess is $`q_x-4`$ at each of the two ordinary centres or $`q_x-c`$ at each of the seven exceptional centres. Its total is $`U=30+7a-b-c-8-7c`$.
2. For each of $`X+e,X+f`$, use the excess of the extension by $`x`$ over eight or seven according to the role. Their totals are $`6(b-2),6(c-2)`$, since the original extension to $`B`$ contributes zero.

Partial sums cannot exceed these totals. The checker uses five bits per excess. The first bound is at most eleven, the others at most six, so two valid masks add without carry. At an ordinary centre $`x`$, apply the ordinary six-set bound to $`X+x`$ as well. Its two exceptional extensions by $`e,f`$ have combined excess over eight at most $`6q_x-22`$, by leaving the other seven exceptions at eight and $`O`$ at $`10`$.

## Pairs

Two stars must disagree at every position. For their join try every colour $`j`$ absent from both stars. Check the nine-set weight
```math
 7+r_x+r_y+|M_x\cap M_y|+t_j(B)
```
and the weight of $`X+x+y`$, given by
```math
 q_x+q_y-a+|M_x(X)\cap M_y(X)|+t_j(X),
```
where $`M_x(X)`$ restricts the spokes to $`X`$. In both formulas the intersection counts collisions between spokes and the final term counts collisions with the join. If both centres are ordinary, the second weight is $`D`$, between $`10`$ and $`6\min(q_x,q_y)-12`$. Otherwise require the seven-set bound, with equality when one $`q`$ value is two.

On all 21 two-position replacements check the seven-set table and the local win tests. Skip the local win test whenever a colour occurs three times. Otherwise use the [packed split calculation](two6.md#packed-scores), placing the two centres at the omitted positions. The checker precomputes each base-edge and spoke contribution and changes the centre bit for the second star. It compares deterministic samples of single and pair calculations with direct enumeration.

Retain the list of passing joins for each pair. A selection must have a nonempty list for every pair. With $`k`$ selected centres each colour must occur at least $`k-1`$ times inside the $`7+k`$ vertices, since at most $`9-k`$ matching edges can go outside. The [capacity test](two6.md#compatibility) bounds the possible joins in each colour by the smaller of the number of lists containing it and half the number of incident centres, rounded down.

## Selecting low stars

Call stars with $`r\le8`$ low. If the complete set of low stars has size $`k`$, its deficit satisfies
```math
 d=\sum_{r\le8}(9-r)=4+\sum_{r>9}(r-9).
```
In particular $`d\ge4`$ and at most $`d-4`$ remaining stars exceed nine. Enumerate pairwise compatible low stars in increasing index order, respecting the role counts and excess bounds. For the first star always allow all increments below eight. If every low star has increment eight, at least four are needed. The checker may leave out of the first choices any union of classes with combined upper bound at most three. A fixed spoke position and colour give a class of size at most one in the actual selection. Ordinary centres account for at most two, and stars with positive $`X`$ excess for at most $`U`$. The program tries combinations of these bounds, greedily choosing large position-colour classes. It places the retained first choices before the omitted classes in the enumeration so the least actual low star is eligible.

For each clique with $`d\ge4`$ test it as the complete low set, still exploring larger cliques if needed. A failed capacity test already excludes every larger selection containing the same stars. Require at least $`13-k-d`$ further compatible stars of increment nine. A nonpositive requirement is automatic. While another star is needed, fix a base position. Every unfilled colour there must be used exactly once by the remaining stars. Choose $`d-3`$ unfilled colours. Some remaining star of increment nine must use one of them, by the bound on stars above nine. To insist on one role add the remaining allowance for the other role to the number of chosen colours. To insist on zero $`X`$ excess also add the remaining $`X`$ budget. Only use a restriction when enough colours are available. Choose the position, restriction and colours giving the smallest candidate list, branch on all of it, and repeat until the requirement is met. The unrestricted choice is always available while another star is needed. Apply capacity to each final selection. The actual stars and joining colours would pass these checks.

## Replay and scope

From the repository root, run with C++20 and assertions enabled.

```sh
set -e
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/two7.cpp" -o "$work/two7"
for stage in 0 3 4
do
    "$work/two7" "$stage"
done
```

Two optional additional integers select a half-open range of zero-based representative indices within one stage. A complete replay covers all representatives in the three rows below. The presentation and representative totals refer to the whole stage. The star counts can be summed over disjoint ranges. Increment-nine stars are generated only if needed.

| Stage | $`(a,b,c)`$ | Presentations | Representatives | Low stars | Ordinary stars at nine | Exceptional stars at nine | Survivors |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | (0,2,2) | 73,902 | 10,139 | 5,000,808 | 5,758,563 | 5,868,437 | 0 |
| 3 | (1,2,2) | 29,072 | 4,521 | 2,995,354 | 5,468,190 | 3,984,238 | 0 |
| 4 | (1,2,3) | 79,934 | 24,425 | 26,002,842 | 48,566,184 | 77,225,722 | 0 |

[WildTenTwoSeven.lean](WildTenTwoSeven.lean) derives the stated claim in `ten_average` from the finite exclusion `TenTwoSevenTest` and the earlier inputs. The checker accepts only stages 0, 3 and 4. They exclude all 39,085 representatives. The enumeration and local tests are external computations.
