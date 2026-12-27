# Seven collisions with one exceptional vertex

**Lemma for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** For a one-factorization of $`K_{16}`$ write $`O,E`$ for two complementary eight-sets, called ordinary and exceptional. Suppose no ordinary vertex is a winning deletion. Use the following weight bounds.

* Every six-set with at most two exceptions has weight at least two.
* On seven vertices the minimum is at least eight with no exceptions and at least seven with one or two exceptions.

The [local win tests](rootcount.md#which-seven-sets-supply-a-winning-root), including [completion with four unbalanced doubles](regroup46.md), must fail at every ordinary root of every seven-set. They apply only in the absence of a tripled colour. Under these hypotheses we exclude **every seven-set of weight seven with exactly one exception**. The argument also gives weight at least three on every six-set with at most one exception.

## Three cases

Write $`t_c(S)`$ for the number of edges of colour $`c`$ inside $`S`$ and $`W(S)=\sum_c\binom{t_c(S)}2`$ for its collision count. Recall the [weight identities](seven.md). A collision has four endpoints, so the weights after single deletions from $`S`$ sum to $`(|S|-4)W(S)`$. The increments $`R_S(x)=W(S+x)-W(S)`$ for exterior vertices sum to
```math
  (|S|-2)\binom{|S|}2-4W(S).
```
Indeed the matching of colour $`c`$ sends $`|S|-2t_c(S)`$ edges out of $`S`$.

In particular, the ten seven-sets extending any six-set of weight two have total weight $`10\cdot2+60-8=72`$. Use this to choose a seven-set $`B`$ of weight seven with one exception $`p`$. Call a six-set **tight** if it has weight two and exactly one exception.

0. If there is an ordinary six-set of weight two, its two ordinary extensions have weight eight and all eight exceptional extensions have weight seven, since the lower bounds sum to 72. Choose $`B`$ with $`W(B-p)=2`$, maximizing its number of tight subsets among all such choices.
1. Now suppose every ordinary six-set has weight at least three. If a tight six-set exists, its ten extensions each have weight at least seven. At most two have larger weight. At least one of its three ordinary extensions therefore has weight seven. Choose $`B`$ maximizing the number of tight subsets. This maximum is positive.
2. Finally suppose all six-sets with at most one exception have weight at least three. If any $`B`$ remains, all seven single deletions have weight three, since their weights sum to 21.

These are stages 0, 1 and 2 of [the checker](one7.cpp). At stage $`s`$ all six-sets with fewer than $`s`$ exceptions have weight at least three.

## Bases and stars

Start from a minimum-weight single deletion of $`B`$. Its weight is two or three. For two, choose two edge-disjoint pairs of edges, each pair forming a matching. For three, choose three such pairs or a single three-edge matching. Give each chosen matching its own colour and every remaining edge a fresh colour. Identifying vertex permutations and renaming colours by first occurrence gives 24 representatives.

Append one vertex, listing all proper spoke colourings of the required increment, introducing new colours in order of first use. Check the minimum deletion weight and try every location for $`p`$. If $`p`$ realizes the minimum, we can choose it as the appended vertex. Require failure of the local tests at the other six vertices. Order these six by deletion weight then by incidence with a tripled colour, and put $`p`$ last. Use the lexicographically least first-occurrence record over the tied orders, reading edges $`ij`$ with $`i>j`$ by increasing $`i`$ then $`j`$.

Summing over single deletions and rounding up gives the following lower bounds. The first row uses also $`W\ge21-15=6`$ on any seven vertices.

| Size | No exceptions | One | Two | Three |
| --- | ---: | ---: | ---: | ---: |
| Seven | 8 | 7 | 7 | 6 |
| Eight | 16 | 15 | 14 | 13 |
| Nine | | 28 | 26 | 24 |

As in the [spoke search](eight.md#covering-the-unused-spoke-colours), a star is an exterior centre $`x`$ with seven spokes to $`B`$. Its increment $`r=R_B(x)`$ is at least eight for an ordinary centre and seven otherwise. The two ordinary and seven exceptional centres have total increment $`105-28=77`$.

For a specified $`r`$ choose each seven-colour spoke set $`M`$ with $`\sum_{c\in M}t_c(B)=r`$. Assign it bijectively to the spokes, avoiding the colours $`Q_i`$ already at each position $`i`$. With $`c_i`$ the colour assigned there, the one-position replacement has weight
```math
 W(B-i+x)=W(B-i)+r-t_{c_i}(B)-|M\cap Q_i|.
```
The subtractions count collisions lost through the removed spoke and removed base edges, respectively. Require the seven-set bounds and failure of the local tests at each ordinary root. For $`r=7`$ the eight-set has weight fourteen with two exceptions. Its eight single deletions have weight at least seven and total weight 56, so every replacement weight is seven. Require also the six-set bounds on the centre with any five base vertices.

Whenever a replacement is another eligible base, its number of tight subsets cannot exceed the chosen maximum. In stage 0 this comparison is used only for replacement of $`p`$ by an exception. For $`W(B-p)=2`$ require the specified weights eight or seven when replacing $`p`$. For each tight $`B-i`$ every centre contributes a nonnegative excess $`W(B-i+x)-7`$. These excesses sum to two since the extension by $`i`$ itself has excess zero. Thus a partial selection cannot spend more than two at any such position. The previous and added excess are each at most two. Their sum plus one fits in three bits with the high bit set exactly for a violation.

Two stars must disagree at every position. Try all joining colours $`c`$ outside both spoke sets. The nine-set weight
```math
  7+r+r'+|M\cap M'|+t_c(B)
```
must meet the table bound. For each of the 21 replacements of two positions by the centres, require the seven-set bound and failure of all applicable local tests at ordinary roots. Keep a pair if some join passes all tests. Different pairs may use their own choices independently.

## Covering the remaining spokes

Call a centre low if $`r\le8`$. If the $`k`$ low centres contribute $`d=\sum_{\rm low}(9-r)`$, then
```math
 d=9\cdot9-77+\sum_{r>9}(r-9)\ge4.
```
At most $`d-4`$ centres have increment above nine. Hence at least $`13-k-d`$ further centres have increment nine.

Enumerate all cliques of low stars in increasing index order subject to the counts of ordinary and exceptional centres and the excess limits. Test each with $`d\ge4`$ as the entire low set, continuing to larger cliques even if this test fails. Require the indicated number of further compatible stars of increment nine. If a clique exceeds an excess limit, all larger cliques containing it also fail.

At each position the nine colours absent from the base there must each occur on exactly one exterior spoke. Fix the whole low set. While more stars are required, at least one of any $`d-3`$ still unfilled colours at a single position must occur on an increment-nine star. To restrict to a particular kind of centre add the remaining allowance for centres of the other kind to the number of colours chosen. To require zero excess at a particular tight deletion add the remaining excess allowance there. These bounds can be combined by addition. Among choices with enough unfilled colours the checker chooses one with the fewest candidate stars, branches on all of them and repeats. The unrestricted choice is available while more stars are required. Every actual extension has a branch at every step.

With $`l`$ centres selected, each colour must have at least $`l-1`$ edges on the $`7+l`$ points since at most $`9-l`$ matching edges can leave. For a colour offered on $`a`$ joins incident to $`b`$ distinct centres, at most $`\min(a,\lfloor b/2\rfloor)`$ of those joins can take the colour. The final capacity test combines this upper bound with the known occurrences on base edges and spokes.

## Split calculation

Use the [packed comparison](rootcount.md#checking-the-seven-set-calculations) with the following changes. On a split let $`j`$ count doubles away from the root meeting each side twice. For $`n`$ doubles including $`h`$ at the root, the four-unbalanced-double test also permits $`j\le n-h-4`$ on a legal split. Thus take the larger of the previous table entry and $`\min(4,n-h-4)`$. There are at most seven doubles away from the root, so the cap does not change the test. The extra bound is nondecreasing in $`n`$ and nonincreasing in $`h`$, preserving the shortcut that artificially increases $`n`$ alone before assigning a join. The special entry $`(h,n)=(4,6)`$ is unchanged.

Use ten-bit fields with penalty 48 for an illegal split. The largest comparison threshold is at most $`7\cdot4+6=34`$. Each field before comparison is at most $`6\cdot48+7\cdot7=337`$. Adding $`511`$ minus the threshold contributes at most 518, so there is no carry. As before, the high bit is clear exactly at or below the threshold. The checker compares deterministic samples against direct split enumeration.

## Replay

From the repository root, run with C++20 and assertions enabled.

```sh
set -e
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native "$dir/one7.cpp" -o "$work/one7"
for stage in 0 1 2
do
    "$work/one7" "$stage"
done
```

Two optional indices after the stage restrict the replay to a half-open interval of the lexicographically sorted representatives, starting at zero. Presentations and representatives count all bases in that stage on every run. Sum the star and survivor counts over disjoint intervals. Stars of increment nine are generated only for bases that need them.

| Stage | Presentations | Representatives | Low stars | Ordinary stars of increment nine | Exceptional stars of increment nine | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 66,221 | 18,951 | 10,285,705 | 21,289,106 | 11,609,615 | 0 |
| 1 | 333,312 | 43,711 | 40,929,900 | 51,578,806 | 156,744,356 | 0 |
| 2 | 1,848 | 394 | 113,423 | 18,958 | 246,243 | 0 |

All 63,056 representatives fail before the matching-capacity test. Thus stages 0 and 1 exclude a six-set of weight two with at most one exception, and stage 2 excludes the remaining case of a seven-set of weight seven with exactly one exception. A single-core replay took approximately 16, 93 and 0.2 minutes respectively.

## Conditional Lean reduction

[WildNineBounds.lean](WildNineBounds.lean) proves the displayed lower bounds for eight and nine vertices. [WildNineOneSeven.lean](WildNineOneSeven.lean) proves the choice of stage and base, the bound on excess for tight six-sets and the rule for covering unfilled colours. It uses the matching inequalities in [WildEightCapacity.lean](WildEightCapacity.lean). The theorem `WildFour.Factorization.one_seven` also takes the bound of at least two missing colours on six-sets with at most two exceptions, derived in the [nine-deletion proof](nine-deletions.md). It raises the lower bound to eight for seven-sets with one exception, conditional on `OneSevenTest`. The enumeration, symmetry reduction, local tests and counts rely on the C++ search.
