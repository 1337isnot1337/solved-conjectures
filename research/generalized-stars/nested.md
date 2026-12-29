# One additional point in the set selection argument

Use the [trailing levels](trailing.md) notation for the [generalized stars](README.md). The following result works all the way down to $`r=2b+1`$ for consecutive splits, where $`b`$ is the last split. Its proof strengthens the Frankl–Katona selection argument of [PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920) using the degree induction in [Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7). It then uses the cost replacement argument in [trailing levels](trailing.md#two-splits).

## Intersection with an extra row

Consider $`N`$ indexed subsets of an $`h`$-set, allowing repetitions. We call them rows, and the ground points columns. Say that a selection has shift $`d`$ if the intersection of its $`p`$ selected rows has size $`p-d`$. We seek such a nonempty selection and an **extra row**, outside the selection, containing the intersection.

**Lemma.** For $`d\ge2`$, if $`N\ge h+d`$ and there is no such selection with an extra row, then $`N=h+d`$ and every row is the full ground set.

Here are two restrictions preserving failure.

* Fix a row of size $`k`$. Intersect the remaining rows with it, working on those $`k`$ columns. A selection of shift $`d-1`$ with an extra row would work after including the fixed row in the selection.
* Fix a row of size $`k`$ and a column $`x`$ in it. Use just the other rows containing $`x`$, intersected with the fixed row and with $`x`$ deleted. A selection of shift $`d`$ with an extra row on these $`k-1`$ columns would work with the original shift. Adding the fixed row restores exactly $`x`$ to the intersection, and the extra row contains $`x`$.

First, failure at shift one implies $`N\le\max(1,2h)`$. Induct on $`h`$. The result for zero columns is immediate. With $`N\ge2`$ no row is empty. For every row of size $`k`$ and column $`x`$ in it, the second restriction and induction bound the degree of $`x`$, the number of rows containing it, by
```math
 1+\max(1,2k-2)\le2k.
```
Weight an incidence in column $`x`$ by the reciprocal of its degree. Each row has weight at least $`1/2`$ and each column at most one, giving the claim.

For shift two induct again on $`h`$, the zero-column case being immediate. Assume $`h\ge1`$, $`N\ge h+2`$ and failure. Every two rows meet, since otherwise they give the desired selection with any other row as extra. For every row of size $`k`$, the first restriction and the shift-one bound give $`N-1\le2k`$. For each column $`x`$ in this row, the second restriction and induction give degree at most $`k+2`$.

If this last bound is attained, the smaller instance has $`k+1`$ rows on $`k-1`$ columns. By induction every row through $`x`$ contains the entire fixed row. Every other column in that fixed row therefore occurs in exactly those same $`k+2`$ rows. Since every row meets the fixed row, every row contains it. Thus $`N=k+2`$ and $`N\ge h+2`$ force $`k=h`$ as required.

Otherwise every incidence in a row of size $`k`$ has column degree at most $`k+1`$. The reciprocal-degree count gives
```math
 h\ge \sum_\text{rows}\frac{k}{k+1}
 \ge N\frac{N-1}{N+1}
 =N-2+\frac{2}{N+1}>h,
```
a contradiction. This proves shift two. For $`d>2`$ induct on $`d`$. Fix any row of size $`k`$. The first restriction gives $`N-1\le k+d-1`$. Since $`N\ge h+d`$, necessarily $`k=h`$ and $`N=h+d`$, proving the lemma.

## Nested sizes

Call a set free for a union-closed family if it contains no nonempty member. Suppose the family includes the empty set and has ground size $`b+c`$ with $`c>b`$. If every $`b`$-set contains a nonempty member, then the family has nested members of sizes $`c,c+1`$.

Indeed take an inclusion-maximal free set $`I`$, $`h=|I|\lt b`$. For every $`x`$ outside $`I`$ choose $`J_x\subseteq I`$ such that $`\{x\}\cup J_x`$ belongs to the family. Apply the lemma at shift $`d=c-h\ge2`$ to the $`N=b+d>h+d`$ rows $`I\setminus J_x`$. Union the members indexed by the selected $`p`$ rows. The union has size
```math
 p+h-(p-d)=c.
```
The member indexed by the extra row adds exactly its own outside point. This gives the nested pair.

## Two consecutive splits

Take $`a=b-1`$ and $`r=b+c`$ with $`c>b`$. Let $`A=d_a>1`$ and $`B=d_b>1`$ be the only nontrivial degrees. Suppose $`D=AB\le n`$. Then the [maximum obstructing relation](reduction.md) is
```math
 M_r=\max\{n^{r-b-1}D^{b+1},\,n^{r-b}D^{b-1}A\}.
```
The generalized star Turán number has the same order for $`n\ge r`$ up to constants depending only on the fixed rank $`r`$. The two exact lower constructions are [the restricted alphabets and the cyclic sum](trailing.md#exact-relation-maxima-in-some-cases).

For the upper bound call $`U`$ safe if every coordinate in it has maximum conditional support greater than $`D`$ given its complement. This is a union-closed family. A largest free set $`I`$ of size $`h`$ can be specified successively at cost $`D`$ per point after the rest. Each nonempty remainder fails safety somewhere, and additional conditioning only reduces supports. If $`h\ge b+1`$ this proves the first bound. If $`h\lt b`$, the nested pair gives a successful order by taking its members as the last $`c`$ and the last $`c+1`$ positions. The larger set defeats all tests from $`a`$ and the smaller one defeats all tests from $`b`$. This contradicts obstruction.

It remains that $`h=b`$. The ordinary [selection fact](large.md#a-set-selection-fact) gives a safe $`c`$-set $`C`$ since $`c>b`$. Writing $`Z`$ for its complement, every point of $`Z`$ has cost at most $`A`$ given the rest of $`Z`$. Otherwise order that point last in $`Z`$ and put $`C`$ after $`Z`$. If $`I`$ meets $`Z`$, start the order specifying $`I`$ after its complement and replace the cost of its last point in $`Z`$ by $`A`$. If $`I\cap Z=\varnothing`$, use one cost $`A`$ inside $`Z`$ before specifying $`I`$, giving $`n^{r-b-1}D^b A\le n^{r-b}D^{b-1}A`$. Both counts give the second bound.

## Checks

Run `python3 -I -B nested_check.py`. The [checker](nested_check.py) enumerates 3,493 row multisets for shift one and 232,957 for higher shifts, including the equality cases and the construction of the nested members. It also checks the shift-one example of two copies of each singleton on one through eight columns. In that example any two identical rows have no extra row containing their intersection and any two distinct rows have empty intersection.

## Lean verification

[The selection proof](StarNestedSelection.lean) encodes a row as
$`I\setminus C_i`$. Indices and columns can have different types. The
theorems `Stars.extra_row_shift_one` and `Stars.extra_row_rigidity`
give the row counts and the equality case. The strict surplus
result `Stars.extra_row` gives `Stars.select_nested`.

[The projection count](StarNestedCost.lean) uses the maximum
conditional supports in [the greedy proof](StarGreedy.lean).
[The two-split upper bound](StarNested.lean) uses
[exact-size selection](SuffixEntropy.lean) as well as nested selection.
Above the first bound a free $`b`$-set must meet the complement of the safe suffix.
Otherwise adding any one point of that complement gives a free
$`(b+1)`$-set, already covered by the first bound.

[The lower constructions](StarNestedLower.lean) use a cyclic sum
on marked coordinates. Allowing every residue gives the restricted
alphabet. For $`D\le n`$ and $`2b\lt r`$, `Stars.Nested.relation_exact`
proves equality for the finite relation maximum. With $`r\le n`$,
`Stars.Nested.star_bounds` gives the two inequalities for the Turán
number with the explicit rank factors of [the reduction](StarMaxima.lean).
For $`r=11`$ with $`d_4=2`$ and $`d_5=3`$ the numerical test uses
$`n=12,18,30`$ to check both choices of the larger term and their tie.

Run the [verification script](verify_suffix.sh) from `lean/` with the
pinned dependencies available.

```sh
lake env bash ../research/generalized-stars/verify_suffix.sh
```

Clear1nsight used OpenAI Codex for the argument, Lean formalization and finite checks.
