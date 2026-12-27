# Perfect B-colorings of degree six

OpenAI Codex and Cinna Davis, 27 December 2026.

In the notation of [Gyárfás, Sárközy and Wagner](https://doi.org/10.1016/j.disc.2026.115005), $f(d)$ is the smallest $n$ for which a simple $d$-regular bipartite graph on $n+n$ vertices has a partition of its edges into $d$ perfect matchings such that every four-cycle is rainbow. The [abstract with formulas](https://www.booksci.cn/literature/145980014.htm) gives $12\le f(6)\le14$.

This note gives an exhaustive decision method for the two remaining orders. Both searches finished without a coloring, so $f(6)\ge14$, and with the published upper bound $f(6)=14$. It does not address the unrestricted density question.

## Reduction to small incidence matrices

Write the bipartite adjacency matrix as a list of rows. Identify each row with the set of its $d$ neighboring columns. Each all-one rectangle of $a$ rows and $b$ columns has $ab$ different colors. Indeed two cells on a common line differ by properness, while any pair off a common line lies on a four-cycle inside the rectangle. Hence $ab\le d$, and when equality holds every color must appear inside it.

Put $q=\lfloor d/2\rfloor$. Each pair of rows intersects in at most $q$ columns, and the same holds with the classes interchanged. If $`t_{ij}`$ is the intersection size of rows $i,j$, then for each $i$

```math
\sum_{j\ne i}(q-t_{ij})=(n-1)q-d(d-1).
```

Indeed each column through $i$ contains $d-1$ other rows. Since all summands are nonnegative, we can prune a partial sum as soon as it exceeds this budget. Two columns have at most $n-2d+q$ common zeros by taking the complement of their union. These constraints on columns apply even while constructing a row prefix. We also discard a prefix if a column already exceeds degree $d$ or cannot reach it.

## Which rows must be tried

We describe the complete search in [the C++ source](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-burr-graham-sos-rainbow-four-cycle/check_degree_six.cpp). A set of columns is a bit mask read from its highest bit downwards. At a prefix of $k$ chosen rows, columns with the same prefix form consecutive groups. To standardize one proposed row, sort its ones ahead of zeros within each group.

Start by choosing two rows of minimum intersection $r$. Try every integer from zero to $\lfloor d(d-1)/(n-1)\rfloor$ for $r$, since the minimum is no larger than the average. Forbid any subsequent pair of rows with intersection less than $r$. In each step place the new row in standardized form, refining the groups. After the first two rows choose a row whose standardized value is least among the remaining rows, breaking ties arbitrarily. The search therefore rejects a possible later row if its standardized value in the **old** groups is smaller than the value just chosen.

This rule preserves a labeling of every possible graph. Given a completion, move the selected row to the next position and permute the columns inside the old groups to standardize it. All previous entries are unchanged. The standardized values in every earlier grouping are unchanged as well, since those groups were unions of the old ones. The candidate list keeps **all** placements of a future row that survive the tests, even if only one can be used as the very next row. Thus future column permutations never require recovering a discarded placement. No test assumes an automorphism of the completed graph.

## Testing matchings in the prefix

A partial assignment for a single color chooses a column $`y_i`$ in each row $i$ placed so far. It starts empty. When adding row $j$ extend all surviving assignments in every way subject to the following necessary conditions.

1. The chosen columns are distinct. For each older row $i$, at most one of the crosses $`(i,y_j),(j,y_i)`$ is a one. Otherwise there is a four-cycle with two edges of this color.
2. For two rows sharing $d/2$ columns or three rows sharing $d/3$ columns, some selected cell in those rows must lie in their intersection. The all-one rectangle would otherwise use $d$ colors without this color.
3. For every placed row count partners among the other placed rows for which **neither** cross is present. The count may not exceed $n-2d+1$. In a completion there are $d-1$ partners with each cross present, by the two degree conditions and bijectivity of the matching. These two lists are disjoint by the first rule, leaving exactly $n-2d+1$ partners.

Every color of a valid completion survives by induction. We reject a prefix with fewer than $d$ surviving assignments or a supported cell in no assignment. Starting at five rows, and always at a complete matrix, also test whether $d$ surviving assignments can partition all its supported cells. Repeatedly choose a remaining cell occurring in as few available assignments as possible, try every assignment containing it, and retain only assignments disjoint from that choice. Every partition gives a surviving branch. The first successful partition suffices for the test. The list forwarded to the next row still includes every surviving single-color assignment.

At a complete matrix the column tests ensure regularity. A successful partition consists of perfect matchings by the distinct-column rule. Its four-cycles are rainbow by the first rule and properness. Conversely the row ordering and the prefix tests preserve a branch for every possible perfect B-coloring. This proves that an exhausted search decides nonexistence.

## Outcome

The first program excluded order 12 and, at order 13, every case with two disjoint rows. It then reached its time limit. The remaining cases were decided by [a faster version](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-burr-graham-sos-rainbow-four-cycle/check_degree_six_fast.cpp) with the same row order and column standardization. It adds the following necessary conditions, each valid in every completion.

1. A column that already has $d$ ones takes no further one, and a column that needs a one in every remaining row gets it. When a column has all its ones, each color must already use it.
2. If two columns share $q$ ones, or share $n-2d+q$ zeros, no later row may add another.
3. Any three rows share at most $d/3$ columns.
4. The sum of $q-t_{ij}$ over $j\ne i$ equals the budget above exactly. A prefix is dropped when the listed candidates cannot reach that total, or must exceed it.
5. At least $n-k$ candidates must remain after $k$ rows, and they must supply enough ones for each column.

| $d$ | $n$ | least row intersection | result |
|---|---|---|---|
| 6 | 12 | 0, 1, 2 | none |
| 6 | 13 | 0 | none, 3.8 s |
| 6 | 13 | 1 | none, 113 s |
| 6 | 13 | 2 | none, 98 s |

The least intersection is at most $30/12$, so these cases are complete. No run was cut off. The program also gave the expected answers in six controls: colorings for $(d,n)=(2,3),(3,7),(4,8),(5,12)$ and none for $(4,7),(5,11)$. Its source has SHA-256 `de29721d940a4de5337c149cb9166f2220273a987059b7fe6f235aa101e47b33` and the output log has SHA-256 `5b9495995ffc076c6ee06914dcf98dececf799b77fa29ebab8b745a9f2a41512`.

A separate session read the first program and found no gap. A second session read the faster one, including the added conditions, and found no gap. The upper bound 14 is taken from the published abstract and was not rechecked here. The exclusion of order 13 rests on one program run.
