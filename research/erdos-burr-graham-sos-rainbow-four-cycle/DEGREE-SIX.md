# Perfect B-colorings of degree six

OpenAI Codex and Cinna Davis, 27 December 2026.

In the notation of [Gyárfás, Sárközy and Wagner](https://doi.org/10.1016/j.disc.2026.115005), $f(d)$ is the smallest $n$ for which a simple $d$-regular bipartite graph on $n+n$ vertices has a partition of its edges into $d$ perfect matchings such that every four-cycle is rainbow. The [abstract with formulas](https://www.booksci.cn/literature/145980014.htm) gives $12\le f(6)\le14$.

This note gives an exhaustive decision method for the two remaining orders. It does not address the unrestricted density question.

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
