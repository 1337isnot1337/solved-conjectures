# Exact certificate excludes the remaining four-cloud path band near balance

> **Correction (2026-12-01).** The certificate in this note is withdrawn. The old rank row undercounted multi-neighbor patterns. The corrected relaxation is numerically feasible with the stated allowances, so this note does not exclude the path template. See [the rank-row audit](rank-row-audit.md).

**Erdős #217, issue #1188. Partial, computer-assisted obstruction.** This rules out the [triple-coincidence case](four-cloud-triple-coincidence.md) for four clouds of sizes within 4% of equal, for sufficiently large sizes. It also works with $o(n)$ outliers. In combination with the preceding exclusion of the other coincidence patterns, there is no two-by-two four-cloud degeneration in this size range with unequal transverse gaps and the stated profile concentration.

## Necessary counting relaxation

Write $m=n/4$ (not necessarily integral), and label the blocks $0,1,2,3$ with the two coarse sides $01$ and $23$. In the path template, good-good edges of each length occur in just one of the five categories:
- internal to single blocks (possibly the same length in several blocks);
- one of three separate pair bands $01$, $13$, and $23$;
- the three-pair band $02,03,12$.

Assume all four block sizes are between $0.96m$ and $1.04m$ and $m\ge1000$. A good edge is an edge with no outlier endpoint. Keep only good edges, and discard any rank losing more than $m/10000$ edges. With $o(n)$ outliers, the number of such ranks is $o(m)$, so is at most $m/10000$ eventually. The total number of edges removed, including the dropped ranks, is $o(m^2)$, ultimately at most $m^2/1000$. These same loss bounds may simply be used as finite hypotheses. Untouched distance classes have ranks $1,\ldots,n-1$; when pruning, keep that original rank label, not the new edge count.

For each kept rank $j$, put uniform rank-count mass on the interval $[(j-1)/m,j/m)$, of length $1/m$. The interval belongs to the rank's category. Split it at bin boundaries. In each bin, the mass of each category is a variable $p$. For each allowed block and each nonzero degree pattern into its neighboring blocks for that category, use a variable $x$: the count of vertices with that pattern divided by $m$, integrated over the rank mass of the category in the bin. Patterns include every vector of nonnegative integer degrees whose sum is 1, 2, or 3. The cap is the no-four-concyclic condition. Degrees toward a block are counted separately; for internal lengths the sole neighbor type of a vertex is its own block.

The code imposes these necessary constraints, all rational:
- The sum of category masses in a bin is at most $1/16$. Across all bins there is mass at least $4-1/1000-1/10000$.
- For each block and category, the sum of its pattern masses is at most $1.04p$. A cross pair has equal degree totals counted from opposite sides. Count its edges from one side; for an internal block divide the degree count by two.
- In bin $k$, the edge mass of a category is bounded above by $((k+1)/16+1/1000)p$ and below by $\max(0,k/16-1/10000)p$. This follows from the old rank bin and its maximum loss. The sum of pair edge masses across bins is bounded by the products of the size bounds, allowing total losses up to $1/1000$ in each lower bound. Internal pair mass similarly uses the complete graph within its block, so its lower bound also allows $1.04/(2\cdot1000)$ for the diagonal subtraction.
- For each block pair of base endpoints, charge every degree pattern for its exact number of pinned isosceles triples of that base type. The charge is $\binom{d}{2}$ for two neighbors in the same block and the product of their two degrees for neighbors in different blocks. Every unordered base has at most two apices because its perpendicular bisector is a line and no three points are collinear. In units of $m^2$, the total charge for a same-block base type is at most $1.04^2$; for a cross base type it is at most $2(1.04)^2$.

Every variable lies between zero and $1.04/16$. The relaxation does not assume realizability of the fractional variables or use geometric information other than the degree and base caps and band memberships.

## Exact evaluation

Let the assembled rational inequalities be $Ax\le b$. For any nonnegative integer row weights $w$, the box constraint gives
~~~math
(1.04/16)\sum_t\min(0,(w^T A)_t)\le w^T A x\le w^T b.
~~~
The [bundled weights](path-band-weights.json) make the left bound exceed the right bound by exactly $116181852663/2000000$. Thus no feasible vector exists. Run `python3 -S path-band-check.py` with [the checker](path-band-check.py) and the weights in the same directory. The default verifier uses only the standard library, reconstructs all 2,395 inequalities, and checks 1,045 positive row weights using rational arithmetic. A separate optional generation mode uses a floating-point solver to find weights; it is not needed for verification.

## Scope

With no outliers this excludes the path template for all $n\ge4000$ in the stated balance range, including blocks not exactly equal. With $o(n)$ outliers it excludes any unbounded sequence satisfying the profile assumptions. This does not force arbitrary crescents into four clouds, cover equal transverse gaps, or exclude all size ratios in the four-cloud model. The full eventual nonexistence [Erdős #217](https://www.erdosproblems.com/217) remains open.
