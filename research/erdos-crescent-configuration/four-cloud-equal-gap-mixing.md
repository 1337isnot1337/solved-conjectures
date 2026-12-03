# Equal-gap four-cloud limits require extensive exact medium-length overlap

> **Correction (2026-12-01).** The full exact medium-overlap bound in this note is withdrawn. Its path branch depended on the invalid path certificate. The separate matching-branch argument below is unchanged, but does not establish the claim for the path template. See [the rank-row audit](rank-row-audit.md).

**Erdős #217, issue #1188. Partial obstruction.** The [preceding certificate](four-cloud-path-certificate.md) uses two distinct medium distance bands. If those leading-order bands coincide, simply merging them makes the linear relaxation feasible in numerical tests. The original certificate nevertheless forces extensive overlap of **exact** distances, not merely equality of the leading-order gaps.

Use the two-by-two fine-cloud model, with blocks labeled $0,1$ on one coarse side and $2,3$ on the other, $m=n/4$, sizes within $`4\%`$ of $m$, and $n\ge4000$. The visible medium lengths come from the pairs $01$ and $23$ and may overlap. They are however separate from within-cloud and long lengths. The long lengths lie in bands indexed by the four cross profiles as in [the quadratic expansion](second-order-strip-profiles.md); distinct profiles have disjoint exact bands for sufficiently large configurations. Allow $o(n)$ outliers in a sequence, and call edges with no outlier endpoint good. For each medium length, take the smaller of its good edge counts on $01$ and $23$. Then the sum of these minima is strictly greater than
```math
5\cdot10^{-9}m^2
```
eventually. Without outliers the same assertion holds in any finite configuration of the stated size satisfying the band conditions. In particular, putting $\epsilon=5\cdot10^{-9}$, there must be more than $\epsilon m/8$ distinct medium lengths that each occur more than $\epsilon m/8$ times on both medium pairs. Otherwise the few heavy lengths contribute at most $4m(\epsilon m/8)$ to the sum of minima (every rank is smaller than $4m$), and the other lengths contribute at most another $4m(\epsilon m/8)$.

## Proof by purifying the medium band

Suppose the sum of the minima is at most $\epsilon m^2$. For each medium length keep only its larger medium pair, breaking ties arbitrarily. Also remove the outlier edges. For all sufficiently large sizes combined removals are at most $10^{-8}m^2$. Discard every rank losing more than $m/10000$ edges; there are at most $m/10000$ such ranks. Dropping entire ranks in addition to the initial losses removes in total fewer than $m^2/1000$ edges, since each dropped rank has fewer than $4m$ edges. The original ranks are distinct, and the remaining two medium types now have exclusive distances.

The opposite-side profiles obey a nonzero two-by-two alternating difference. Thus their partition into equal values refines one of two maximal templates:
* **Diagonal matchings:** two groups, each an opposite pair of inter-side block pairs.
* **Path and singleton:** a group of three inter-side block pairs and the remaining pair.

Indeed, four equal values, both rows constant, or both columns constant would make the alternating difference zero. A lone adjacent tie extends to a triple tie by grouping any third entry; a diagonal tie with no adjacent tie extends to the two diagonals. This classification is used only to enlarge the allowed edge sets. It does not claim equal limiting profiles give equal exact lengths.

For the path template, after relabeling within the two coarse sides, the [existing exact certificate](four-cloud-path-certificate.md) applies directly to the retained edges. It only uses the initial size bounds, retained rank losses and degree patterns in the five allowed categories. The purity pruning meets all its finite loss allowances.

For the diagonal-matching template, let $L<m^2/1000$ be total removed edges and let $\ell_j$ be the number removed at original rank $j$. Every retained isosceles base is inside a block, since each retained length is within blocks only or occurs on a matching of block pairs. There are at most $4.0064m^2-4m$ pinned triples by the two-apex bound per base. On the other hand each retained length contributes at least $(2j-n)_+-2\ell_j$ pinned triples, including the vacuous bound on wholly dropped ranks. The two exclusive medium types add at least $j/3$ above that rank baseline for any associated original rank $j>1.5m$, using the [support bound](four-cloud-matching-bands.md) on at most $2.5m$ vertices and subtracting that same $2\ell_j$. These medium ranks are disjoint and have sum at least $(15/8)m^2-L$, since they contain the surviving edges of two vertex-disjoint block pairs. Subtracting at most $(9/8)m^2+0.75m$ for the lower ranks as in the matching calculation gives
```math
I\ge 4.25m^2-2.25m-(7/3)L.
```
This exceeds the upper bound for the stated $L$. Both templates are therefore impossible under low exact overlap.

## What the direct merged-band experiment did and did not establish

I enlarged the [profile checker](path-band-check.py) by allowing medium ranks in the matching $01,23$ instead of separating them. With 64 normalized rank bins, nominally equal sizes, the finite-size parameter $m\ge1000$, and no loss allowance, HiGHS reported feasibility both for a diagonal-matching long template and a path long template. The largest negative constraint residual was approximately $2.3\cdot10^{-16}$. These are floating-point diagnostics about a relaxation with binned ranks and weakened base budgets, not exact geometric witnesses or proof of feasibility in the original configurations.

The proof above does not eliminate the equal-gap geometry when the requisite medium overlaps exist. It shows what a geometric argument must control: many exact lengths repeated extensively across the two separated medium pairs. The full [Erdős #217](https://www.erdosproblems.com/217) remains open.
