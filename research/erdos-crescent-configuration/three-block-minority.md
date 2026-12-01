# Distance classes must mix edge types across three macroscopic blocks

**Erdős #217, issue #1188. Partial obstruction.** The [previous certificate](three-band-certificate.md) required every distance class to be pure. This version allows arbitrary intercenter distance collisions, and quantifies how much exact mixing they must supply.

Partition a planar crescent into three blocks of size at least $n/5000$ each. Give every edge one of four types: internal (all three blocks combined), or one of the three unordered pairs of different blocks. For each distance class pick a type with the most edges of that class; its other edges are called minority edges. Ties can be resolved arbitrarily. If $n\ge10000$, the total number of minority edges is strictly greater than $10^{-8}n^2$.

In particular, with $\epsilon=10^{-8}$, more than $\epsilon n/2$ distinct lengths have more than $\epsilon n/2$ minority edges each. Otherwise those few lengths contribute at most $\epsilon n^2/2$, and the remaining lengths in total contribute at most $\epsilon n^2/2$. For three tight clusters about an isosceles but not equilateral triangle of centers, the short-distance, singleton cross-pair, and repeated cross-pair bands can be separated. Then these lengths each occur more than $\epsilon n/2$ times in both of the pairs of blocks at the repeated center distance. No conclusion that such overlaps are impossible is claimed.

## Purifying the classes without assuming heredity

Suppose the minority total is at most $\epsilon n^2$. Put $\theta=10^{-4}$. Drop every class with more than $\theta n$ minority edges, and in the other classes keep only the most frequent type. The dropped classes number at most $\epsilon n/\theta$. This removes at most $\eta n^2$ edges altogether, where $\eta=\epsilon(1+1/\theta)=0.00010001$: dropping classes costs at most $n$ edges each and the individual removals cost at most $\epsilon n^2$. A class with original multiplicity $j$ that was not dropped keeps between $j-\theta n$ and $j$ edges. No new crescent or new histogram is assumed; the rank still means the **original** multiplicity.

The surviving edge graph in each class preserves the degree cap and the isosceles constraints. In particular all remaining isosceles bases lie within blocks, since every surviving class has just one type. For the smallest block of mass $c$, its incident cross classes that survive have original rank at most $(3c+\theta)n$. Therefore
~~~math
c(1-c)-\eta\le ((3c+\theta)^2+(3c+\theta)/n)/2.
~~~
If $1/5000\le c\le0.18$, the concave quadratic $c-5.5c^2$ is at least $0.00019978$ by its endpoint values. The inequality would bound it above by $\eta+3c\theta+\theta^2/2+(3c+\theta)/(2n)\le0.00018102$. Hence the smallest block has mass at least $0.18$, permitting the same initial box as before.

## Certified changes to the linear relaxation

Use the original normalized rank intervals but omit dropped classes. The total remaining count mass is at least $1-1/N-\epsilon/\theta$, with $N=10000$. In a bin starting at $k/B$, the normalized kept multiplicity may be as small as $\max(0,k/B-\theta)$; the upper bound is unchanged. Use this smaller lower bound throughout the constraints on kept edge mass and in cross category isosceles costs and cap tests. Each lower bound on the column totals of edge mass loses $\eta$; upper bounds do not change. The per-base budgets do not increase. The outer rank-budget prune for all cross edges similarly uses original rank cap $(3b+\theta)n$ and allows the disappearance of $\eta n^2$ cross edges.

The [checker](band_interval.py) uses the same exact rational incompatibility test as in the earlier certificate. Run `python band_interval.py --minority` with SciPy available; the LP solver proposes weights only. A box is rejected by a degree/rank inequality or by a rational certificate, not the solver's infeasibility flag or objective value. The run certified 1288 boxes, pruned seven directly, and left none unresolved.

## Scope

The lower bound is on exact color mixing for an arbitrary partition, whether geometric distance bands overlap or not. It gives an explicit common-distance requirement in the two-equal-band setting. Deriving a contradictory upper bound on that shared multiplicity for a planar crescent remains open, as does the full conjecture.
