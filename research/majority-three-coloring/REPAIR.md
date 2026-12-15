# Repairing one violation can require logarithmically many changes

This concerns a proposed way to use the [two-violation theorem](README.md) in [issue #1762](https://github.com/1337isnot1337/solved-conjectures/issues/1762). A vertex violates the majority condition when more than half its out-neighbors have its color. The **excess** is the number of such wins minus half the outdegree rounded down. A repair can assign any of the three colors to each vertex. Its distance is the number of vertices whose color changes, with no restriction on the final class sizes.

**Theorem.** For all sufficiently large integers $t$, some regular tournament of order $n=12t+3$ has an equal-size three-coloring with just one violation, of excess one, for which every repair has distance greater than $\lfloor(\log_6 n)/5\rfloor$.

Consequently even a bounded sequence of bounded moves, allowed to pass through worse colorings, cannot always repair such a starting point. A single swap or a cyclic exchange on three vertices need not reduce the violation count. The tournament itself admits a majority three-coloring by the minimum-degree result in the [original note](README.md). The problem here is proximity to a *specified* coloring. The [subsequent tournament proof](TOURNAMENT.md) controls the number of vertices at their limit as well as the violations, so the colorings chosen on reduced instances admit a repair within four changes.

## Two finite examples

The [earlier 11-vertex example](../wrap-codex2-2-1212/repair.md) cycles when only the violating vertex is moved to preserve a maximum cut. All six states allow a successful swap. Counting distinct resulting colorings, with the triangle written first, gives the following.

| Triangle colors | Valid swaps out of 40 | Valid three-cycles out of 96 |
| --- | ---: | ---: |
| 001, 100, 010 | 10 | 13 |
| 101, 110, 011 | 6 | 32 |

In contrast, [the construction and checker](check_repair.py) give a **219-vertex example of exact distance four**. The three classes are consecutive groups of 73 vertices numbered from zero. Every outdegree is 109. Vertex 5 has 55 same-color wins, and every other vertex has at most 54. Changing vertices 0 and 9 to color 1 and vertices 91 and 95 to color 0 works.

Here is the short certificate ruling out all distances one to three. In each class $A$, call the first 18 vertices guards. Every guard has at least 54 wins in its class. For every $x$ outside $A$ and every $y$ in $A$, the program checks that there is a guard $g$ in $A$ with $y\to g\to x$. In any nonempty change of at most three vertices, some receiving class has at most one departure. Indeed, two receiving classes with at least two departures each would require four changes, and a unique receiving class has no departures. Choose an entrant $x$ there and take $y$ to be the departing vertex, or any member of the class if none departs. The guard $g$ stays, gains a win and loses none. This proves the lower bound even for changes that unbalance the classes.

## Proof of the theorem

Write $m=4t+1$. Start with three classes of size $m$, each containing $t$ guards and $3t+1$ other vertices called helpers. Distinguish one guard $z$. We will arrange for every guard to be at the majority limit, with $z$ one win over. Many guards will witness each possible small change. We first obtain them randomly, then make the tournament regular while preserving at least one witness for each change.

### Starting orientation

Orient all edges independently. When both ends are guards or both are helpers, use fair coins. A guard beats a helper in its own class with probability $5/6$ and a helper outside it with probability $1/3$. The expected numbers of wins are

| Vertex | Inside its class | Outside its class |
| --- | --- | --- |
| Guard | $(t-1)/2+5(3t+1)/6=3t+1/3$ | $t+2(3t+1)/3=3t+2/3$ |
| Helper | $3t/2+t/6=5t/3$ | $3t+1+4t/3=13t/3+1$ |

Both rows sum to $6t+1$. Set $B=10\sqrt{n\log n}$ and $r=\lfloor(\log_6 n)/5\rfloor$. With probability tending to one the following hold simultaneously.

1. Every inside and outside count differs from its mean by at most $B$. Each guard has at least $t/4$ wins and at least $t/4$ losses against the helpers of each individual class.
2. For every ordered pair of distinct helpers $x,y$ there are at least $t$ other helpers $w$ with $x\to w\to y$.
3. For every class $A$ and disjoint sets $P,Q$ with $|P|+|Q|\le r$, at least $n^{3/4}$ guards of $A$ outside $P\cup Q$ beat all of $P$ and lose to all of $Q$.

For (1) apply Hoeffding's inequality and a union bound. The smallest expectation for a guard's wins or losses against the helpers of one class is $(3t+1)/6$. For (2), each of the $9t+1$ candidates succeeds independently with probability $1/4$, so the failure probability for a fixed pair is exponentially small in $t$. For (3), fixing $A,P,Q$ leaves at least $t-r$ candidates. Their required edges are disjoint since no candidate belongs to $P\cup Q$. Each succeeds with probability at least $6^{-r}$. The expected number is at least $(t-r)n^{-1/5}$, eventually more than twice $n^{3/4}$. A multiplicative Chernoff bound beats the $\exp(O((\log n)^2))$ choices. Fix an orientation satisfying (1)–(3).

### Exact degrees

Give each ordinary guard exactly $3t$ inside and $3t+1$ outside wins. Interchange these targets at $z$. For each count at each guard, reverse the necessary edges to helpers, choosing uniformly without replacement among those of the required orientation. By (1) there are enough choices for all sufficiently large $t$, since at most $B+2$ reversals per count are needed. Choices at distinct guards are independent conditional on the starting orientation.

Each helper is incident with an expected number of reversals at most $3t\cdot 4(B+2)/t$. Its count is a sum of independent indicators over guards. Another Chernoff bound and union bound give a choice with $O(B)$ reversals at every helper.

Now each helper's outdegree differs from $6t+1$ by $O(B)$. These deviations sum to zero, since every guard already has the target degree. While a helper $x$ has a surplus and $y$ a deficit, reverse both edges of a helper path $x\to w\to y$. This transfers one win from $x$ to $y$ and leaves the intermediary's degree unchanged.

For each transfer use only original paths from (2) with neither edge previously reversed. Exclude intermediaries already used $\lceil n^{2/3}\rceil$ times. There are $O(nB)$ transfers in total, so only $O(nB/n^{2/3})=o(n)$ intermediaries can be excluded this way. Each helper is an endpoint $O(B)$ times and an intermediary at most $\lceil n^{2/3}\rceil$ times, so only $o(n)$ edges incident to either endpoint have been touched. For fixed endpoints, the candidate paths use distinct edges. Thus (2) always leaves a path.

All helper inside counts remain $5t/3+o(n)$, strictly below $3t$ for large $t$. The tournament is regular and $z$ is the unique violation. For fixed $A,P,Q$ in (3), only guard–helper reversals can destroy witnesses. A reversed edge must be incident to a helper of $P\cup Q$ to do so. At most $O(rB)=o(n^{3/4})$ witnesses are lost.

### Why small changes fail

Consider any nonempty change of at most $r$ vertices. Let $A$ receive at least one entrant, let $P$ be its entrants and $Q$ its departures. A surviving witness stays in $A$, gains $|P|$ same-color wins and loses none. It now has more than $3t$ such wins, proving the theorem.

Run `python3 check_repair.py` beside this file for both finite examples. The large-order result is a written probabilistic proof. See the [research and review record](README.md#follow-up-on-issue-1762) for scope and credit.
