## Erdős extremal-deletion goal

`Prove2MeErdosVertexCriticalOrientations.extremal_deletion` asserts a conjunction of four claims. Write $`D(e,k)`$ for `deletionCounts e k`.

1. **Universal retained-edge lower bound.** For every natural $`k,e,r`$, if $`k\ge2`$ and $`r\in D(e,k)`$, then
   $`\displaystyle (k-1)\sqrt{2e}\le e-r.`$
   Thus every qualifying deletion leaves at least this many edges.

2. **Eventual upper bound on the minimum retained-edge count.** For every natural $`k\ge3`$, there exist a positive real $`C`$ and a natural threshold $`e_0`$ such that for every natural $`e\ge e_0`$, there exists a natural $`f`$ satisfying
   $`\displaystyle f=\max D(e,k),\qquad e-f\le C\sqrt e.`$
   Both $`C`$ and $`e_0`$ may depend on $`k`$. The maximum $`f`$ may depend on $`e`$ and $`k`$.

3. **Exact case $`k=2`$.** For every $`e\ge3`$, the greatest element of $`D(e,2)`$ is zero. This asserts existence of qualifying graphs for every such edge count and rules out any positive qualifying deletion count.

4. **Exact case $`k=1`$.** For every natural $`n`$ and every simple graph $`G`$ on $`\mathrm{Fin}(n)`$, $`G`$ is vertex-critical at one if and only if $`n=1`$.

**Counts and vacuities.** The inequalities use real arithmetic, including real subtraction and square roots. In the first claim, an empty deletion set makes the implication vacuous. In the second and third claims, `IsGreatest` requires membership as well as maximality, so empty sets cannot satisfy those conclusions. The second claim covers **every sufficiently large integer edge count**, with no restriction to a subsequence. The theorem does not separately classify deletion counts for $`k=0`$, or for $`k=2`$ and $`e<3`$.

**Proof status.** The entire conjunction ends in `by sorry`. No proof of any conjunct is supplied.
