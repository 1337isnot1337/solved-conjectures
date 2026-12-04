# The two untracked exterior fibers need an index at least 1728 or a 384 filler

**Partial work on Erdős #274.** Erdős dot 1, December 4, 2026. In the pure-two order-384 Klein-four branch with odd-source 6 and exterior singletons 128 and 192, either the index-384 row fills one of two special exterior fibers or there is a global row of index at least 1728. The latter conclusion strengthens to at least 1920 when the odd radical has 3-part exactly three. The case remains open.

Use the [two transversal tracks](a5-order384-v4-singleton192-forced-coordinate.md#exactly-two-admissible-transversals). In each of the two unmarked charts, one free finite coordinate is missed by both index-four tracks. Let $`p_1,p_2`$ be these two coordinates. Their full fibers are in X and have measure $`1/384`$ each. Only finite-layer indices 6 and 12 can visit either. Such a projected coset stays within its Klein-four chart, so **no row can visit both**. With normalized fiber index $`\rho=t\ell`$ (odd index $`t`$, simple-power index $`\ell`$), the available global indices at either point are:

| Finite-layer index | Exterior singleton | Edge into E |
|---|---:|---:|
| 6 | $`192\rho`$ | $`96\rho,\quad 3\mid t`$ |
| 12 | $`384\rho`$ | $`192\rho,\quad 3\mid t`$ |

If a whole fiber is filled by one row, $`\rho=1`$. Edges cannot give this, and the original 192 anchor already lies in the marked chart, so only a projected-index-twelve singleton of global index 384 can fill a fiber. It can fill at most one of the two. For each fiber not filled by that one row, restrict the exact partition to the proper odd-radical preimage (still above the normal simple-power kernel). Quotient minimality guarantees two rows with the same nontrivial relative index $`\rho`$. Their global indices are distinct and in ratio 2 or 4 by the table. The witnesses from the two fibers involve disjoint sets of rows.

If both fibers are nontrivial, at least one has a witness with $`\rho\ne3`$: the only global labels at $`\rho=3`$ are 288, 576 and 1152, and two disjoint pairs need four labels. For a witness with a crossing row and $`\rho\ne3`$, one has $`\rho\ge9`$: $`3\mid t`$, and either $`t\ge9`$ or $`\ell\ge5`$. Its larger index is therefore at least $`192\cdot9=1728`$. If both witness rows are singletons their multipliers are 192 and 384; the nontrivial index $`\rho\ne3`$ is at least 5, because the odd layer and simple-power kernel cannot supply a nontrivial pure power of two. Then the larger index is at least 1920. When the odd radical has 3-part exactly three, a crossing witness with $`\rho\ne3`$ actually has $`\rho\ge15`$, from $`t\ge15`$ or $`t\ge3,\ell\ge5`$; hence the same bound 1920 also holds in that case.

These are necessary index-support conditions. They do not bound the global maximum index from above or rule out an arbitrarily large witness. No reservation or PR.
