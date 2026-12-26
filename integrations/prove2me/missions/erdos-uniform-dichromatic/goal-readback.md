## `uniform_deletion`

Write $`L=\log_2 k`$. Both assertions are required.

1. Some real $`c>0`$ and some natural $`k_0`$ work for every natural $`k\ge k_0`$ and all natural $`e,r`$ with $`r\in\mathrm{deletionCounts}(e,k)`$. Then
   $`\displaystyle e-r\ge(k-1)\sqrt{2e}+ck^2L.`$
   There is no lower bound on $`e`$ or explicit minimum for $`k_0`$. Empty admissible sets give a vacuous assertion.

2. For each real $`\varepsilon>0`$, there is a natural $`k_0\ge3`$ such that for every natural $`k\ge k_0`$ and every natural $`e\ge(2+\varepsilon)k^2L^2`$, there exists a greatest $`r`$ in `deletionCounts e k` satisfying
   $`\displaystyle e-r\le(2k-3)\sqrt{\frac{2(k-1)e}{k-2}} +(2+\varepsilon)k^2L^2.`$

The second assertion entails attainment and nonemptiness at every such integer $`e`$. It optimizes over all witnesses collectively. The two thresholds may differ. All displayed bounds are inclusive, with real subtraction, division and square roots.

The proof is a placeholder.
