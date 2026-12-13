# Exact BEC packing by two-hit expansion without local triangle bounds

**Status:** Exact-product packing theorem for an explicit deterministic host class with balanced growing-degree examples. The result removes the local neighborhood-density hypothesis of the [balanced two-hit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/1ddac66abe0e63b0b454b4d196d51a840fd5a653/research/bec-exact-packing-balanced-two-hit-expansion.md). Direct written self-audit; no independent review, Lean, priority claim or unrestricted resolution.

Keep the degree bounds and parameters of that proof, and assume only conditions 2, 3 and 4: the upper singleton bound, global two-hit bound, and robust lower two-hit bound on large cuts. Then H and F pack. No local triangle, pair-codegree or triple-codegree bounds are required. The earlier balanced exact-product examples satisfy these weaker assumptions.

## Global expansion supplies the local deficit near the degree cap

Write d for the degree of u in F, and $`\rho_u`$ for the edge density on its neighborhood, when d is at least two. Consider a target with $`d\ge(1-2\kappa\gamma)b`$. Apply the global two-hit bound to any $`\ell`$-set Y within its neighborhood. At most b double-hit targets lie inside that neighborhood, and $`b=o(\gamma^2 n)`$ by $`a\ge(\log n)^{10}`$ and $`ab\le n`$. Thus at least $`\kappa\gamma^2n/2`$ of the double-hit targets are outside the neighborhood, each requiring two incidences from Y. Averaging over a uniform $`\ell`$-subset gives

~~~math
\ell[b-\rho_u(d-1)]\ge \kappa\gamma^2 n.
~~~

Since $`\ell\le\gamma a/8`$, this implies $`b-\rho_u(d-1)\ge8\kappa\gamma b`$. But this difference is at most $`(3\kappa\gamma+1-\rho_u)b`$, using $`d\ge(1-2\kappa\gamma)b`$ and $`1\le\kappa\gamma b`$ for large n. So every near-cap target has $`1-\rho_u\ge5\kappa\gamma`$. This is weaker than a fixed density deficit, but it is sufficient.

## Modified good-row and column estimates

Augment the source within its cap and choose the tentative bijection as in the balanced theorem. For each near-cap target u, the hypergeometric calculation gives at least $`3\tau n`$ exactly-two rows with high probability, where $`\tau=1/(4096\mathrm e)`$. Conditional on the inverse image of $`N_F(u)`$, the expected number of conflicts among these contributor pairs is at most $`\rho_u`$ times their number. This uses the uniform image assignment for source pairs that are edges; nonedges cannot be conflicts. The same transposition bound $`2a`$ gives failure $`\exp(-\Omega(\gamma^2n^2/(a^2b)))`$ at deviation $`\kappa\tau\gamma n`$. The expectation gap is at least $`15\kappa\tau\gamma n`$, so at least $`\kappa\tau\gamma n`$ good rows remain simultaneously for every near-cap target. The tentative conflict degree bound still holds on the same draw.

Use local-minimum fixing and thinning as in the balanced theorem. Set $`\epsilon=\zeta\gamma^3`$ for a sufficiently small absolute $`\zeta>0`$. The neighborhood and size controls hold with this tolerance because $`\gamma^6a/D^2\gg\log n`$ under the same degree bounds. High source rows still have the same global two-hit reserve after fixing.

In a near-cap column, two contributors of a good row are jointly fixed with probability at least $`\gamma^2`$, while the independent thinning flag of the row itself fails with probability at least one half. Hence the expected column reserve is at least $`\kappa\tau\gamma^3n/2`$. The balanced theorem's influence bound localized to the contributor set is $`O((D+1)^2(n+a^2b))`$. It now gives failure $`\exp(-\Omega(n/(aD^8)))`$ at half the expectation lower bound. A union bound gives all the near-cap reserves at the same time. A target below the near-cap threshold needs no overlap estimate: for every residual bijection its raw candidate count is at least

~~~math
h-(1-\gamma+\epsilon)a(1-2\kappa\gamma)b
\ge[2\kappa\gamma(1-\gamma+\epsilon)-2\epsilon]n.
~~~

This is of order $`\gamma n`$. High rows and near-cap columns have reserves of order at least $`\gamma^3 n`$, and low rows have linear reserve. As before, the raw worst-case deficit is at most $`2\epsilon n`$, so sufficiently small $`\zeta`$ gives minimum candidate degree $`c_0\gamma^3n`$ uniformly over residual bijections.

## Cut and rotation conditions

Use the balanced proof's cut argument with each side's size at least $`c_1\gamma^3 n`$ for fixed positive $`c_1`$. These sizes still exceed $`\eta n`$ because $`\eta=(\log n)^{-4}`$. The exceptional-singleton cost $`(J+1)ab`$ is $`o(\gamma^2|S||T|)`$ since $`J=o(\gamma^8n)`$. The number of high rows with too many exceptional fixed images remains $`O(Ma)=o(|S|)`$. The remaining rows supply the same density reserve, at least a constant times $`\gamma^2`$, unless low rows already supply constant density. Taking $`\delta`$ to be a sufficiently small constant times $`\gamma^3`$ meets both conditions of [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1). Its maximum-degree condition holds since $`a\le\sqrt n=o(\delta^2n)`$. Its rotation completes a packing.

## Optional spectral replacement for the singleton bound

Condition 2 can alternatively be replaced by $`\|A_F-(b/n)J_n\|=o(b\gamma^8)`$, where $`J_n`$ is the all-ones matrix. For a complete tentative map extending the fixed pairs, write P for its permutation matrix. Its multiplicity on a cut is $`\mathbf1_S^{\mathsf T}A_HP A_F\mathbf1_T`$. The constant-matrix term is at most $`(|S|-|S_\ell|/2)|T|`$, using the same low rows and the degree product. The spectral error is at most $`a\|A_F-(b/n)J_n\|\sqrt{|S||T|}`$; at the above cut scale it is $`o(\gamma^2|S||T|)`$. Thus the proof works without singleton exceptions. The singleton condition or this spectral alternative is used only in the cut, not the pointwise estimates.

## Audit and attribution

This uses [Kim–Liu v1](https://arxiv.org/html/2612.10346v1)'s existing three-image rotation and the balanced two-hit proof. Checked the local incidence averaging, smaller nonclique reserve, localized column concentration at the new tolerance, cut thresholds, and spectral alternative. [Bollobás–Janson–Scott](https://arxiv.org/html/1408.6354v2) is prior random packing against fixed opponents; the result here is a deterministic all-source host condition. No priority or unrestricted resolution is claimed.
