# Lean formalization of the rigidity of complements of bounded-degree graphs

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3911) with Claude Opus 5.6. Claude and Cinna Davis wrote the proof.

The module [BoundedDegreeComplementRigidity](../../lean/Conjectures/BoundedDegreeComplementRigidity.lean) proves Theorem 1, Corollaries 2 to 5 and all lemmas of the [written proof](PROOF.md), under the hypotheses of each statement. No theorem from the literature is assumed.

## Definitions

- `IsRigid d G` is the definition of the module [CodegreeRigidity](../../lean/Conjectures/CodegreeRigidity.lean): every framework of `G` in $`\mathbb R^d`$ whose coordinates are algebraically independent over $`\mathbb Q`$ is infinitesimally rigid. For generic frameworks rigidity and infinitesimal rigidity are equivalent by a theorem of Asimow and Roth. That equivalence is not formalized.
- `rig G` is the largest $`d\le n-1`$ such that `G` is generically $`d`$-rigid. `maxwell G` is the largest $`d\le n-1`$ with $`dn-\binom{d+1}2\le e(G)`$. `MaxwellSharp G` says that the two numbers are equal. This fails for the complement of $`K_{3,3}`$ (`not_maxwellSharp_compl_bip`).
- `symSpace ℂ F` is the space $`L_F`$ of complex symmetric matrices supported on the edges of `F`. `Xset F ρ` is the set $`X_\rho`$ of its elements of rank $`\rho`$. `isotropic k W` is the set of all $`n\times k`$ matrices `B` with $`B^{\mathsf T}WB=0`$. `cod k ρ` is $`c(\rho)`$.
- `dimVar X` is the dimension of a set `X` of complex points. It is the Krull dimension of the ring of polynomial functions on `X`, which is the dimension of the Zariski closure of `X`.

## Main theorems

All names are in the namespace `BoundedDegreeComplementRigidity`. The graph `F` has $`n`$ vertices and maximum degree at most $`D`$, and $`D\ge1`$ unless it is stated otherwise.

| Written result | Lean theorem | Statement |
| --- | --- | --- |
| Theorem 1 | `complement_rigid` | For $`k\ge1`$ and $`n\ge k+2`$ the complement of `F` is generically $`(n-1-k)`$-rigid in each of the cases (i), (ii) and (iii) |
| Corollary 2 | `rig_compl_ge` | The explicit lower bound for the rigidity dimension of the complement |
| Corollary 2, asymptotic form | `rig_compl_asymptotic` | If $`D(n)=o(n)`$, there is one sequence $`\varepsilon(n)\to0`$ such that $`(1-\varepsilon(n))n\le\mathop{\mathrm{rig}}(\overline F)\le n`$ for all graphs `F` on $`n`$ vertices with maximum degree at most $`D(n)`$. Here $`D(n)=0`$ is allowed |
| Corollary 3 | `isRigid_of_minDegree` | For $`1\le d\lt n`$, the minimum degree condition (1.1) and one of the five extra conditions imply that `G` is generically $`d`$-rigid |
| Remaining case (1.2) | `remaining_case` | If $`1\le d\lt n`$, (1.1) holds and `G` is not generically $`d`$-rigid, then all conditions in (1.2) hold |
| Corollary 4 | `maxwellSharp_of_regular` | The complement of a $`D`$-regular graph is Maxwell-sharp if $`n\ge4D-1`$, or if $`n=4D-2`$ and $`D\le4`$ |
| The same for regular graphs of large degree | `maxwellSharp_of_regular_dense` | A $`k`$-regular graph with $`k\ge\frac{3n-6}4`$ is Maxwell-sharp if the inequality is strict or if $`n\le17`$ |
| Rigidity from Maxwell-sharpness | `MaxwellSharp.isRigid` | A Maxwell-sharp graph is generically $`d`$-rigid for every $`d\le n-1`$ that the edge count allows |
| Equality for regular graphs | `rig_compl_regular` | For $`D`$-regular graphs with $`n\ge4D-1`$ the bound of Corollary 2 is an equality |
| Corollary 5 | `maxwellSharp_of_card_edges` | If $`e(F)\gt(2D-1)(4D-1)`$, then the complement of `F` is Maxwell-sharp. Here $`D=0`$ is allowed |
| Upper bound in Section 1 | `rig_le_maxwell` | The rigidity dimension is at most the Maxwell dimension, for every graph |
| Lemma 6 | `isRigid_compl_iff` | For $`n=d+1+k`$, rigidity of the complement in dimension $`d`$ is equivalent to the absence of a dependence for generic `B`. Generic means that one fixed nonzero polynomial does not vanish at `B` |
| Lemma 7 | `dimVar_isotropic_le`, `dimVar_component_le` | For symmetric `W`, the set `isotropic k W` and all its subsets have codimension at least $`c(\rho)`$, where $`\rho`$ is the rank of `W` |
| Formula (2.1) | `cod_eq_even`, `cod_eq_odd` | The closed formulas for $`c(\rho)`$ |
| Lemma 8 | `isRigid_compl_of_dim` | If $`n=d+1+k`$ and $`\dim X_\rho\le c(\rho)`$ for every $`\rho\ge1`$ with $`X_\rho\ne\emptyset`$, then the complement is generically $`d`$-rigid |
| Lemma 9 | `dimVar_Xset_le_mul` | If $`X_\rho\ne\emptyset`$, then $`\dim X_\rho\le D\rho`$ |
| Proposition 10 | `dimVar_Xset_le` | $`\dim X_\rho\le D\rho(1-\frac\rho{2n})`$ if $`X_\rho`$ is not empty |
| Sharpness of Proposition 10 | `dimVar_blockSet` | For $`q\ge1`$ disjoint copies of $`K_{D,D}`$, take $`0\le r\le D`$ and $`\rho=2rq`$. The matrices of rank $`r`$ in each block form a subset of $`X_\rho`$ of dimension $`q(2Dr-r^2)`$. This is the bound of the proposition, and it is also the dimension of $`X_\rho`$ |
| Lemma 11 | `exists_balance` | Under the dimension bounds of Lemma 11, a positive diagonal scaling of the subspace brings every diagonal entry of the orthogonal projection within $`\varepsilon`$ of the target, for any $`\varepsilon\gt0`$ |
| Smallest open case in Section 7 | `smallest_remaining_case`, `dimVar_smallest_case` | For $`1\le d\lt n`$, a graph that satisfies (1.1) and is not generically $`d`$-rigid has at least 18 vertices, and if it has 18, then $`d=8`$ and its minimum degree is 12. For $`n=18`$, $`k=9`$, $`D=5`$ and $`X_\rho\ne\emptyset`$, the inequality $`\dim X_\rho\le c(\rho)`$ holds except possibly for $`\rho\in\{6,8,10,12\}`$, where the bound is $`c(\rho)+1`$ |

## Differences from the written proof

- Tangent vectors of $`X_\rho`$ are replaced by derivations of the field that the coordinates of a generic point generate. This gives (4.1) without analytic curves. The same method gives Lemma 7, so varieties of isotropic subspaces are not needed. The count in Lemma 8 uses transcendence degrees instead of fibres of a projection.
- In Lemma 11 a point where the function is almost minimal is compared with its neighbours along each coordinate. The proof uses the Cauchy–Binet formula and a greedy basis in place of Edmonds' theorem on the base polytope.
- The inequality (4.5) between rank and trace is proved as a form of Bessel's inequality.
- In Step 5 the bound is derived for every positive $`\varepsilon`$, and the limit is taken at the end.

## Not covered

The case (1.2) of the conjecture of Krivelevich, Lew and Michaeli and the case $`n=4D-2`$, $`D\ge5`$ of the conjecture of Haslegrave, Michaeli and Nixon stay open. The comparisons with the literature in Section 7 are not formalized, and neither is the finite check in [check_rigidity.py](check_rigidity.py).
