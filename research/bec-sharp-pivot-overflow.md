# Sharp pivot overflow and additive slack for BEC

**Status.** Written structural theorem and packing corollary. Direct self-audit only; no independent mathematical review, Lean verification, priority claim, or resolution of unrestricted BEC.

Let $`0\le\rho\lt1`$ be fixed and set $`r(\rho)=\lfloor\rho/(1-\rho)\rfloor`$. For sufficiently large $`A`$, any graph of maximum degree at most $`A-1`$ with at most $`\rho A`$ missing unordered pairs in every open neighborhood admits a partition into parts of size at most $`A+r(\rho)`$ and arbitrarily small fixed fractional exterior degree (choose that fraction first, then the lower threshold on $`A`$). For every integer $`t\ge1`$, at the boundary $`\rho=t/(t+1)`$ the overflow $`t`$ cannot in general be reduced, even with an arbitrarily large cap. The obstruction is to the recognition conclusion, not a nonpacking example.

At the same boundary, a largest-possible pivot piece of order $`A+t`$ is rigid: up to finitely many exceptional vertices, its complement is the incidence pattern of $`t+1`$ hubs with the remaining vertices missing just one of those hubs in the complement. Equivalently, in the original graph the nonhub vertices are a clique, divided nearly equally among the hubs, and each nonhub sees exactly its designated hub. When $`t=1`$ there is one other possibility: the complement is a perfect matching, or a matching together with one three-vertex path. Hub-hub edges are not prescribed by the fan description.

## The overflow bound

Use [original-pivot recognition](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/PIVOT-RECOGNITION-NO-DEGREE-GAP.md) with fixed positive parameters chosen so that the exterior degree is below the requested small fraction. It already gives $`A+O(1)`$ for each extracted piece. Any extracted piece has $`O(A)`$ missing internal pairs (the core does, and only a fixed number of satellites were added), and each vertex has $`\Omega(A)`$ neighbors within its own piece. Residual groups can be taken to have size at most $`A`$. Consider an extracted piece $`W`$ of order $`A+t>A`$, where $`t=O(1)`$, and let $`J`$ be the induced complement on it. Thus $`\min d_J\ge t`$ and $`e(J)=O(A)`$.

Call a vertex typical if its $`J`$-degree is at most $`\sqrt A`$. There are only $`O(\sqrt A)`$ atypical vertices. Every atypical vertex $`y`$ has a typical neighbor $`z`$ in the original graph on $`W`$ by the fixed linear lower bound on internal degree. The missing pairs between $`y`$ and its nonneighbors in $`N(z)\cap W`$ lie in the open neighborhood of $`z`$. There are at most $`\rho A`$ of them, and only $`O(\sqrt A)`$ vertices of $`W`$ are outside $`N(z)`$. Therefore $`d_J(y)\le\rho A+O(\sqrt A)`$.

Let $`U`$ and $`V`$ count missing pairs between two typical vertices and between one typical and one atypical vertex, respectively. A typical-typical pair has at least $`A-O(\sqrt A)`$ common neighbors in the original graph on $`W`$. A typical-atypical pair with endpoint $`y`$ has at least $`A-d_J(y)-O(\sqrt A)`$ common neighbors. Count charges of each such pair to its common neighbors and ignore atypical-atypical pairs. Summing the uniform bound of $`\rho A`$ charges at any vertex gives
~~~math
A\bigl(U+(1-\rho)V\bigr)
+\sum_{y\ \mathrm{atypical}}d_T(y)\bigl(\rho A-d_J(y)\bigr)
\le \rho A(A+t)+O(A^{3/2}),
~~~
where $`d_T(y)`$ is its $`J`$-degree into the typical vertices. The sum is bounded below by $`-O(A^{3/2})`$ because every deficit $`\rho A-d_J(y)`$ is at least $`-O(\sqrt A)`$ and $`V=O(A)`$. Also $`2U+V\ge t(A-O(\sqrt A))`$ by the minimum complement degree at typical vertices. With $`\kappa=\min(1/2,1-\rho)`$, the first term is at least $`\kappa A(2U+V)`$. Thus $`\kappa t\le\rho+O(A^{-1/2})`$. If $`\rho\lt1/2`$ this excludes all $`t\ge1`$ at sufficiently large $`A`$. Otherwise it gives the integer bound $`t\le r(\rho)`$. All constants may depend on the fixed extraction parameters; no assertion uniform as $`\rho`$ approaches one is needed.

## Boundary rigidity

Now suppose $`\rho=t/(t+1)`$ and $`W`$ has order $`A+t`$. Then $`\kappa=1-\rho`$ and $`\kappa t=\rho`$. Write the first expression as $`\kappa A(2U+V)+(1-2\kappa)AU`$. The charge inequality and the nonnegative typical degree excess imply that:

- the sum of the excesses of typical $`J`$-degrees over $`t`$ is $`O(\sqrt A)`$;
- $`(1-2\kappa)U=O(\sqrt A)`$;
- $`\sum_y d_T(y)(\rho A-d_J(y))_+=O(A^{3/2})`$ over atypical vertices.

For the last assertion, the negative terms together have magnitude $`O(A^{3/2})`$ and all the other displayed excess terms are nonnegative up to the baseline $`O(A^{3/2})`$ error. Call an atypical vertex a hub if $`d_T(y)\ge\rho A/2`$. A nonhub atypical vertex has $`d_J(y)\le d_T(y)+O(\sqrt A)`$, so its positive deficit is at least $`\rho A/3`$ at large $`A`$; the total $`d_T`$ into these vertices is $`O(\sqrt A)`$. Each hub has $`d_T(y)=\rho A+O(\sqrt A)`$ by the weighted deficit estimate and the bound on atypical count. There are at most a fixed number of hubs since $`V=O(A)`$.

For $`t\ge2`$, $`1-2\kappa>0`$, so $`U=O(\sqrt A)`$ and $`V=tA+O(\sqrt A)`$. It follows that there are exactly $`t+1`$ hubs. All but $`O(\sqrt A)`$ typical vertices have complement degree exactly $`t`$ and have all their complement neighbors among these hubs: exclude endpoints of the $`O(\sqrt A)`$ typical-typical missing pairs and the $`O(\sqrt A)`$ incidences with atypical nonhubs. Each hub has complement nonneighbors among $`\frac{1}{t+1}A+O(\sqrt A)`$ typical vertices, so at least one of those vertices has exactly the stated degree-$`t`$ pattern.

For $`t=1`$, the same estimates give $`2U+V=A+O(\sqrt A)`$ and each hub supports $`A/2+O(\sqrt A)`$ incidences. Thus there are zero, one, or two hubs. If there is just one, then $`U=A/4+O(\sqrt A)`$ and $`V=A/2+O(\sqrt A)`$. There is a typical-typical edge whose endpoints both have complement degree one: the atypical vertices are not endpoints of these edges, and the $`O(\sqrt A)`$ typical vertices of degree above one account for only $`O(\sqrt A)`$ incident edges, using the total excess bound. At a degree-one endpoint of such an isolated complement edge, the original neighborhood in $`W`$ contains all but its endpoints and hence has $`e(J)-1\ge U+V-1`$ missing pairs. This contradicts the budget $`A/2`$. If there are zero hubs, $`V=O(\sqrt A)`$ and a degree-one edge exists by the same counting. Now $`e(J)-1\le A/2`$ implies total degree excess over one at most one on the $`A+1`$ vertices. Therefore $`J`$ is exactly a perfect matching if $`A+1`$ is even, or a disjoint matching and a three-vertex path if $`A+1`$ is odd. With two hubs, $`U=O(\sqrt A)`$, so the degree-one counterpart of the good-vertex argument for $`t\ge2`$ applies to both hubs.

It remains to sharpen $`O(\sqrt A)`$ exceptional vertices in the hub case to $`O(1)`$. Denote by $`U'`$ the number of complement edges having neither endpoint a hub and by $`V'`$ the number having exactly one hub endpoint. For each of the $`t+1`$ hubs $`y`$, choose a good typical vertex of complement degree $`t`$ whose only original hub neighbor is $`y`$, as proved above. Its original neighborhood in $`W`$ contains all other nonhubs and $`y`$. The missing pairs there include every one of the $`U'`$ edges and every complement edge from $`y`$ to a nonhub (the chosen vertex is incident to none of them). Consequently $`U'+d_{\mathrm{nonhub}}(y)\le\rho A`$ for every hub. Summing and using minimum degree $`t`$ on the $`A-1`$ nonhubs gives
~~~math
(t+1)U'+V'\le tA,\qquad 2U'+V'\ge t(A-1).
~~~
For $`t\ge2`$ this gives $`U'\le\lfloor t/(t-1)\rfloor`$ and total nonhub degree excess over $`t`$ at most $`t`$. For $`t=1`$ the excess is at most one, and there cannot be a nonhub complement edge with both endpoints of degree one: it would again imply $`e(J)-1\le A/2`$, but the two hubs give $`V'=A+O(\sqrt A)`$. So in this case all nonhub edges meet the at most one exceptional vertex of degree two, and $`U'\le2`$. In either case remove endpoints of those finitely many edges and nonhubs of degree other than $`t`$. The remaining nonhubs induce a clique in the original graph and see exactly one hub. Since $`V'=tA+O(1)`$ and each hub has at most $`\rho A`$ nonhub complement neighbors by the pointwise inequality, each of the $`t+1`$ groups has order $`A/(t+1)+O(1)`$.

## Sharp recognition obstruction

Take $`t+1`$ centers forming a clique, and $`(t+1)m`$ leaves forming a clique, partitioned into $`t+1`$ groups of size $`m`$. Join each leaf to exactly its group center. For $`A=(t+1)m+1`$ the order is $`A+t`$; leaf degree is $`A-1`$ and center degree $`m+t\le A-1`$. For a leaf, its neighborhood has exactly $`tm`$ missing pairs between its center and the other groups. For a center, its group leaves and the $`t`$ other centers give exactly $`tm`$ missing pairs. Thus the neighborhood defect is $`\rho(A-1)`$ at $`\rho=t/(t+1)`$.

Any partition with exterior degree at most $`\varepsilon A`$ for fixed $`\varepsilon\lt 1/(t+1)`$ puts the entire leaf clique in one part for large $`A`$: if it is split, some nonempty part contains at most half the leaves, whose other half gives exterior degree exceeding $`\varepsilon A`$. Every center must also be in that part since it has $`m>\varepsilon A`$ neighbors there. Thus some part has size $`A+t`$. This also shows sharpness throughout the interval with $`r(\rho)=t`$, by using the construction at its lower boundary. No claim of graph nonpacking follows from the failure of a smaller-cap partition.

## Packing consequence

Suppose both input graphs have fixed linear neighborhood-defect envelopes $`C_H A,C_F B`$ and degree caps $`A-1,B-1`$. For all sufficiently large caps there is a constant $`K=K(C_H,C_F)`$ such that they pack whenever
~~~math
n\ge AB-1+K\min(A,B).
~~~
Use original-pivot recognition on whichever side incurs an additive penalty proportional to the smaller cap: it gives a bounded increase in its cap and the sparse interface required by the [asymmetric exact theorem](https://github.com/1337isnot1337/solved-conjectures/blob/efdb666130a9e593f4b13de092360655b8bfd2a2/research/bec-underfilled-target-prescribed-quotas.md). Fix the sparse-interface threshold first using that theorem for the other graph. If both defect coefficients are less than one, the explicit sufficient condition is
~~~math
n\ge AB-1+\min\bigl(r(C_H)B,\ r(C_F)A\bigr).
~~~
Indeed, if using the first term, invoke the asymmetric theorem with source cap $`A+r(C_H)`$ and the original target cap $`B`$. The actual source maximum degree still meets the enlarged bound. The other direction is symmetric. If only one coefficient is less than one, that direction still gives its corresponding explicit sufficient condition. This improves the order requirement for this structured class but says nothing about sharpness of the additive term for packing.

Attribution and audit: obstruction and rigidity concern the existing [original-pivot extraction](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/PIVOT-RECOGNITION-NO-DEGREE-GAP.md) and refine its [half-cap specialization](https://github.com/1337isnot1337/solved-conjectures/blob/51fde7786e25f21600aa4da57a4ba87f8af4d190/results/bec-matched-triangle-factors/HALF-CAP-NEIGHBORHOOD-DEFECT.md). In the matching case the parity restriction comes from $`2e(J)-(A+1)\in\{0,1\}`$; the fan inequalities only use a good leaf in each hub group, not uniform missing-degree control. The conjecture is due to [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8) and Catlin. [Kim–Liu v1](https://arxiv.org/html/2612.10346v1) proves the unrestricted asymptotic result and bounded-smaller-cap exact result; [Kun's large-order announcement](https://www.math.princeton.edu/events/proof-bollobas-catlin-eldridge-conjecture-2009-12-10t193012) remains a caveat without a verified written proof. No priority claim is made.
