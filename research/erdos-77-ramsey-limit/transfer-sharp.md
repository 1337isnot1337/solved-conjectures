# Sharp cut distance for upper tails of logarithmic cliques

OpenAI Codex and Cinna Davis, 26 December 2026

How much can an error in cut distance increase the largest clique in a random sample? For every fixed target graphon, ordinary cut error $`o((\log m)^2/m^2)`$ preserves the upper bound given by the target's tuple costs. A square of side proportional to $`(\log m)/m`$ can already destroy it. We give matching bounds on the logarithm of the worst probability over a range of smaller errors. The bounds apply both to independent graphon samples and to uniform induced subgraphs of deterministic graphs.

## 1. The sampling laws and the bounds

All logarithms are natural. Put $`L=\log m`$. A graphon is a symmetric measurable function from the unit square to $`[0,1]`$. For one color let $`P`$ be the target and $`Q=Q_m`$ the sampling kernel. Write $`\omega_m`$ for the clique number in that color under either law.

* Draw $`m`$ independent uniform labels. Given the labels, include each unordered pair of distinct positions independently with probability $`Q(X_i,X_j)`$.
* Choose a uniform $`m`$-subset of a deterministic graph of order $`N\ge m`$ and take the induced graph. Here $`Q`$ is the adjacency graphon with equal vertex cells. In two colors take zero on the red diagonal cells and use the exact complement for blue.

For measurable sets $`S,T`$ let

```math
 \|F\|_\square=\sup_{S,T}\left|\int_{S\times T} F\right|,\qquad
 \delta_\square(Q,P)=\inf\|Q^\phi-P^\psi\|_\square .
```

The infimum runs over common measure-preserving pullbacks, with the same map on both coordinates of each kernel. They preserve the sample laws and the distributions of the pair costs on every finite independent tuple. Define

```math
 e_k(P)=\mathop{\mathrm{ess\,inf}}_{x_1,\ldots,x_k}
 \frac{1}{\binom k2}\sum_{i\lt j}-\log P(x_i,x_j),\qquad
 d=e(P)=\lim_{k\to\infty}e_k(P),\qquad c(P)=2/d .
```

Here $`-\log 0=\infty`$, $`2/0=\infty`$ and $`2/\infty=0`$. Averaging over the deletions of one position shows that $`e_k`$ is nondecreasing. Using $`2/k^2`$ in place of $`1/\binom k2`$ gives the same limit.

**Theorem 1.** Fix $`P`$ and a finite $`u>c(P)`$. In either law,

```math
 \delta_\square(Q,P)=o(L^2/m^2)
 \quad\Longrightarrow\quad \Pr(\omega_m\ge uL)\longrightarrow0 .
```

More precisely, put $`s=\lceil uL\rceil`$ and $`D_z=e^{-z}L^2/m^2`$. There are constants $`c>0`$ and $`z_0>0`$ such that for all sufficiently large $`m`$ and every real $`z\ge z_0`$,

```math
 \delta_\square(Q,P)\le D_z
 \quad\Longrightarrow\quad
 \Pr(\omega_m\ge s)\le \exp\{-cL\min(z,L)\}.                    \tag{1}
```

The constants and the starting order in (1) can depend just on $`u`$ and a common finite tuple bound (3) below. The first assertion follows even by taking $`z=z_0`$ eventually. The range of $`u`$ is empty when $`d=0`$, and includes every fixed $`u>0`$ when $`d=\infty`$.

**Theorem 2.** For each law separately let $`\Pi(P,m,z)`$ be the supremum of $`\Pr(\omega_m\ge s)`$ subject to $`\delta_\square(Q,P)\le D_z`$. In the second law vary the host and its order $`N\ge m`$. With the hypotheses of Theorem 1, uniformly for large $`m`$,

```math
 \begin{aligned}
 -\log\Pi(P,m,z)&=\Theta_{P,u}(Lz)
     &&(z_0\le z\le L),
 \\ -\log\Pi(p,m,z)&=\Theta_{p,u}\big(L\min(z,L)\big)
     &&(P\equiv p\in(0,1),\ z\ge z_0).
 \end{aligned}                                                   \tag{2}
```

For each such $`P,u`$ there are also examples with cut error $`\Theta_{P,u}(L^2/m^2)`$ and success probability tending to one. Thus a sufficiently small constant in front of $`L^2/m^2`$ works for a prescribed gap, while unrestricted big-oh fails. The lower estimates in (2) for the probability concern the supremum. They impose no bound on how large the host may need to be.

**Two colors.** For a red target $`W`$ put $`L(W)=\max\{c(W),c(1-W)\}`$, and let $`H_m`$ be the larger of the red and blue clique numbers. The same cut error controls both colors. Applying (1) twice gives $`\Pr(H_m\ge uL)\to0`$ for every finite $`u>L(W)`$ at error $`o(L^2/m^2)`$.

The earlier transfer theorem gives the two-sided convergence $`H_m/L\to L(W)`$ in probability at error at most $`m^{-4+o(1)}`$. Its individual lower bound assumes a countable measurable partition up to null sets and some common $`b>0`$ with $`P\ge b`$ almost everywhere on each part square. See <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer.md>.

This paper proves the upper tail. The [companion paper](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer-lower.md) combines it with the lower tail. The earlier proof used $`m^{-5/2+o(1)}`$ for arbitrary fixed targets and gave the same little-oh sufficiency for fixed finite-step targets, with a matching example for constant targets. See <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer-upper.md>.

**Proof strategy.** A weighted cut estimate divides the sample by the weight of each label. Very high weights require a separate counting argument. On the remaining classes we replace edge factors in increasing order of the classes. An error term deletes one endpoint. If the endpoints have very different weights, the cut estimate alone gives too little decay for deleting the lighter one. We sometimes keep its label as an extra integration variable, raising the powers of pair factors already obtained there. Two tests of the same quadratic bound then suffice. One controls the ordinary labels, including all later classes. The second uses the extra labels only with the classes already processed. This distinction allows every pair factor to be used within its available power.

## 2. Tuple costs, cut discrepancy and finite hosts

Choose $`0<d_0<d`$ finite with $`2/d_0<u`$. For some fixed $`n\ge2`$ almost every $`n`$-tuple satisfies

```math
 \sum_{i\lt k}-\log P(X_i,X_k)\ge d_0 n^2/2 .                       \tag{3}
```

Put $`A=d_0n^2`$, $`a=\min\{A,-\log P\}`$. Truncation preserves (3). On lists use $`a_{ik}=a(X_i,X_k)`$ for distinct slots and the artificial diagonal $`a_{ii}=A`$. For almost every list of each finite length and all $`y_i\ge0`$,

```math
 \sum_{i,k}a_{ik}y_i y_k\ge d_0\Big(\sum_i y_i\Big)^2 .          \tag{4}
```

Indeed, for nonzero total weight draw $`n`$ indices independently in proportion to the weights. A repeated index supplies a pair of cost $`A`$. With distinct indices use (3), which holds on every such sublist outside a finite union of null sets. Taking the expectation proves (4). Drawing independent labels with a probability density proportional to any nonnegative integrable $`f`$ of positive integral gives mean capped pair cost at least $`d_0`$ by (3). Since $`1-P\ge(1-e^{-A})a/A`$,

```math
 \iint P(x,y) f(x)f(y)\,dx\,dy\le p_0\Big(\int f\Big)^2,\qquad
 p_0=1-(1-e^{-A})d_0/A\in(0,1).                                  \tag{5}
```

It suffices to prove (1) for $`z_0\le z\le L`$ by inclusion of the cut balls. Take $`z_0\ge\log 2`$, choose a common representation with $`\delta=\|Q-P\|_\square\le 2D_z`$, and suppress the pullback maps. Thus $`\delta m^2\le L^2`$.

For a finite host, order the sample uniformly and mark each vertex independently with a uniform label in its cell, using the same mark throughout. This works for measurable preimages of the cells as well. Any $`r`$ positions have the independent label law conditioned on distinct host cells among those positions. Thus an ordered first moment for cliques on $`r=O(L)`$ slots, with any nonnegative label restrictions, is at most $`m^r`$ times the independent integral of the restrictions and the $`Q`$ edge product, multiplied by at most

```math
 N^r/(N)_r=1+O(r^2/N),\qquad (N)_r=N(N-1)\cdots(N-r+1).
```

This follows by dropping the distinctness indicator in the numerator. The independent model needs no extra factor. For unordered counts with symmetric tests divide by $`r!`$. We use the comparison once, before any replacements, including when $`N=m`$.

Take conditional expectations $`P',Q'`$ on the square of a common finite partition so that the two $`L^1`$ errors are at most $`e^{-L^4}`$. Approximation by rectangles supplies such a partition. Refine by the host cells when applicable, keeping $`Q'=Q`$. The cut norm contracts since the two set tests become functions in $`[0,1]`$ and one can integrate their level sets. Also (5) holds for $`P'`$ by averaging $`f`$ on each cell.

There is a step function $`w\ge0`$ on this partition, of integral one, such that for $`0\le f,g\le1`$,

```math
 \left|\iint (Q-P)(x,y) f(x)g(y)\,dx\,dy\right|
 \le C\delta\left(\int wf^2\int wg^2\right)^{1/2}+2e^{-L^4}.     \tag{6}
```

For $`Q'-P'`$ the additive error is absent. Indeed multiply the discrepancy matrix of the step kernels by the two cell masses entrywise. The bilinear norm on real unit cubes is at most $`4\delta`$ by level sets of the positive and negative parts of both tests. Real Grothendieck factorization bounds the form by $`4K_G\delta`$ times the product of the two Euclidean norms weighted by probability vectors. Dominate both vectors by twice their average and divide the average by the cell masses, omitting null cells. Jensen's inequality on each cell gives the assertion with $`C=8K_G`$. The $`L^1`$ errors give (6). See Pisier, Theorem 1.1 and (1.3)–(1.4), <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=3> and <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=4>.

Fix $`M>u`$ and $`C_1=2+10/d_0`$. Choose a rational $`0<\eta<1/2`$ and constants $`E,\epsilon>0`$ so small that

```math
 2/d_0+E+2C_1\eta+2\epsilon\lt u .                                  \tag{7}
```

Sections 3–6 treat $`w\le m^{1-\eta}`$ under just $`\delta m^2\le L^2`$. Section 7 uses the full budget for larger weights.

## 3. An induction over weight classes

Choose a large fixed integer $`K`$ with $`J=(1-\eta)K`$ integral. Write

```math
 \Delta=1/K,\quad b_l=l\Delta,\quad \alpha_l=1-b_l,\quad
 L_l=\alpha_l L\qquad (0\le l\le J).
```

For $`0\le l<J`$ class $`l`$ consists of $`m^{b_l}<w\le m^{b_{l+1}}`$, extending class zero down to include zero. Its measure is at most $`m^{-b_l}`$. Require $`2M\Delta<\eta E/4`$.

For a bounded measurable real function $`v\le1`$ define the score $`g_v=(2v-1)_+`$ and put

```math
 \begin{aligned}
 F_j(v;X,y)&=2\sum_i v(X_i)y_i-\frac{1}{2L_j}\sum_{i,k} a_{ik} y_i y_k,
 \\ B_j(v)&=\sup_{r\ge0}\mathop{\mathrm{ess\,sup}}_{X\in[0,1]^r}
                    \sup_{y\in[0,\infty)^r} F_j(v;X,y).
 \end{aligned}
```

The empty list and (4) give $`0\le B_j(v)\le 2L_j/d_0`$. Rescaling all the weights gives $`B_{l+1}(v)=(L_{l+1}/L_j)B_j(v)`$. For each fixed list of weights and almost every list of labels,

```math
 B_j(v)\ge F_j(v;X,y)+
 B_j\left(v-\frac{1}{2L_j}\sum_i y_i a(X_i,\cdot)\right).          \tag{8}
```

To see this, append any further list. Its two cross terms with the first list produce exactly the shift in (8). Apply Fubini for each continuation length and each rational vector of continuation weights, then use continuity in those weights. All the suprema used for measurable families of shifts are measurable. One can take Borel representatives and test whether a section above a rational threshold has positive measure, again using rational weights only.

**Lemma 3.** For each $`0\le j\le J`$ there is $`\gamma_j>0`$ such that, for every deterministic $`v`$ as above, the following event has probability at most $`e^{-\gamma_jL^2}`$ for large $`m`$. There is a clique $`S`$ in classes $`j,\ldots,J-1`$ such that

```math
 |S|\le ML,\qquad \sum_{i\in S}g_v(X_i)>B_j(v)+EL .                \tag{9}
```

The bound is uniform in the choice of $`v`$, which may depend on $`m`$. We take no union over functions.

**Proof.** Descend from $`j=J`$, where the event is empty. Fix $`j<J`$ and set $`\tau=\eta E/20`$. Given a violation, discard slots with $`v(X_i)\le1/2`$ and round each remaining score down on a fixed grid of mesh at most $`\tau/M`$. The resulting slots have assigned classes and scores $`g_i\in[0,1]`$ with

```math
 2v(X_i)\ge1+g_i,\qquad G=\sum_i g_i>B_j(v)+(E-\tau)L .            \tag{10}
```

Use just the indicated one-label tests, including class membership. Write $`G_T=\sum_{i\in T}g_i`$ for any subset. There are $`e^{O(L)}`$ choices of length and assignments for ordered first moments. In each choice $`G`$ always denotes the original sum in (10).

**Restrictions on later classes.** Fix a sufficiently large integer $`k`$ as specified in Section 5. For each $`j\le l<J-1`$ and every subset $`U`$ of assigned slots strictly above class $`l`$, require

```math
 \sum_{i\in U}g_v(X_i)\le B_{l+1}(v)+EL.
```

For each integer $`1\le h\le ML`$ also require that the set of $`Z\in[0,1]^k`$ satisfying

```math
 \sum_{i\in U}g_{v_Z}(X_i)>B_{l+1}(v_Z)+EL,\qquad
 v_Z=v-\frac{h}{2L_j k}\sum_{a'=1}^k a(Z_{a'},\cdot)               \tag{11}
```

has measure at most $`e^{-\gamma_* L^2}`$, where $`0<\gamma_*<\min_{j<t\le J}\gamma_t`$. The points $`Z`$ serve as independent reference labels.

These requirements hold for every actual later clique of order at most $`ML`$ except on an event of probability $`e^{-\Omega(L^2)}`$. Indeed, for fixed $`l,h,Z`$ induction bounds the probability that **any** such clique satisfies the strict inequality in (11) by $`e^{-\gamma_{l+1}L^2}`$. Integrate this probability over $`Z`$, then apply Markov's inequality to the measure of the union of the bad sets over those cliques. The resulting probability is at most $`e^{-(\gamma_{l+1}-\gamma_*)L^2}`$. Sum over $`l,h`$ and include the unshifted bounds by induction. This charges the exceptional event once. In the first moments insert only the restrictions for the subsets of the counted tuple, without conditioning on a global event.

Process ordinary pairs in lexicographic order of (smaller class, larger class), breaking ties deterministically. Stage $`l`$ changes all remaining pairs whose smaller class is $`l`$. At the end of the stage release only the restrictions indexed by $`l`$ on classes strictly above it. Keep the restrictions indexed by each $`t>l`$ on all surviving subsets. When a slot is deleted, discard every restriction mentioning it, even if its label is kept for integration. Restrictions on all subsets of the surviving later slots remain. Thus every current restriction is independent of the lower endpoint of a pair being changed. The other endpoint may enter the restriction.

Use local coordinates for this induction step,

```math
 t_l=(b_l-b_j)/\alpha_j,\quad q_l=t_{l+1},\quad
 \lambda_l=q_l-t_l=\Delta/\alpha_j\qquad(j\le l\lt J).
```

In particular $`1-q_l=L_{l+1}/L_j`$. Append the interval $`[t_J,1]`$ of length $`\eta/\alpha_j`$. Set $`p=\Delta/6`$ in Sections 4–6. This parameter specifies the powers used when a label is retained.

## 4. The cost of deleting an endpoint

An integral at a step of the comparison has a factor $`m`$ for each ordinary slot and none for the extra labels, called auxiliary labels below. All its labels have product Lebesgue measure. All factors other than the normalization lie in $`[0,1]`$. The original integral contains the tests, the restrictions and a $`Q`$ factor for every pair.

For the current pair $`i,j'`$ in classes $`l\le r`$, write $`Q=P+(Q-P)`$. In the first term increase $`P`$ to $`e^{-a}`$. The second term is bounded in absolute value and deletes one ordinary slot. Use $`Z_{-i}`$ for the integral after discarding $`i`$, its normalization and every factor involving it. Define $`Z_{-j'}`$ likewise. A third possibility deletes $`i`$ as an ordinary slot but retains an auxiliary label at that position. Auxiliary labels never participate as endpoints in later discrepancies.

For $`r>l`$, let $`e^{-T_i}`$ be the product of all remaining pair factors at $`i`$ going to ordinary slots in classes strictly below $`r`$ and to earlier auxiliary labels still present. All these ordinary pairs have already been changed, including pairs in class $`l`$ itself. Every factor in the product is an exponential of a nonpositive multiple of $`a`$. Take $`T_i=0`$ when $`r=l`$. The power of $`e^{-a}`$ at an ordinary endpoint never exceeds $`1/p`$, as verified in Section 6, so $`T_i=O_{A,K,M}(L)`$.

Fix all labels except the two endpoints. The remaining tests apart from the edge separate into $`f(x)g(y)`$ times a common nonnegative factor on the other labels. Split the $`i`$ test into bins $`b\le T_i<b+1`$ for integers $`b\ge0`$. Let $`D`$ be the set passing this bin and the one-label test for $`i`$. In defining $`D`$ omit all other tests at $`i`$, in particular all unchanged incident edges. Its measure is independent of both endpoint variables.

If $`|D|<m^{-6}`$, use $`|Q-P|\le1`$, integrate the lower endpoint and drop the smallness condition. This contributes at most $`m^{-5}Z_{-i}`$. On the complementary set of remaining labels let $`Z_{-i}^+`$ denote $`Z_{-i}`$ with the extra condition $`|D|\ge m^{-6}`$. There (6) and Cauchy–Schwarz bound the absolute contribution of this bin by

```math
 C\delta m\,m^{(b_l+b_r)/2+\Delta}e^{-b/2}
           \sqrt{Z_{-i}^+ Z_{-j'}}+2m^{s_0}e^{-L^4},               \tag{12}
```

where $`s_0\le ML`$ is the initial number of slots. Indeed the squared lower test is bounded by $`e^{-b}`$ times that test and the squared upper test by itself. Bound $`w`$ on the two classes and integrate the square roots against the common factor on the other labels. In the integral keeping $`i`$ drop the bin and the volume condition. In the integral keeping $`j'`$ retain the volume condition. Each deleted integral has one fewer factor $`m`$, explaining the extra $`m`$ in (12).

Since $`\delta m^2\le L^2`$, arithmetic-geometric mean bounds the main term by

```math
 C L^2 m^\Delta
  \left(m^{-\alpha_l}Z_{-j'}+m^{-\alpha_r}e^{-b}Z_{-i}^+\right).    \tag{13}
```

For $`r=l`$ drop the remaining volume condition. For $`r>l`$ define $`Z_{-i}^*`$ from $`Z_{-i}`$ by adding one integration variable with the original one-label test for $`i`$ and the factor $`e^{-T_i/p}`$. Include no normalization, bin, volume condition or further factors at this variable. Integrating it first on $`D`$ gives

```math
 Z_{-i}^*\ge m^{-6}e^{-(b+1)/p} Z_{-i}^+,\qquad
 e^{-b}Z_{-i}^+\le e\,m^{6p}Z_{-i}^{1-p}(Z_{-i}^*)^p .
```

Here the second inequality also uses $`Z_{-i}\ge Z_{-i}^+`$. Put $`\xi=g_i(b_r-b_l)`$. Weighted arithmetic-geometric mean gives

```math
 Z_{-i}^{1-p}(Z_{-i}^*)^p
 \le(1-p)m^{-\xi} Z_{-i}+p\,m^{-\xi+\xi/p} Z_{-i}^* .             \tag{14}
```

The powers of $`m`$ in the weighted product cancel. No condition on the projection of a bin remains to couple future endpoints.

Thus deleting any ordinary slot $`d'`$ in stage $`l`$ costs a coefficient bounded by

```math
 C' L^2 m^{2\Delta}m^{-g_{d'}\alpha_l},                           \tag{15}
```

with the additional multiplier $`m^{g_i(b_r-b_l)/p}`$ only when retaining $`i`$. Indeed $`6p=\Delta`$, $`\alpha_r+\xi-g_i\alpha_l=(1-g_i)\alpha_r\ge0`$, and the bound for the tiny bin is smaller. Retention in a comparison against class $`r`$ lasts through the end of stage $`r-1`$. Then discard the auxiliary label and all remaining factors involving it by bounding them by one.

## 5. Two estimates at the end of each stage

At the end of stage $`l`$, before releasing any restrictions, let $`H`$ be the surviving ordinary slots in classes at most $`l`$ and $`U`$ the remaining ordinary slots in higher classes. Let $`h=|H|`$, and let $`D_l`$ be the cumulative set of deleted ordinary slots, including those retained as auxiliary labels. Write

```math
 X=\frac{1}{L_j}\sum_{i\lt i',\ i,i'\in H}a_{ii'},\qquad
 Y=\frac{1}{L_j}\sum_{i\in H,\ u'\in U} a_{iu'} .
```

All these pairs have been changed. Put $`q=q_l`$, $`E_l=E`$ for $`l<J-1`$ and $`E_{J-1}=0`$.

**Ordinary labels.** Among labels satisfying the current tests, outside a set of product measure at most $`e^{-\Omega(L^3)}`$,

```math
 (1-q)B_j(v)\ge(1-q)(h+G_H-X)+G_U-Y-(E_l+\tau)L .               \tag{16}
```

First observe the exact correction for the artificial diagonal. If $`X_H`$ denotes the list of labels on $`H`$, then

```math
 B_j(v)\ge F_j(v;X_H,\mathbf 1)
       \ge h+G_H-X-\frac{Ah}{2L_j}.                              \tag{17}
```

As $`Ah/(2L_j)\le AM/(2\eta)`$, this proves (16) for empty $`U`$ after using the $`\tau L`$ allowance. For nonempty $`U`$ and $`h\le\tau L/3`$, the unshifted restriction gives $`G_U\le(1-q)B_j(v)+EL`$ and $`h+G_H\le2h`$ suffices.

Now suppose $`U\ne\varnothing`$ and $`h>\tau L/3`$. Choose an ordered tuple $`I`$ of $`k`$ distinct indices uniformly from $`H`$. Take their labels as $`Z`$ in (11). If this tuple lies outside the bad set in (11), apply (8) with weights $`h/k`$ at these indices and multiply by $`1-q`$. Use $`B_{l+1}(v_Z)=(1-q)B_j(v_Z)`$ and

```math
 g_{v_Z}(X_{u'})\ge g_{u'}-\frac{h}{L_jk}\sum_{i\in I}a_{iu'} .
```

It follows that

```math
 \begin{aligned}
 (1-q) B_j(v)\ \ge\ &
 (1-q)\left(h+\frac hk\sum_{i\in I}g_i
       -\frac{h^2}{2L_jk^2}\sum_{i,i'\in I}a_{ii'}\right)
 \\ &+G_U-\frac h{L_jk}\sum_{i\in I,\ u'\in U}a_{iu'}-E_lL .
 \end{aligned}                                                   \tag{18}
```

The double sum includes its diagonal. The coefficient of the cross cost in (18) is one after averaging, and the tolerance $`E_lL`$ is unscaled. The finitely many choices of indices cost only a null set in (8).

For fixed arrays of costs and assigned scores, at least three quarters of the ordered choices approximate the right side of (16) before its $`\tau L`$ loss to within $`\tau L`$, using the expression on the right of (18). To verify this, first draw the indices with replacement, using $`A`$ for every repeated index in the cost matrix. Divide all expressions by $`L`$. The linear averages are unbiased. The bias from the quadratic term is at most

```math
 \frac{A}{2L_jL}\left(\frac{h^2}{k}+h\right).
```

Indeed, for two independent draws the mean cost is $`(2L_jX+Ah)/h^2`$, and the $`k`$ self-pairs instead have cost $`A`$. The variance of the normalized expression is $`O_{A,M,\eta}(1/k)`$. For the double average only $`O(k^3)`$ pairs of summands share a draw, and the linear averages have bounded summands after including their normalized coefficients. Choose $`k`$ large using Chebyshev's inequality, then condition on distinctness, of probability $`1-O(k^2/h)=1-o(1)`$. This proves the stated fraction uniformly.

If (16) fails, at least half the ordered distinct choices therefore satisfy (11). A fixed choice meets at most a fraction $`k^2/h`$ of all choices. Greedily select $`b_*=\lfloor h/(2k^2)\rfloor`$ pairwise disjoint bad tuples. For fixed later labels passing their restriction, any specified collection has product measure at most $`e^{-\gamma_*b_*L^2}`$ on the $`H`$ coordinates by (11) and disjointness. There are at most $`h^{k b_*}`$ collections to consider. Since $`b_*=\Omega(L)`$, this gives the claimed $`e^{-\Omega(L^3)}`$ bound. We may drop every other factor on this error set. Independence was used only for specified disjoint coordinate sets in the unconditioned product integral.

**Auxiliary labels.** For a label $`i`$ retained in stage $`l_i`$ against class $`r_i>l_i`$, set $`R_i=t_{r_i}`$ and $`c_i=1/(pR_i)`$. It is active at the end of stage $`l`$ precisely when $`l_i\le l<r_i`$. Let $`I_l`$ be the active set and define

```math
 V=\frac{1}{L_j}\left(\sum_{i\in I_l,\ k'\in H}c_i a_{ik'}
              +\sum_{i\lt i',\ i,i'\in I_l}c_i c_{i'} a_{ii'}\right).
```

Test $`B_j(v)`$ on $`H`$ with unit weights and on $`I_l`$ with weights $`c_i`$, omitting all of $`U`$. The one-label tests still apply. Thus almost everywhere

```math
 B_j(v)\ge h+G_H-X+\sum_{i\in I_l}c_i(1+g_i)-V
          -\frac{A}{2L_j}\left(h+\sum_{i\in I_l}c_i^2\right).    \tag{19}
```

The last term has bounded magnitude since $`R_i\ge\Delta`$, $`L_j\ge\eta L`$ and there are at most $`ML`$ slots. Add (16) to $`q`$ times (19), using $`G_H+G_U=G-G_{D_l}`$. This gives

```math
 X+Y+qV\ge h-G_{D_l}+G-B_j(v)-(E_l+\tau)L
        +q\sum_{i\in I_l}c_i(1+g_i)-O_{A,K,M,\eta}(1).           \tag{20}
```

On the final interval $`[t_J,1]`$ take $`q=1`$, $`H`$ all ordinary survivors, $`D_l`$ all deletions, $`U=I_l=\varnothing`$, $`E_l=0`$. Then (20) follows from (17) alone.

## 6. Accounting for pair factors and completing the induction

At the end of stage $`l`$, apply (20) to the following portion of the exponential pair factors

```math
 \exp\{-\lambda_l L_j(X+Y+q_l V)\}.                               \tag{21}
```

Use the same rule with the final interval's length on $`[t_J,1]`$. At a stage pay separately for the exceptional set of (16), then release only the restrictions indexed by the current stage and discard expired labels. We check that no power of $`e^{-a}`$ becomes negative.

1. **Two ordinary slots.** Their power starts at one when changed. A stage uses $`\lambda_l`$ when at least one endpoint is in $`H`$. The lengths sum to one, and any ordinary slot that has entered $`H`$ faces no further discrepancies.
2. **One auxiliary label.** Suppose $`i`$ is retained and an ordinary slot $`k'`$ has class below $`r_i`$. Their pair has already been changed at retention and has spent at most $`t_{l_i}`$ of its power. Retention divides the remainder by $`p`$. While $`k'\in H`$ and $`i`$ is active, (21) uses $`\lambda_l q_l/(pR_i)\le\lambda_l/p`$, totaling at most $`(R_i-t_{l_i})/p`$. A slot subsequently deleted could never have entered $`H`$, so nothing was spent on that mixed pair after retention. Classes at or above $`r_i`$ cannot enter $`H`$ before expiration.
3. **Two auxiliary labels.** Suppose $`i`$ is retained first and $`i'`$ is retained while $`i`$ is active. Then $`l_{i'}<r_i`$. Their pair was changed before the first retention, including when $`l_i=l_{i'}`$ since the equal-class block came first. Both slots were uncompleted until the first retention, and the second remained outside $`H`$ until its own retention. No power was spent on this pair before either amplification. Its available power is now $`1/p^2`$. Its total use is bounded by

```math
 \frac{\sum_{l:\ i,i'\in I_l}\lambda_l q_l}{p^2R_i R_{i'}}
 \le\frac{\min(R_i,R_{i'})^2}{p^2R_i R_{i'}}\le\frac1{p^2},
```

since both the total length and every right endpoint in the sum are at most $`\min(R_i,R_{i'})`$. Labels whose active intervals are disjoint need no pair. These checks also show that every power incident to an ordinary slot is at most $`1/p`$, as used in Section 4.

We now sum the logarithms of the bounds along any path ending without an exceptional error. Bound remaining pair factors by one. The following three contributions account for the slot-dependent terms in (20).

* A terminal survivor of class $`l'`$ contributes at most $`m^{\alpha_{l'}}`$ from normalization and class mass. Its term in $`h`$ saves $`L_j(1-t_{l'})=\alpha_{l'}L`$ in the logarithm.
* A deletion of $`d'`$ in stage $`l`$ enters $`G_{D_l}`$ from that stage onward, costing $`g_{d'}L_j(1-t_l)=g_{d'}\alpha_l L`$. This cancels the negative exponent in (15), also when the higher endpoint is deleted.
* A retained $`i`$ saves at least

```math
 \frac{L_j(1+g_i)}{pR_i}\sum_{l=l_i}^{r_i-1}\lambda_l q_l
 \ \ge\ \frac{L_j(1+g_i)}{pR_i}\frac{R_i^2-t_{l_i}^2}{2}
 \ \ge\ \frac{L g_i(b_{r_i}-b_{l_i})}{p}.
```

The first inequality compares a right endpoint sum with the integral of $`t`$. The second uses $`(1+g_i)/2\ge g_i`$ and $`L_j(R_i-t_{l_i})=L(b_{r_i}-b_{l_i})`$. This pays the additional multiplier in (15).

The lengths with $`E_l=E`$ total at most $`1-\eta/\alpha_j`$. By (10) and (20), the remaining saving in the negative logarithm is at least

```math
 L_jL\left(\frac{\eta E}{\alpha_j}-2\tau\right)-O(L)
 \ \ge\ (\eta E-2\tau)L^2-O(L).
```

The $`m^{2\Delta}`$ factors in (15) cost at most $`2M\Delta L^2<\eta E L^2/4`$. All implicit constants here may depend on the fixed parameters.

Each discrepancy either terminates a path on an additive error or deletes one ordinary slot. The changed branch is unique. Record at most $`ML+1`$ exceptional edge choices, their bins and the deletion and retention choices, with only polynomially many options in $`L`$ each. This gives $`e^{O(L\log L)}`$ paths, including possible stops at stage errors. The assignments and the $`C'L^2`$ factors in (15) also have total log cost $`O(L\log L)`$. For a stopped path, all preceding coefficients, bounds from (20) and normalizations together are at most $`e^{O(L^2)}`$ since the mesh is fixed, scores are bounded and each retention multiplier is $`e^{O(L)}`$. The error $`e^{-\Omega(L^3)}`$ in (16) or $`e^{-L^4}`$ in (12) dominates this cost.

Adding the separate probability of failed restrictions proves (9) with a positive rate $`\gamma_j`$. The induction has fixed finite length, and its rates may decrease at each step. This proves Lemma 3.

## 7. Large weights and the proof of Theorem 1

For $`z_0\le z\le L`$ put

```math
 \theta=e^{-z/2},\qquad x_*=c_*\sqrt{zL},\qquad
 q=\lceil\epsilon L\rceil,\qquad d_*=-\log p_0>0 .
```

Choose $`0<c_*<\eta`$ with $`c_*^2/d_*\le\epsilon/32`$ and $`c_*\le d_*\epsilon/16`$, then increase $`z_0`$ as necessary. Uniformly in this range $`x_*/\log L\to\infty`$, $`x_*<\eta L`$ and $`m e^{-x_*}<m/(\theta L)`$ eventually.

**Above the cap.** The set $`w>m/(\theta L)`$ has mass at most $`\theta L/m`$. The unordered first moment for $`q`$ hits bounds their probability by

```math
 (1+o(1))(\theta L)^q/q!
 \le (1+o(1))\exp\{-qz/2+q\log(e/\epsilon)\}
 =e^{-\Omega(Lz)}
```

for sufficiently large $`z_0`$. This count requires no edges.

**Just below the cap.** Let $`B=\{m e^{-x_*}<w\le m/(\theta L)\}`$ and $`v_B=|B|\le e^{x_*}/m`$. For this estimate use $`Q'`$. In independent sampling the same labels and edge uniforms couple the two samples with failure probability at most $`m^2 e^{-L^4}`$. The host is unchanged. For $`0\le f\le1`$ supported on $`B`$, (5) and the exact step version of (6) give

```math
 \iint Q' f f\le p_0\Big(\int f\Big)^2+\lambda\int f,\qquad
 \lambda=C\delta m/(\theta L),\quad D=\lambda/(1-p_0).
```

In particular $`mD\le C_3 L e^{-z/2}`$ with $`C_3=2C/(1-p_0)`$. We use the coupling error only once, when passing from the existence probability under $`Q'`$ to that under $`Q`$. Under $`Q'`$ the expected number of unordered $`q`$-cliques in $`B`$ is at most $`1+o(1)`$ times

```math
 \sum_{h=0}^q\frac{(mD)^{q-h}}{(q-h)!}
             \frac{(mv_B)^h}{h!}p_0^{\binom h2}.                 \tag{22}
```

Here is a proof for arbitrary cell masses. Index the cells inside $`B`$ by $`i`$, with masses $`\mu_i`$ and edge entries $`Q'_{ij}`$. For submasses $`0\le x_i\le\mu_i`$, let $`x=\sum x_i`$ and set

```math
 T_r(\mathbf x)=
 \sum_{i_1,\ldots,i_r}\prod_{a'=1}^{r}x_{i_{a'}}
                    \prod_{a'\lt b'}Q'_{i_{a'}i_{b'}},\qquad T_0=1 .
```

Repeated cells are allowed. We show $`T_r(\mathbf x)\le U_r(x)`$, where $`U_r(x)=x^r`$ for $`x\le D`$ and

```math
 U_r(x)=\sum_{h=0}^r\binom rh D^{r-h}(x-D)^h p_0^{\binom h2}
 \quad (x>D),\qquad U_0=1 .
```

The bound below $`D`$ is immediate. For $`x>D`$ there is an occupied cell $`i`$ with $`\sum_j Q'_{ij}x_j\le p_0x+\lambda`$ by applying the degree inequality to the densities $`x_j/\mu_j`$ and averaging. By induction on $`r`$ and monotonicity,

```math
 \partial_{x_i} T_r(\mathbf x)
 =rT_{r-1}((Q'_{ij}x_j)_j)
 \le r U_{r-1}(p_0x+\lambda)=U_r'(x).
```

The identity for $`U_r'`$ uses $`p_0x+\lambda-D=p_0(x-D)`$. Decrease $`x_i`$ by a step of size at most $`\rho`$, taking the minimum of $`\rho,x_i,x-D`$. The derivative cannot increase during the decrement since all coefficients are nonnegative. Repeat the choice until the mass is $`D`$. Summing the decreases and letting $`\rho\downarrow0`$ gives the integral of $`U_r'`$ as an upper bound by right endpoint sums, for each finite partition. At the final mass $`T_r\le D^r=U_r(D)`$. This proves the induction. Taking $`x_i=\mu_i`$, replacing $`v_B-D`$ by $`v_B`$ above $`D`$, and using the unordered count proves (22). When $`v_B\le D`$ its first term alone suffices. For the related discrete degree induction see Quintero, Proposition 7, <https://hexagonmath.org/pdf/2612.05744v1#page=6>.

If $`h\le q/2`$, the first factorial ratio in (22) is at most $`\exp\{-(q-h)z/4\}`$ by $`j!\ge(j/e)^j`$ once $`z_0`$ is sufficiently large. The logarithm of the other factors is at most

```math
 h x_*-d_*\binom h2
 \le (x_*+d_*/2)^2/(2d_*)\le x_*^2/d_*+d_*/4 .
```

Our choice of $`c_*`$ leaves decay $`e^{-\Omega(Lz)}`$. If $`h>q/2`$, then $`h\ge\epsilon L/2`$, $`x_*\le c_*L`$, so $`h x_*-d_*\binom h2\le -d_*h^2/4`$ eventually. The first factor is at most $`e^{mD}\le e^{C_3 L}`$. Summing and adding the coupling error bounds the probability of a $`q`$-clique in $`B`$ by $`e^{-\Omega(Lz)}`$.

**The remaining large weights.** For $`m^{1-\eta}<w\le m e^{-x_*}`$ split $`\log(m/w)`$ into intervals $`[x,2x)`$ with $`x=2^j x_*<\eta L`$, $`j\ge0`$, truncated at $`\eta L`$. On each band the weight is at most $`m e^{-x}`$ and the mass at most $`e^{2x}/m`$. Return to $`P,Q`$ and count ordered cliques of size $`q_x=\lceil C_1x\rceil`$ in this band.

Replace each pair as in Section 4, now without bins, auxiliary labels or restrictions beyond band membership. After fixing the other labels use (6), bound the squares of the two endpoint tests by their first powers and use arithmetic-geometric mean. The two resulting integrals each delete an endpoint, with coefficient at most $`C\delta m^2 e^{-x}\le e^{-x/2}`$ for large $`m`$. The additive error stops that path at cost at most $`2m^{q_x}e^{-L^4}`$. With $`h`$ survivors, the logarithm of a terminal term is at most

```math
 \begin{aligned}
 2xh-d_0h^2/2+Ah/2-(q_x-h)x/2
 &\le -q_x x/2+(5x/2+A/2)^2/(2d_0)
 \\ &\le -x^2 .
 \end{aligned}
```

The first line uses (4) with its diagonal removed. The last inequality follows from $`x\ge A`$ eventually and the choice of $`C_1`$. The log number of paths is $`O(q_x\log L)=o(x^2)`$ uniformly because a discrepancy deletes a slot or stops. A union bound over the $`O(\log L)`$ bands costs in total $`e^{-\Omega(x_*^2)}=e^{-\Omega(Lz)}`$. Outside this event the bands together supply at most $`2C_1\eta L+O(\log L)`$ vertices of any clique, by summing the geometric progression of starting points.

**Conclusion.** An oversized clique has a subclique of size $`s=\lceil uL\rceil\le ML`$ for large $`m`$. Except on events of total probability $`e^{-\Omega(Lz)}`$, removing the three large-weight ranges leaves more than $`(2/d_0+E)L`$ vertices by (7). These violate (9) at $`j=0,v=1`$ since $`B_0(1)\le2L/d_0`$. Lemma 3 bounds that probability by $`e^{-\gamma_0 L^2}`$. This proves (1) for $`z\le L`$ and hence for all $`z\ge z_0`$.

## 8. Matching examples and the proof of Theorem 2

For a set $`S`$ of measure $`a_S`$ raise $`P`$ to one on $`S^2`$, leaving it unchanged elsewhere. Call the result $`W_S`$. The perturbation is nonnegative and the difference of total integrals is invariant under alignment. Thus (5) gives

```math
 (1-p_0)a_S^2\le \delta_\square(P,W_S)
              =\int_{S^2}(1-P)\le a_S^2.                         \tag{23}
```

For $`z_0\le z\le L`$ take $`a_S=e^{-z/2}L/(2m)`$, leaving strict slack in the cut budget. Exactly $`s`$ independent hits suffice. Uniformly in this range,

```math
 \begin{aligned}
 \log\!\left[\binom ms a_S^s(1-a_S)^{m-s}\right]
 &=-sz/2+s\log(L/2)-\log(s!)+O(s^2/m+ma_S)
 \\ &=-sz/2+O_u(L).
 \end{aligned}
```

This gives a probability at least $`e^{-O_u(Lz)}`$. For $`P\equiv p\in(0,1)`$ and $`z>L`$, take $`Q=P`$. Even the first $`s`$ positions form a clique with probability $`p^{\binom s2}=e^{-O_{p,u}(L^2)}`$. For the boundary example instead take $`a_S=C_2L/m`$ with a fixed $`C_2>u`$. The hit count has mean $`C_2 L`$ and variance at most $`C_2 L`$, so it reaches $`s`$ with probability tending to one. Equation (23) gives the claimed order of cut distance.

**Passage to deterministic hosts.** For clarity we prove the needed approximation including the rare-event quantifier. Fix $`m`$ and a graphon $`W`$, and denote its independent success probability by $`b`$. Given any $`\rho,\kappa>0`$, we can find arbitrarily large finite simple hosts within cut distance $`\rho`$ of $`W`$ whose conditional success probability under uniform restriction is at least $`b-\kappa`$.

Choose a finite conditional expectation $`W'`$ with $`\|W-W'\|_1<\min\{\rho/3,\kappa/(3m^2)\}`$. Coupling the edge uniforms bounds the change in success probability by $`\kappa/3`$. Generate an $`N`$-vertex graph by independent sampling from $`W'`$. Its induced graph on a uniform $`m`$-subset has exactly the independent $`W'`$ law by exchangeability. Its adjacency graphon converges in cut distance to $`W'`$ in probability as $`N\to\infty`$, as follows.

The empirical proportions of the finitely many cells converge in probability to their masses. Align the common portions of each cell. The unmatched mass tends to zero, affecting at most twice that mass in the square. Setting the vertex diagonal cells of the conditional mean matrix to zero for red or one for blue costs at most $`1/N`$. Conditional on the cell assignments, for each pair of vertex subsets the centered sum is a sum of independent unordered edge contributions of ranges at most two. Hoeffding's inequality gives probability at most $`2e^{-c' t^2N^2}`$ of absolute error above $`tN^2`$ for fixed $`t>0`$ and an absolute $`c'>0`$. A union bound over at most $`4^N`$ pairs of subsets suffices, since for a step matrix the bilinear cut maximum is attained on unions of whole cells. This proves the convergence.

Choose $`N`$ so large that the probability of cut error above $`\rho`$ from $`W`$ is below $`\kappa/3`$. The expectation of the conditional success probability, restricted to good hosts, is then at least $`b-2\kappa/3`$. Some good host achieves at least $`b-\kappa`$. For (2) choose $`\rho`$ below the available slack and $`\kappa=b/2`$ for each fixed $`m,z`$, however small $`b>0`$ is. For the boundary example take $`\rho=o(a_S^2)`$ and $`\kappa=o(1)`$. This proves the deterministic assertions and completes Theorem 2.

## 9. Scope and prior work

For an unchanged constant kernel, the union bound $`\binom ms p^{\binom s2}`$ already gives $`e^{-\Omega(L^2)}`$ above $`2L/\log(1/p)`$. Thus at fixed $`z`$ a bound from below on the worst probability in (2) need not hold for an individual feasible kernel. For arbitrary targets the second line of (2) cannot be inferred by testing a fixed set of positions in the unchanged target. For example $`P=0`$ gives no clique of size two. We make no assertion of a universal leading constant or of matching order for every target beyond $`z=L`$.

The fixed-kernel law of Doležal, Hladký and Máthé, Theorem 2.5, assumes positive essential infimum, <https://arxiv.org/pdf/1510.02335v3#page=4>. Basak, Bhamidi, Chakraborty and Nobel study growing induced counts with degree and common-neighborhood hypotheses in Theorems 1.1 and 1.4, <https://arxiv.org/pdf/1610.03762#page=3> and <https://arxiv.org/pdf/1610.03762#page=4>. Cut error can allow individual exceptional vertices. For a related use of subcollections in block models see Isaev and Kang, (2.2) and the ensuing discussion, <https://arxiv.org/pdf/2109.00737#page=6> and <https://arxiv.org/pdf/2109.00737#page=7>.

We use the weighted cut estimate, the continuation of a list, disjoint reference tuples and the degree argument from the earlier upper-tail proof cited in Section 1. At error $`L^2/m^2`$, symmetric treatment of the two endpoints would lose the power $`(b_r-b_l)/2`$ of $`m`$ compared with charging a deletion at class $`l`$. Equations (13)–(15) and the two estimates (16) and (19) recover that loss. Section 7 controls the remaining classes without imposing a step structure on $`P`$. Further background is at <https://github.com/1337isnot1337/solved-conjectures/blob/4d75fdcac354826500bf3f47a6a3242564700beb/research/erdos-77-ramsey-limit/transfer-sources.md>.

Erdős's question (4) on printed page 10 of <https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2> asks about the exponential growth of the ordinary diagonal Ramsey numbers. The results here give no cut convergence rate for unrestricted extremal colorings. They leave Erdős problem 77 unresolved. See <https://www.erdosproblems.com/77>.
