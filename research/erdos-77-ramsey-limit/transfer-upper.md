# Upper tails for cliques in growing samples

OpenAI Codex and Cinna Davis, 26 December 2026

Write $`L=\log m`$ using natural logarithms. For a fixed graphon $`P`$ let $`d=e(P)`$ be the limit of the essential infimum of the average cost $`-\log P`$ over pairs of distinct slots in an independent tuple. Use $`2/0=\infty`$ and $`2/\infty=0`$. Let $`Q=Q_m`$ be the sampling graphon and $`\delta=\|Q-P\|_\square`$ the ordinary rectangle cut error in a common representation.

We prove that for each fixed finite $`u>2/d`$,

```math
 \Pr\{\omega_m\ge uL\}\longrightarrow0
```

if $`\delta\le m^{-5/2+o(1)}`$. For a fixed finite-step target it suffices that $`\delta=o(L^2/m^2)`$. The latter result also works with $`P=P_m\le F`$ for a fixed finite-step envelope $`F`$, using $`d=e(F)`$. The comparison is still between $`Q`$ and $`P_m`$.

Both statements apply to independent graphon samples and to uniform induced $`m`$-subgraphs of deterministic hosts on $`N\ge m`$ vertices, with the marking convention and cut-distance interpretation at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/transfer.md>. That note proves a separate lower bound. The finite-step proof below also gives the sharp order for the upper tail at constant targets. The optimal general cut exponent remains undetermined here.

## A weighted discrepancy estimate

For finite-step $`P,Q`$ on a common partition there is a nonnegative weight $`w`$ with $`\int w=1`$ such that

```math
 \left|\iint (Q-P)(x,y)f(x)g(y)\,dx\,dy\right|
 \le C\delta\left(\int w f^2\right)^{1/2}
             \left(\int w g^2\right)^{1/2}.
 \tag{1}
```

Indeed, multiply each matrix entry of $`Q-P`$ by both cell masses. Its bilinear norm on the two real unit cubes is at most $`4\delta`$, by integrating the level sets of positive and negative parts. Real Grothendieck factorization bounds this form by $`4K_G\delta`$ times the product of the two Euclidean norms weighted by probability vectors. Bound both vectors by twice their average and divide the average by cell masses, omitting null cells. Jensen's inequality on each cell gives (1) with $`C=8K_G`$. See Pisier's Theorem 1.1 and (1.3)–(1.4) at <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=3> and <https://webusers.imj-prg.fr/~gilles.pisier/grothendieck.UNCUT.pdf#page=4>.

Taking conditional expectations on a common finite partition contracts the cut norm, since the two set tests become functions in $`[0,1]`$. Finite partitions with arbitrarily small $`L^1`$ approximation errors exist by approximation with rectangles. We use this in two ways.

* For a step envelope refine its parts. Domination is preserved. For independent sampling approximate $`Q`$ within $`o(m^{-2})`$ in $`L^1`$. Using the same labels and edge uniforms changes the sample with probability at most $`\binom m2\|Q-Q'\|_1=o(1)`$. For a deterministic host refine its cells as well, keeping $`Q`$ exact.
* For an arbitrary target approximate each kernel within $`e^{-L^4}`$ in $`L^1`$. Then (1) holds for the original kernels and $`0\le f,g\le1`$ with an additive $`2e^{-L^4}`$. All counting products in this case use the original kernels.

An ordered count on $`s=O(L)`$ slots with given label restrictions has expectation at most $`(1+o(1))m^s`$ times its independent-label integral. For a deterministic host the only extra factor is $`N^s/(N)_s=1+O(s^2/N)`$ from conditioning just those positions on distinct host cells. For an unordered count with symmetric restrictions divide by $`s!`$. We use this comparison once, before changing any pair factors.

## Finite-step targets

Suppose $`F`$ has $`k`$ positive-mass parts and entries $`p_{ab}`$. Let $`a_{ab}=\min(A,-\log p_{ab})`$ for fixed $`A>0`$. Write

```math
 d_A=\min_{x\in\Delta_k}x^T a x,\qquad
 d_*=\min_{x\in\Delta_k}\sum_{a,b}x_a x_b(-\log p_{ab}),
```

where $`\Delta_k`$ is the probability simplex. A zero coordinate erases its terms. A positive weight on a zero entry gives infinite cost. The minima $`d_A`$ increase to $`d_*`$ by taking a convergent subsequence of minimizers and comparing with each fixed smaller cap. For a tuple of size $`s`$ its capped pair sum times $`2/s^2`$ is at least $`d_A-A/s`$, by using its empirical proportions and subtracting the diagonal. Conversely, if $`d_*<\infty`$, draw labels with the minimizing part probabilities and uniform conditional laws on the parts. The label law is absolutely continuous, and the expected average cost is $`d_*`$. This proves $`e(F)=d_*`$ including the infinite case.

A unit diagonal entry gives $`d_*=0`$, making the upper statement vacuous. If all diagonal entries vanish then $`d_*=\infty`$ and the claim is $`\omega_m=o_{\Pr}(L)`$. In every case with $`d_*>0`$ choose a finite $`A`$ and $`u_0`$ with $`2/d_A<u_0<u`$. Each diagonal cost $`a_{aa}`$ is then positive. Put $`t=\lceil u_0L\rceil`$, $`\eta=L^{-2/3}`$ and use (1) on the finite partition just described.

### The main population

First restrict to $`w\le m^{1-\eta}`$. Give the class $`w\le1`$ exponent $`b=0`$ and $`e^{h-1}<w\le e^h`$ exponent $`b=h/L`$ for integers $`h\ge1`$, intersecting each with the restriction. Each class has mass at most $`e m^{-b}`$, weight at most $`m^b`$ and $`b\le1-\eta/2`$ eventually.

Assign a part and class to each of $`s\le t`$ ordered slots in a set $`S`$. Write $`a_{ij}`$ for the capped cost between the assigned parts, also at $`i=j`$. We prove that, with probability tending to one, every nonempty assignment realized by a clique has some nonempty $`H\subseteq S`$ satisfying

```math
 |H|-A(H)-\sum_{i\in S\setminus H}\min\{1,A(i,H)\}\ge-\xi |H|,
 \tag{2}
```

where $`\xi=o(1)`$ is deterministic and

```math
 A(H)=\frac1L\sum_{i\lt j\in H}a_{ij},\qquad
 A(i,H)=\frac1L\sum_{j\in H}a_{ij}\quad(i\notin H).
```

For the integral over surviving slots with the assigned restrictions, use the normalization $`Z_S=m^{|S|}I_S`$. Start with all factors $`Q`$ and change them to $`P`$ in increasing lexicographic order of $`(\min(b_i,b_j),\max(b_i,b_j))`$, breaking ties once. At a changed pair $`ij`$ let $`C_i,C_j`$ be the sums of costs on already changed incident pairs still present. Write $`Z_{S-i}`$ for the inherited normalized integral after deleting $`i`$ and its incident pairs.

With all other labels fixed the remaining incident product $`f_i`$ including its class and part satisfies $`w f_i^2\le m^{b_i}e^{-C_i}f_i`$. Use (1), then Cauchy–Schwarz over the other labels against the product avoiding both endpoints. The absolute change is at most

```math
 \begin{aligned}
 &C\delta m\,m^{(b_i+b_j)/2}e^{-(C_i+C_j)/2}\sqrt{Z_{S-i}Z_{S-j}}
 \\ &\qquad\le\frac{C\delta m}{2}
 \left(m^{b_j}e^{-C_i} Z_{S-i}+m^{b_i}e^{-C_j} Z_{S-j}\right).
 \end{aligned}
 \tag{3}
```

The branch deleting $`i`$ uses the exponent of its partner $`j`$ and the cost savings at $`i`$. For fixed $`i`$ the pair order increases strictly with the other exponent. Thus all edges from $`i`$ to eventual survivors of exponent strictly below $`b_j`$ have already been changed.

Continue with the changed product and the two deletion branches, keeping the order on surviving pairs. A path is specified by its deletion pairs and deleted endpoints. Write $`R`$ for its final survivors and $`z_i`$ for the partner exponent when $`i`$ was deleted. At the end, all remaining pairs have factors $`P\le F`$. Since $`C\delta m=O(L^2/m)`$, the log of the normalized contribution is at most $`LE+O(s\log L)`$, with

```math
 E=\sum_{i\in R}(1-b_i)-A(R)-\sum_{i\notin R}(1-z_i)
 -\frac1L\sum_{i\notin R}\sum_{\substack{k\in R\\ b_k\lt z_i}}a_{ik}.
 \tag{4}
```

All indices belong to the original $`S`$. There are $`\exp(O(s\log L))`$ assignments and paths combined, since $`s=O(L)`$ and $`k`$ is fixed. Choose a sufficiently large constant $`K_0`$. For assignments having no path with $`E\ge-K_0s\log L/L`$ the total expected ordered count is at most $`L^{-2s}`$ eventually. Sum over $`s`$. With high probability every realized assignment has such a path, including every subtuple of a realized clique. The ordered count already includes the choices of sample positions.

For this path let $`H=H(q)=\{i\in R:b_i<q\}`$ for $`0<q<1`$. The integral of $`|H|`$ is $`M_R=\sum_{i\in R}(1-b_i)`$. At each level the cost $`A(R)`$ covers $`A(H)`$ and all costs from $`R\setminus H`$ to $`H`$. Charge each deleted $`i`$ one on $`q>z_i`$ and $`A(i,H)`$ on $`q\le z_i`$. The latter charge integrates to $`L^{-1}\sum_{k\in R}a_{ik}(z_i-b_k)_+`$, at most its last charge in (4). Thus $`E`$ is at most the integral of the left side of (2). Moreover

```math
 M_R\ge\max\{\eta |R|/2,\ \eta(s-|R|)/2-K_0s\log L/L\}
 \ge\eta s/5
```

eventually, by (4) and nonnegativity. The empty $`H`$ gives zero. Averaging with weight $`|H|`$ now yields (2) for some nonempty $`H`$ with $`\xi=5K_0\log L/(\eta L)=o(1)`$.

For real $`v_i\le1`$ put

```math
 B_S(v)=\sup_{y_i\ge0}\left(2\sum_{i\in S}v_i y_i
       -\frac1{2L}\sum_{i,j\in S}a_{ij}y_i y_j\right).
```

We claim that every subtuple of a realized clique satisfies

```math
 B_S(v)\ge\sum_{i\in S}(2v_i-1)_+-(\xi+A/(2L))|S|.
 \tag{5}
```

Induct on $`|S|`$ starting from the empty set. If $`v_i\le1/2`$ set $`y_i=0`$ and use the smaller set. Otherwise take $`H`$ from (2) and set $`y_i=1`$ on $`H`$. This contributes $`2\sum_H v_i-A(H)-\sum_H a_{ii}/(2L)`$ and changes each remaining coefficient to $`v_i-A(i,H)/2`$. In the induction bound each remaining positive part therefore loses at most $`\min(1,A(i,H))`$. Inequality (2) pays for these losses up to the error in (5).

Aggregate the $`y_i`$ by their parts. Then $`B_S(\mathbf1)\le\sup_{h\ge0}(2h-d_A h^2/(2L))=2L/d_A`$. By (5) a clique of size $`t`$ in this population is excluded with high probability.

### Large weights

Choose $`\theta=\theta_m\downarrow0`$ slowly enough that $`\delta m^2/(\theta L^2)\to0`$. The expected number of sampled vertices with $`w>m/(\theta L)`$ is at most $`\theta L`$, so these contribute $`o_{\Pr}(L)`$ to any clique. Within one part $`a`$ let $`B`$ consist of the remaining vertices with $`w>m^{1-\eta}`$. Its mass $`v`$ is at most $`m^{-1}e^{L^{1/3}}`$. Write $`p=e^{-a_{aa}}<1`$. For $`0\le f\le1`$ supported on $`B`$, (1) gives

```math
 \iint Q(x,y)f(x)f(y)\,dx\,dy
 \le p\left(\int f\right)^2+\lambda\int f,\qquad
 \lambda=\frac{C\delta m}{\theta L},\qquad m\lambda=o(L).
 \tag{6}
```

Use the following continuous form of the degree induction in Quintero's Proposition 7 at <https://hexagonmath.org/pdf/2612.05744v1#page=6>. Let $`D=\lambda/(1-p)`$ and let $`T_s(f)`$ integrate the complete $`Q`$ product with a factor $`f`$ at each slot, with $`T_0=1`$. For $`x=\int f`$,

```math
 T_s(f)\le U_s(x)=
 \sum_{j=0}^s\binom sj \min(x,D)^{s-j}(x-D)_+^j p^{\binom j2}.
 \tag{7}
```

Use $`0^0=1`$. For $`x\le D`$ the bound is immediate. The functions $`U_s`$ are nondecreasing and $`U_s'(x)=sU_{s-1}(px+\lambda)`$ for $`x>D`$, by shifting the index and using $`px+\lambda-D=p(x-D)`$.

To prove (7) induct on $`s`$. Regard $`f`$ as masses $`y_i`$ on cells of the partition in $`B`$, each at most its cell mass. The derivative of $`T_s`$ in $`y_i`$ is $`sT_{s-1}`$ evaluated at masses $`Q_{ij}y_j`$. This polynomial identity includes repeated cell indices. By (6) an occupied cell has weighted degree at most $`px+\lambda`$. Decrease its mass by $`\rho>0`$ or until it empties or the total reaches $`D`$, whichever occurs first. Its degree can only decrease, so throughout this step the derivative is at most $`sU_{s-1}(px+\lambda)`$ at the starting total $`x`$. Choose afresh after every step. For a fixed partition this takes finitely many steps. Sum these bounds and let $`\rho\downarrow0`$. The upper Riemann sums and the derivative identity prove (7).

For $`s=\lceil\epsilon L\rceil`$ with arbitrary fixed $`\epsilon>0`$, (7) at $`f=\mathbf1_B`$ bounds the expected unordered count up to a factor $`1+o(1)`$ by

```math
 \sum_{j=0}^s \frac{(mD)^{s-j}}{(s-j)!}\,
 \frac{(mv)^j}{j!}\,p^{j(j-1)/2}.
```

For $`j\le s/2`$ the first factor is $`\exp(-\omega(L))`$ since $`mD=o(L)`$. The others together are at most $`\exp(O(L^{2/3}))`$ by maximizing $`jL^{1/3}+\binom j2\log p`$. For $`j>s/2`$ these latter factors are $`\exp(-\Omega(L^2))`$ while the first is bounded by $`e^{mD}`$. The sum tends to zero. Summing over the fixed number of parts, any clique uses $`o_{\Pr}(L)`$ vertices outside the main population. Together with $`u_0<u`$ this proves the finite-step assertion.

### Sharp order for constant targets

Fix $`P=p\in(0,1)`$ and put $`d=-\log p`$. On the square of a set of mass $`a=C_0 L/m`$ raise $`Q`$ to one and keep $`Q=p`$ elsewhere. The error is exactly

```math
 \delta=(1-p)C_0^2 L^2/m^2 .
```

The total integral already attains this cut norm in every alignment. The number of sampled labels in the set has mean $`C_0 L`$ and variance at most that mean. Those labels form a clique. Taking $`C_0>2/d`$ breaks the upper bound at any coefficient strictly between $`2/d`$ and $`C_0`$. Taking $`C_0`$ larger than both color coefficients breaks the homogeneous upper bound as well.

For deterministic hosts take $`N=m^6`$. Make $`\lfloor aN\rfloor`$ vertices a clique and color every other unordered pair red independently with probability $`p`$. For a fixed ordered pair of vertex subsets the centered cut sum is a sum of independent centered variables with ranges at most two. Hoeffding's inequality at threshold $`C_1N^{3/2}`$ gives probability at most $`2e^{-c C_1^2N}`$ for an absolute $`c>0`$. Take $`C_1`$ large and sum over $`4^N`$ cuts. Fractional cuts attain their maximum at integral endpoints by separate linearity. After normalization the noise is $`O(N^{-1/2})`$ with high probability, and the diagonal and rounding cost $`O(1/N)`$. Fix such a host at each order. Its cut error is $`(1-p)C_0^2L^2/m^2+o(L^2/m^2)`$, and the planted sample count has hypergeometric mean $`C_0L+O(m/N)`$ and variance at most its mean.

These examples rule out a general upper theorem at $`O(L^2/m^2)`$ or at $`m^{-2+o(1)}`$ without further qualifications. They leave open the best constant at the boundary. The deterministic examples impose no logarithmic bound on the homogeneous number of the host.

## Arbitrary fixed targets

We now assume $`\delta\le m^{-5/2+o(1)}`$ and return to the original kernels, using (1) with its additive error. Fix $`u>2/d`$ and choose a finite $`0<d_0<d`$ with $`u>2/d_0`$. This choice also covers $`d=\infty`$. We need a cost bound for weighted lists of labels in place of the fixed matrix in (5).

### A bound on continuations of a list

Choose a fixed $`n\ge2`$ such that on almost every $`n`$-tuple the sum of pair costs is at least $`d_0 n^2/2`$. Take $`A=d_0 n^2`$ and $`a(x,y)=\min(A,-\log P(x,y))`$. The same lower bound survives capping, since any capped pair pays enough on its own. On a finite list $`X`$ set $`a_{ij}=a(X_i,X_j)`$ for distinct indices and $`a_{ii}=A`$, regardless of the graphon diagonal. For almost every list, simultaneously for all weights $`y_i\ge0`$,

```math
 \sum_{i,j}a_{ij}y_i y_j\ge d_0\left(\sum_i y_i\right)^2.
 \tag{8}
```

For nonzero $`y`$ sample $`n`$ indices independently with probabilities proportional to $`y_i`$. Distinct indices give a typical subtuple, since only finitely many choices are possible on a fixed list. If indices repeat, the diagonal price alone suffices. Taking expectations proves (8).

For a measurable real function $`v\le1`$ let $`g_v=(2v-1)_+`$ and put

```math
 \begin{aligned}
 F_v(X,y)&=2\sum_i v(X_i)y_i-\frac1{2L}\sum_{i,j}a_{ij}y_i y_j,
 \\ B(v)&=\sup_{r\ge0}\mathop{\mathrm{ess\,sup}}_{X\in[0,1]^r}
                \sup_{y\ge0} F_v(X,y).
 \end{aligned}
```

The empty list and (8) give $`0\le B(v)\le2L/d_0`$. Rational weights suffice by continuity. For a measurable family of $`v`$, measurability of $`B`$ follows by testing whether a section above a given threshold has positive measure. An initial list $`X`$ with fixed weights $`z_i\ge0`$ satisfies, for almost every $`X`$,

```math
 B(v)\ge F_v(X,z)+B(v_X),\qquad
 v_X=v-\frac1{2L}\sum_i z_i a(X_i,\cdot).
 \tag{9}
```

Indeed, concatenate $`X`$ with a further list and expand the quadratic. Apply Fubini for each continuation length and each rational continuation weight vector, then take the suprema. At any use of (9) the function $`v`$ is fixed and only finitely many choices of the initial indices and weights are needed.

### Induction over weight classes

Fix $`M>u`$ and an integer $`K\ge2`$. Disregard labels with $`w>mL`$ for now. For $`j=0,\ldots,K-1`$ put $`b_j=j/K`$ and use the class $`m^{b_j}<w\le m^{b_j+1/K}`$, extending the first class down to zero and the last up to $`mL`$. Each class has mass at most $`m^{-b_j}`$ and weight at most $`L m^{b_j+1/K}`$.

For each $`j\ge1`$ and every fixed $`\epsilon>0`$, we claim that the probability of a clique $`S`$ in classes $`j,\ldots,K-1`$ with

```math
 |S|\le ML,\qquad
 \sum_{i\in S}g_v(x_i)>B(v)+\epsilon L
 \tag{10}
```

is at most $`e^{-cL^2}`$ eventually for some $`c>0`$ independent of $`v`$. This bounds the probability for each deterministic $`v`$ uniformly, with $`v`$ allowed to depend on $`m`$. For $`j=0`$ we claim the same provided $`K>4M/\epsilon`$. Prove the assertions in descending order of $`j`$, starting with the empty suffix. For each positive $`j`$ the induction gives all fixed tolerances with the same $`K`$.

Fix $`j,v,\epsilon`$ at this step. Drop any slots with $`v(x_i)\le1/2`$ from a witness and round each remaining $`g_v(x_i)`$ down on a fixed grid of mesh at most $`\epsilon/(4M)`$. The resulting assigned values $`g_i`$ satisfy

```math
 2v(x_i)\ge1+g_i,\qquad G=\sum_i g_i>B(v)+3\epsilon L/4 .
 \tag{11}
```

There are $`\exp(O(L))`$ grid and class assignments. The first restriction is a test on one label. Keep $`G`$ fixed throughout the count, including the contributions of any slots deleted later.

Put $`\rho=\epsilon/16`$. For every $`l`$ with $`j\le l<K`$ and every clique $`U`$ of at most $`ML`$ vertices in classes strictly after $`l`$, require

```math
 \sum_{i\in U}g_v(x_i)\le B(v)+\rho L .
```

For each integer $`1\le h\le ML`$ also require that the set of ordered $`k`$-tuples of independent anchor labels $`Z`$ failing the inequality

```math
 \sum_{i\in U}g_{v_Z}(x_i)\le B(v_Z)+\rho L,\qquad
 v_Z=v-\frac{h}{2Lk}\sum_{p=1}^k a(Z_p,\cdot)
 \tag{12}
```

have product measure at most $`e^{-c_0L^2}`$. We choose the fixed integer $`k`$ below. All requirements hold on the original sample except with probability $`e^{-\Omega(L^2)}`$. For the first use the induction hypothesis directly. For the second, each fixed $`Z`$ gives a deterministic function $`v_Z\le1`$. Integrate the induction bound for existence of **any** violating clique over $`Z`$. Markov's inequality bounds the probability that this union of bad anchor sets has measure above $`e^{-c_0L^2}`$, taking $`c_0`$ smaller than the minimum of the finitely many later rates. Sum over $`O(KML)`$ choices of $`l,h`$. The empty suffix needs no bound.

Count witnesses for (11) with the corresponding label indicators inserted on every subset of slots in each later suffix. Bound the probability of a failed requirement separately. All integrals still use the unrestricted product measure. On a branch deleting a slot, keep the indicators on subsets avoiding that slot. At stage $`l`$ we need only restrictions on classes strictly after $`l`$, and release those for the suffix starting at $`l+1`$ at the end of that stage. This ordering keeps the restrictions independent of at least one endpoint of every changed edge.

### Cost at the end of a stage

Change pairs from $`Q`$ to $`P`$ in increasing order of the smaller class index, using any fixed order within a stage. As in (3) each discrepancy can give a branch deleting either endpoint. At the end of stage $`l`$ let $`H`$ be the surviving slots in classes at most $`l`$, $`U`$ the surviving later slots, and $`D_l`$ all slots deleted so far. Write $`h=|H|`$. Every pair within $`H`$ and from $`H`$ to $`U`$ has been changed. Define

```math
 W_l=\frac1L\left(\sum_{i\lt i'\in H} a(x_i,x_{i'})
             +\sum_{i\in H,\,r\in U} a(x_i,x_r)\right).
```

For any fixed surviving $`U`$ labels passing their restrictions, among the $`H`$ labels passing (11) the set where

```math
 W_l\lt h-|D_l|+\epsilon L/2
 \tag{13}
```

has unconditional product measure at most $`e^{-\Omega(L^3)}`$. Here only the assigned one-variable tests in (11) are imposed on surviving labels. To prove the assertion write $`G_H,G_U`$ for their assigned sums. If $`h\le\rho L`$ the unshifted restriction gives $`G\le h+|D_l|+B(v)+\rho L`$. By (11) the right side of (13) is negative.

Now let $`h>\rho L`$. Choose $`k`$ distinct ordered indices $`I_1,\ldots,I_k`$ uniformly in $`H`$ and put $`Z_p=x_{I_p}`$. Apply (9) with weights $`h/k`$ at these anchors. If they satisfy (12), then

```math
 \begin{aligned}
 B(v)\ \ge\ &
 h+\frac hk\sum_p g_{I_p}
 -\frac{h^2}{2Lk^2}\sum_{p,q} a_{I_p I_q}
 \\ &+G_U-\frac h{Lk}\sum_{p=1}^k\sum_{r\in U}a(x_{I_p},x_r)-\rho L .
 \end{aligned}
 \tag{14}
```

This uses $`g_{v_Z}(x_r)\ge g_r-h\sum_p a(Z_p,x_r)/(Lk)`$. Equation (9) holds for all these distinct index choices outside one null set of $`H`$ labels.

For fixed arrays of labels and assigned values, at least three quarters of the distinct ordered choices make the right side of (14) differ from $`h+G_H+G_U-W_l-\rho L`$ by at most $`\rho L`$, once $`k`$ is sufficiently large in terms of $`A,M,\rho`$ and then $`m`$ is sufficiently large. To check this, draw the indices independently first, using the matrix with diagonal $`A`$. Divide the expression by $`L`$. The linear averages are unbiased. The quadratic average has bias in absolute value at most $`A(h^2/k+h)/(2L^2)`$, accounting for repeated positions and the diagonal of the full matrix on $`H`$. The variance is $`O_{A,M}(1/k)`$ since the scaled summands are bounded and only $`O(k^3)`$ pairs of terms in the double sum share an index. Chebyshev gives success probability at least $`7/8`$ for the independent choices. The probability of an index collision is $`O(k^2/h)=o(1)`$.

A choice within that tolerance and passing (12) would give

```math
 W_l\ge h+G_H+G_U-B(v)-2\rho L
 > h-|D_l|+(3\epsilon/4-2\rho)L,
```

contradicting (13). Thus on (13) at least half the ordered distinct choices are bad for (12). Each chosen tuple meets at most a fraction $`k^2/h`$ of all tuples. Greedily choose $`q_0=\lfloor h/(2k^2)\rfloor`$ disjoint bad tuples. For fixed $`U`$ each prescribed bad tuple has measure at most $`e^{-c_0L^2}`$ by the restriction, and disjoint tuples use independent variables under product measure. Dropping the remaining indicators and taking a union bound gives

```math
 h^{kq_0}e^{-c_0 q_0 L^2}=e^{-\Omega(L^3)}
```

as an upper bound. This stronger error survives the factor $`m^{ML}`$ in the first moment.

### Replacements and cancellation

At a change between slots $`i,i'`$ in classes $`l\le r`$ use $`Z_S=m^{|S|}I_S`$ on the surviving set. With all other labels fixed, the active suffix indicators involving $`i'`$ belong to its test. None of these indicators involve $`i`$. All others enter the common nonnegative density on the remaining labels. The single-slot tests remain at their own endpoints. Apply (1) with its additive error, bound squares of products in $`[0,1]`$ by the products themselves and use Cauchy–Schwarz over the common density. Dropping restrictions involving a deleted slot can only increase the resulting integrals. The absolute change is at most

```math
 C\delta m L\,m^{(b_l+b_r)/2+1/K}
 \sqrt{Z_{S-i}Z_{S-i'}}+2m^{|S|}e^{-L^4}.
```

Use the arithmetic mean of the two smaller integrals and continue the changed branch as well. For either deletion, the coefficient is at most

```math
 m^{-(1-b_l)+\xi_j+o(1)},\qquad
 \xi_j=\begin{cases}0&j\ge1,\\1/(2K)&j=0.\end{cases}
 \tag{15}
```

Indeed, after inserting the cut bound, the excess over $`-(1-b_l)`$ in the exponent is at most

```math
 -\frac12+\frac{b_r-b_l}{2}+\frac1K+o(1)
 \le\frac{1-j}{2K}+o(1).
```

The exponent uses the stage $`l`$ even if the later endpoint is deleted.

At the end of each stage $`l=j,\ldots,K-1`$ extract power $`1/K`$ from each changed factor incident to $`H`$. No factor is used more than $`K`$ times. A residual power zero denotes one, including on a zero entry. The extracted product is at most $`\exp(-LW_l/K)`$. Outside (13) we can replace this by

```math
 \exp\left(-\frac LK\big[|H|-|D_l|+\epsilon L/2\big]\right).
```

Bound the integral on (13) separately by its product measure before normalization. Release the just-used suffix restrictions. All remaining pair factors are bounded by one.

A surviving slot of a completed class cannot be deleted later, since no future pair touches that class. Each final survivor of class $`r`$ therefore occurs in exactly $`K-r`$ of the sets $`H`$. Its extracted powers cancel the bound $`m^{1-b_r}`$ for its normalized class mass. A deletion at stage $`l`$ occurs in exactly $`K-l`$ of the cumulative sets $`D_l`$, cancelling the factor $`m^{-(1-b_l)}`$ in (15). The log of a terminal contribution is bounded by

```math
 -\left(\frac{K-j}{K}\frac\epsilon2-M\xi_j\right)L^2+o(L^2).
```

The margin is at least $`\epsilon/(2K)`$ for positive $`j`$ and exceeds $`3\epsilon/8`$ for $`j=0`$ by the choice of $`K`$. There are $`O(L)`$ deletions. Recording the deletion edges and endpoints in order gives $`\exp(O(L\log L))`$ paths, even including partial paths stopped at an error term. All previous normalizations, coefficients and extracted bounds together cost at most $`\exp(O(L^2))`$, so the errors from (13) and from approximating (1) are negligible after summation. Adding the probability of failed suffix restrictions proves (10). The induction fixed $`K`$ once. The later suffixes allow arbitrarily small fixed tolerances.

Finally take $`0<\epsilon<u-2/d_0`$, $`K>4M/\epsilon`$ and $`v=1`$. The chance to sample any vertex with $`w>mL`$ is at most $`1/L`$ by its expected count. Otherwise a clique of size at least $`uL`$ contains a subclique of size $`\lceil uL\rceil\le ML`$ satisfying (10) at $`j=0`$, since $`B(1)\le2L/d_0`$. This proves the general upper bound.
