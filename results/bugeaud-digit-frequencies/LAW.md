# A sharp dimension loss on self-similar sets

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3257)

Write $`|\,\cdot\,|`$ for the maximum norm, and let

```math
 B_d(c)=\{x\in\mathbb R^d:q|qx-p|^d\ge c
 \text{ for all }p\in\mathbb Z^d,\ q=1,2,\ldots\}.
```

Let $`B_d^\infty(c)`$ require the same inequalities only for all sufficiently large $`q`$, with the threshold allowed to depend on the point.

**Theorem 2.** Let $`K\subset\mathbb R^d`$ be the attractor of finitely many contracting similarities satisfying the open set condition. Suppose its affine span is $`\mathbb R^d`$. Put $`s=\dim_H K`$ and

```math
 \theta=\frac d{d+1},\qquad v_d=\frac{2^d\theta}{\zeta(d+1)}.
```

There is $`\eta>0`$ depending on the system such that as $`c\downarrow0`$,

```math
 \dim_H(K\cap B_d(c))=s-v_dc+O(c^{1+\eta}).
```

The same formula holds for $`B_d^\infty(c)`$. In particular either restriction gives dimension strictly below $`s`$ for every fixed $`c>0`$. For a missing-digit Cantor set in the line the first-order loss is $`6c/\pi^2`$, irrespective of which digits are missing, provided at least two remain.

[Weil’s remark after Theorem 3.1](https://arxiv.org/pdf/1306.1314#page=21) discusses the strict dimension bound for fractals, including regular Cantor sets and the Sierpiński carpet. The ambient first-order constant is known by [Simmons, Theorem 1.3](https://arxiv.org/pdf/1509.03885#page=3) in much greater generality for systems of linear forms. The input that lets us pass to a fractal is [Bénard, He and Zhang, Theorem 1.2](https://arxiv.org/pdf/2508.09076v2#page=4), abbreviated BHZ below.

Here is why a universal constant occurs. At scale $`b^{-n}`$ a new denominator range excludes a proportion asymptotic to $`v_dc\log b`$. To justify accumulating these small losses, one needs uniformity after conditioning and a bound on repeated exclusions. We first prove a probability estimate usable also for digits with a prescribed law. Only the last section needs the open set condition.

## 1. Conditional distributions and the estimate

Fix $`b>1`$. Take a probability space of infinite paths with finite nested cylinder partitions at depths $`n=0,1,\ldots`$ and a point $`x\in\mathbb R^d`$ determined by the path. Require every path in each cylinder to give a point in the support of its conditional distribution. Ignore zero-mass cylinders. A cylinder $`P`$ of depth $`N`$ has point set $`K_P`$ and conditional law given by

```math
 x=a_P+b^{-N}L_P y,\qquad y\sim\nu_i. \tag{1}
```

Here $`L_P`$ ranges over a bounded family of linear similarities with bounded inverses, and $`\nu_i`$ belongs to a fixed finite list of compactly supported probability measures. Require each measure to satisfy the assumptions on $`\sigma`$ in BHZ, and suppose for some $`0\lt\gamma\le1`$ we have

```math
 \nu_i\{y:\mathop{\mathrm{dist}}(y,H)\le r\}\ll r^\gamma
 \quad(0\lt r\le1) \tag{2}
```

uniformly for affine hyperplanes $`H`$. The coding is assumed to realize every infinite nested path, as for a full shift or a finite directed graph. Thus $`K_P`$ has diameter $`O(b^{-N})`$. All constants below may depend on this fixed data.

For $`n\ge0`$ let shell $`n`$ consist of the primitive pairs $`(-p,q)\in\mathbb Z^{d+1}`$ with

```math
 b^{\theta n}\le q\lt b^{\theta(n+1)}.
```

A hit means $`q|qx-p|^d\lt c`$ for some such pair. Avoiding all primitive hits is sufficient for $`B_d(c)`$, since multiplying a pair by $`m`$ multiplies the expression by $`m^{d+1}`$. We assign shells with a delay

```math
 J=\left\lfloor\frac{\log_b(1/c)}{2d}\right\rfloor .
```

The block from depth $`N`$ to depth $`N+L`$ handles the integer shell indices in $`[N-J,N+L-J)`$, omitting negative indices. A depth-$`N`$ cylinder is called admissible here if some point of it avoids all the earlier shells $`0\le n\lt N-J`$.

Take

```math
 \rho=\frac{\gamma}{3d},\qquad
 \eta=\frac{\rho}{2},\qquad R=\lceil c^{-\rho}\rceil .
```

Use block lengths $`L`$ divisible by $`R`$, with $`cL`$ in a fixed compact subinterval of $`(0,\infty)`$. All measures in the next assertion are conditional on the starting cylinder.

**Block estimate.** Uniformly over admissible parents, the probability of a depth-$`N+L`$ child whose entire point set avoids the assigned hits is at least

```math
 \exp(-v_d cL\log b)-O(c^\eta).
```

The total probability of children containing even one point avoiding them is at most $`\exp(-v_d cL\log b)+O(c^\eta)`$. The same estimates hold under the weaker condition that for all $`x\in K_P`$ the lattice $`\Lambda_N(x)`$ defined below has shortest nonzero vector of length at least $`c^4`$.

We give a stronger version for use with prefix counts. There are two events $`E_-`$ and $`E_+`$ depending on children at depth $`N+L`$ and two probability laws $`Q_-,Q_+`$ on those children, such that

* on $`E_-`$ the entire child avoids all the assigned hits, and every child containing an avoiding point belongs to $`E_+`$,
* for any set $`A`$ of children and either sign,
```math
 \Pr(A\cap E_\pm\mid P)
 =\exp(-v_dcL\log b)\,Q_\pm(A)+O(c^\eta), \tag{3}
```
* under $`Q_\pm`$ the transition to the next depth $`R`$ steps later, conditional on the path so far, differs from the original conditional transition by $`O(cR)`$ in total variation, uniformly at every such step.

## 2. Uniform estimates at a shell

Use the space of unimodular lattices with its Haar probability and set

```math
 g_n=\mathop{\mathrm{diag}}\big(b^{n/(d+1)}I_d,b^{-\theta n}\big),\qquad
 u_x=\begin{pmatrix} I_d & x \\ 0 & 1\end{pmatrix},\qquad
 \Lambda_n(x)=g_nu_x\mathbb Z^{d+1}.
```

Let $`\lambda`$ denote shortest nonzero vector length. For an admissible parent take a witnessing point at depth $`N`$. For $`0\lt q\lt b^{\theta(N-J)}`$ the corresponding vector $`(U,V)`$ at time $`N`$ satisfies $`V|U|^d\ge c`$ by reduction. For larger $`q`$ we have $`V\ge b^{-\theta J}\ge c^{1/(2(d+1))}`$. The case $`q=0`$ gives length at least one, and negative $`q`$ is handled by changing sign. Thus $`\lambda\ge c^{1/(d+1)}`$. All points in the parent differ by a bounded shear at time $`N`$ since $`g_Nu_z g_N^{-1}=u_{b^N z}`$. In particular the weaker condition in the estimate holds for small $`c`$.

Suppose a cylinder at depth $`M`$ has $`\lambda(\Lambda_M(x))\ge c^4`$ throughout. For a smooth bounded test $`f`$ with bounded derivatives the conditional expectation at time $`M+t`$ satisfies, for $`t>0`$,

```math
 \left|\mathbb E f(\Lambda_{M+t}(x))-\int f\,dm\right|
 \ll c^{-A_0} b^{-\alpha t}\|f\|_{C^l}, \tag{4}
```

where $`m`$ is Haar probability and $`A_0,\alpha>0`$ and the integer $`l`$ are fixed. Use the derivatives along the group action as in BHZ. To verify (4), the lattice at time $`M`$ is $`u_{L_P y}\Lambda_M(a_P)`$ by (1), with $`P`$ now the cylinder at depth $`M`$. A block diagonal matrix $`T`$ proportional to $`\mathop{\mathrm{diag}}(L_P,1)`$ with absolute determinant one commutes with $`g_t`$ and conjugates $`u_y`$ to $`u_{L_P y}`$. Apply BHZ with parameter $`b^t`$, test $`f(T\,\cdot)`$ and initial lattice $`T^{-1}\Lambda_M(a_P)`$. Even if $`\det T=-1`$ this action preserves Haar probability, as one can change a lattice basis by an integral reflection. Conjugation distorts the derivative norms by bounded factors.

This initial lattice has shortest vector $`\gg c^4`$ by the bounded shear and bounded coordinate change. The injectivity radius in BHZ is bounded below by a power of $`c`$. Indeed in dimension $`D=d+1`$ a unimodular lattice with shortest length $`\lambda`$ has $`D`$ independent vectors of length $`O(\lambda^{1-D})`$ by Minkowski’s second theorem. A stabilizer element sufficiently close to identity, within a small constant times $`\lambda^D`$, moves each by less than $`\lambda`$, hence fixes all. Applying this to the quotient of two nearby group elements proves the radius bound.

Set $`B_0=b^\theta`$ and $`r=c^{1/d}`$. A hit at shell $`n`$ is the event that $`\Lambda_n(x)`$ has a primitive vector in

```math
 W=\{(U,V):1\le V\lt B_0,\ |U|\lt rV^{-1/d}\}.
```

The volume of $`W`$ is $`2^dc\log B_0`$. Under Haar probability the expected number of primitive vectors there is $`v_dc\log b`$ by the primitive Siegel formula. We use [Fairchild and Han, (1.2)](https://arxiv.org/pdf/2310.03459v5#page=2) and [Theorem 1.2](https://arxiv.org/pdf/2310.03459v5#page=3) with only the real place. For $`D\ge3`$ the expected number of linearly independent ordered primitive pairs in two bounded windows is the product of their volumes divided by $`\zeta(D)^2`$. One can squeeze our windows by continuous compactly supported tests, or first use closed and open windows. The dependent terms are for the same vector or its negative.

For later estimates allow the horizontal radius and the two vertical endpoints to change by at most a fixed constant times $`c^4`$, using inner and outer windows. Such changes cost $`O(c^2)`$ in volume. Two different primitive vectors with positive last coordinate cannot be dependent. For $`D=2`$ two independent vectors in any of these windows are impossible for small $`c`$, since their determinant is a nonzero integer of absolute value $`O(c)`$. Thus Haar hit probability is $`v_dc\log b+O(c^2)`$ in all cases, by the first two counting inequalities for a union.

The following two bounds hold conditionally on the cylinder at $`M`$, for $`n\ge M+D_0`$, where $`D_0=\lceil K_0\log_b(1/c)\rceil`$ with $`K_0`$ sufficiently large.

1. The hit probability is $`v_dc\log b+O(c^2)`$, including the indicated inner and outer changes. Multiplying the horizontal radius by a fixed constant gives an $`O(c)`$ upper bound.
2. For two shells $`n,n+k`$ with $`1\le k\lt\ell=\lceil\log_b(1/c)/d\rceil`$ the probability of hitting both is $`O(c^2)`$, also with the indicated outer changes.

For the second Haar estimate work at time $`n`$ with the two windows $`W`$ and $`g_{-k}W`$, allowing the changes before applying $`g_{-k}`$. For $`D\ge3`$ independent pairs cost $`O(c^2)`$ by the same formula, since both volumes are $`O(c)`$. For $`D=2`$ the respective coordinate bounds are $`O(c),O(1)`$ and $`O(cb^{-k/2}),O(b^{k/2})`$. The determinant is $`O(cb^{k/2})=o(1)`$. In all dimensions the same vector can occur in both windows only at $`k=1`$ and then only in a vertical strip of width $`O(c^4)`$ at $`B_0`$ with horizontal volume $`O(c)`$. Its cost follows from the first moment.

For precision about the use of (4), convolve the indicator of a lattice event with a smooth nonnegative probability kernel on the group supported within $`c^8`$ of the identity. Such kernels in a fixed smooth coordinate chart have derivatives through order $`l`$ of $`L^1`$ norm polynomial in $`1/c`$, by rescaling. Thus the resulting smooth test has $`C^l`$ norm polynomial in $`1/c`$, even in the cusp, by differentiating the kernel. For a majorant, first enlarge each window by an additional $`O(c^4)`$ in the stated directions. For a minorant shrink it instead. This sandwiches the original indicator pointwise. Indeed in the second window the group displacement is conjugated by $`g_k`$ and is $`O(b^k c^8)=O(c^7)`$, and the vectors there are bounded. The functions $`V^{-1/d}`$ and their derivatives are bounded on a fixed neighborhood of the vertical range. Haar means are unchanged by convolution. Taking $`K_0`$ large enough makes the error in (4) at most $`O(c^2)`$ for these tests. We also take $`D_0>J+\ell`$ and $`b^{-D_0}\le c^6`$.

We will need a bound on exceptional intermediate cylinders. Under the original law on a starting parent as in (3), for any $`M\ge N+R`$,

```math
 \Pr\{\text{the depth-}M\text{ cylinder has some }x
   \text{ with }\lambda(\Lambda_M(x))\lt c^4\mid P\}
 \ll c^{4(d+1)}. \tag{5}
```

An entire such cylinder has shortest length at most a constant times $`c^4`$ by bounded shear. Use (4) from the starting parent with a fixed-radius smoothing of a correspondingly enlarged short-vector event. Its Haar mass is $`O(c^{4(d+1)})`$ by the primitive first moment, and $`b^{-\alpha R}`$ beats every power of $`c`$.

## 3. Distant pairs and the cost of a short block

We use a geometric bound requiring no assumption on the starting lattice. Conditional on any cylinder at depth $`n`$, the probability that $`x`$ is within $`\delta b^{-n}`$ of a center $`p/q`$ of shell $`n`$ is $`O(\delta^\gamma)`$ for $`0\lt\delta\le1`$, where the event allows **any** center in the shell. Indeed, all relevant centers lie in a box of side $`O(b^{-n})`$. Subdivide into a bounded number of boxes of side $`\epsilon b^{-n}`$. In each smaller box the centers lie in an affine hyperplane. Otherwise $`d+1`$ affinely independent rational points would give a nonzero determinant, using columns $`(p/q,1)`$, of size at least

```math
 b^{-\theta(n+1)(d+1)}=b^{-d(n+1)}.
```

Subtracting the first column from all others gives an upper bound $`d!\epsilon^d b^{-nd}`$, a contradiction for small enough $`\epsilon`$. Pull back the resulting finitely many hyperplane neighborhoods in (1) and use (2). At a later conditioning depth $`m\ge n`$ the same proof gives $`O((\delta b^{m-n})^\gamma)`$, using the trivial bound if the thickness exceeds one.

Consider now a depth $`M`$ with a cylinder as in (4) and the next $`R`$ steps. In its core

```math
 M+D_0\le n\lt M+R-D_0
```

there are two possible tests on a depth-$`M+R`$ child. The strict test deletes it if any point in it has a core hit. The permissive test deletes it only if a single core shell and pair cause a hit throughout the child. For a fixed core shell the probability of deletion in either test is $`v_dc\log b+O(c^2)`$. Indeed each point in the child changes the horizontal coordinate of a given candidate vector by at most $`O(b^{n-M-R})=O(c^6)`$ relative to any other point. The vertical coordinate is unchanged. Thus an inner hit at the sampled point suffices to delete even under the permissive test, and any deletion requires an outer hit.

The short-gap bound of section 2 controls the intersection of two shell deletions in this core when their gap is less than $`\ell`$. For a gap $`k\ge\ell`$, the first outer hit is contained in the union of depth-$`n+\ell`$ cylinders meeting that hit. Throughout each such cylinder the horizontal radius need only be enlarged to a constant times $`r`$, because $`b^{-\ell}\le r`$. The union therefore has conditional mass $`O(c)`$ by (4) and the single-shell bound. It is measurable at depth $`n+k`$. Conditional on a cylinder there, the second outer hit has probability $`O(c^{\gamma/d})`$ by the geometric bound, since it requires distance $`O(r b^{-(n+k)})`$ from a shell center. The pair thus costs $`O(c^{1+\gamma/d})`$.

Sum over shells and subtract the pair bounds for a lower estimate on their union. In either test the fraction deleted in the core is

```math
 \begin{aligned}
 v_dcR\log b
 &+O\big(cD_0+R^2(c^2+c^{1+\gamma/d})\big)
 \\ &=v_dcR\log b+O(cR\,c^\eta).
 \end{aligned} \tag{6}
```

Indeed $`D_0/R=O(c^\eta)`$ and $`R c^{\gamma/d}=O(c^{2\rho})`$. These estimates are uniform in the conditioning cylinder satisfying the shortest-vector condition. They bound the cost for fixed $`R`$ steps even if the cylinder was selected by previous tests, since for each individual cylinder we use its original conditional distribution.

## 4. From short blocks to (3)

Split the long block into $`L/R`$ successive short blocks of length $`R`$. Apply the strict or permissive core test at every step. Skip the test on a starting cylinder of a short block if some point in it has shortest length below $`c^4`$ at that time. Under the original parent distribution the probability of encountering any skipped step is $`O((L/R)c^{4(d+1)})`$ by (5). The first step is never skipped.

For either choice of test let $`a(P')`$ be the original conditional mass of surviving children at a short step with parent $`P'`$. On skipped steps it is one. Otherwise (6) gives

```math
 a(P')=1-v_dcR\log b+O(cR\,c^\eta).
```

Define $`Q_-`$ for the strict choice and $`Q_+`$ for the permissive choice by using at each step the original transition restricted to survivors and divided by $`a(P')`$. This changes the transition by $`1-a(P')=O(cR)`$ in total variation. On paths without skipped steps,

```math
 \prod_{P'} a(P')=\exp(-v_dcL\log b)+O(c^\eta),
```

since $`cL`$ is bounded and $`(L/R)(cR)^2=O(cR)`$. On all paths the product is bounded below by a positive constant. Consequently the skipped paths have $`Q_\pm`$ mass at most a constant times their original probability, using the product of the transition densities. The original mass of paths surviving the core tests and belonging to $`A`$ is exactly the integral over $`A`$ of this product against $`Q_\pm`$. Thus (3) already holds for the core events.

For $`E_+`$ keep this event with the permissive choice. Any avoiding point ensures its child survives. For $`E_-`$ use the strict choice and additionally exclude every skipped path and every final child meeting a hit in an assigned shell outside the cores. We bound these exclusions under the original parent law.

* At indices $`N+D_0\le n\lt N+L-D_0`$ outside the cores, the number of indices is $`O(LD_0/R)`$. A hit anywhere in the final child implies an outer hit at the sampled point as before. From the original parent the cost is $`O(cLD_0/R)=O(c^\eta)`$.
* The other indices number $`O(D_0+J)`$. For a hit anywhere in the final child the sampled point must be within $`O(r b^{-n}+b^{-(N+L)})`$ of a shell center. Apply the geometric estimate at depth $`\max(N,n)`$. For $`n\lt N`$ the scaled thickness is $`O(r b^J+b^{-L})`$. For $`n\ge N`$ it is $`O(r+b^{-J})`$. Both are $`O(c^{1/(2d)})`$, using the delay at both ends. The total is $`O((D_0+J)c^{\gamma/(2d)})=O(c^\eta)`$.

The additional cost for skipped paths is also $`O(c^\eta)`$. This proves (3), including the two containment statements. In particular no assumption of independence between hits was made.

## 5. Dimension on a self-similar set

Write the similarities as $`f_i`$ with contraction ratios $`a_i\in(0,1)`$. Use independent letters with probabilities $`a_i^s`$, where $`\sum_i a_i^s=1`$. At depth $`N`$ stop at the first prefix whose product of contraction ratios is at most $`b^{-N}`$, using the empty prefix at depth zero. Such a product is between $`(\min_i a_i)b^{-N}`$ and $`b^{-N}`$. These stopping cylinders are nested, have masses comparable to $`b^{-Ns}`$ and satisfy (1) with just the original self-similar law. All letters have positive probabilities. No proper affine subspace is invariant under all the similarities, since iteration starting in it would put the entire attractor there. Thus the irreducibility and finite moment assumptions of [BHZ, pp. 1–3](https://arxiv.org/pdf/2508.09076v2#page=2) hold.

Here is a direct proof of (2). Choose $`d+1`$ affinely independent points of $`K`$. Every hyperplane misses one of them by a uniform positive distance, by compactness of unit normals and restricting to offsets near $`K`$. Taking a fixed sufficiently large word length $`m`$, some cylinder of that length lies at distance at least $`\delta_0>0`$ from the hyperplane. Its probability is at least a fixed $`a>0`$. Repeat inside each remaining cylinder using the inverse similarity. With Euclidean distances, equivalent to the maximum norm for (2), at least the fraction $`a`$ is lost at each of $`j`$ repetitions whenever the original thickness is below $`\delta_0(\min_i a_i)^{mj}`$. The bound $`(1-a)^j`$ proves (2) for some $`\gamma>0`$, which can be decreased to at most one.

The open set condition gives a uniform bound on the number of depth-$`N`$ cylinders meeting any ball of radius $`b^{-N}`$. Indeed fix a ball with closure inside a feasible open set. Its images by the incomparable stopping words are disjoint balls of radii comparable to $`b^{-N}`$. For a cylinder meeting the test ball, its image ball lies within distance $`O(b^{-N})`$ of the test ball since the fixed ball and $`K`$ are bounded. Volume comparison gives the bound. The same cover and the original cylinder masses also show that the parameter $`s`$ above equals $`\dim_H K`$.

Take $`L=R\lceil 1/(cR)\rceil`$ and write $`p_*=\exp(-v_dcL\log b)`$. By (3) we may use uniform bounds $`p_\pm=p_*\pm A c^\eta`$ with a fixed $`A`$ and $`0\lt p_-\le p_+\lt1`$ for small $`c`$. Starting with the root, choose at each long step the children in $`E_-`$. Every such child is admissible at the next step, since the assigned shell intervals are consecutive. Every infinite surviving path represents a point of $`B_d(c)`$. Restricting and renormalizing the original probabilities at each long step gives cylinder masses at depth $`jL`$ bounded by a constant times

```math
 b^{-sjL}p_-^{-j}.
```

The bounded overlap just proved gives the lower dimension bound $`s+\log p_-/(L\log b)`$ by the mass distribution principle. For intermediate radii the extra factor may depend on $`c,L`$ and is independent of $`j`$.

For the upper bound keep only cylinders containing an actual point of $`B_d(c)`$. Each has an admissible witness, and the mass of retained children relative to the parent is at most $`p_+`$. Thus at depth $`jL`$ there are $`O(b^{sjL}p_+^j)`$ such cylinders. Their diameters give the upper bound $`s+\log p_+/(L\log b)`$.

The upper bound applies also to $`B_d^\infty(c)`$. First fix the denominator threshold $`q_0`$. None of these points is a rational vector, since multiples would violate the inequality. For the finitely many $`1\le q\lt q_0`$, use a countable union to impose a common positive lower bound on the distances of $`qx`$ from $`\mathbb Z^d`$. Start at depth $`N`$ a sufficiently large multiple of $`L`$. All assigned shells now have $`q\ge q_0`$. At this and every later starting depth, the small denominators below $`q_0`$ give horizontal lengths growing at least as a fixed positive multiple of $`b^{N/(d+1)}`$ at a witnessing point. The other denominators satisfy the earlier shortest-vector argument, using the assumed inequalities for $`q\ge q_0`$ directly. Thus every retained cylinder satisfies the weaker condition in the block estimate by bounded shear. The finite initial part changes no exponent. Taking the countable unions proves the assertion.

Finally $`\log p_\pm=-v_dcL\log b+O(c^\eta)`$ and $`1/L=O(c)`$. The two dimension bounds give Theorem 2. Monotonicity extends the strict inequality to all larger constants.
