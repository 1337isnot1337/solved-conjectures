# A condition on every long window of continued-fraction digits

**Erdős 168(ii), 12 December 2026.** [Erdős and Graham, printed page 20](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=16) ask for irrationality of the limiting relative size of the largest subset of the first $`N`$ integers avoiding every triple $`m,2m,3m`$. This is a partial result. We give a restriction on the continued fraction of $`\log_2 3`$ that would follow even from algebraicity of the density.

Use the [fixed labels and sum](README.md#1-replace-the-boundary-correction-by-fixed-labels) for an irrational $`\theta=[a_0;a_1,a_2,\ldots]`$ in $`(19/12,8/5)`$. Put

```math
T(\theta)=\sum_{i\ge0,\ j\ge1} e_\theta(i,j)2^{-i}3^{-j},
\qquad d_k=\log(1+a_k),\qquad \sigma=199/200 .
```

**Theorem.** If $`T(\theta)`$ is algebraic, then

```math
\lim_{L\to\infty}\ \inf_{m\ge0}\,
\frac1L\sum_{k=m+1}^{m+L} d_k^\sigma=+\infty.
\tag{1}
```

Consequently, writing $`q_n`$ for the convergent denominators, algebraicity forces

```math
\lim_{L\to\infty}\ \inf_{m\ge0}\,
\left(\frac{q_{m+L}}{q_m}\right)^{1/L}=+\infty .
\tag{2}
```

Indeed $`\prod_{k=m+1}^{m+L}(1+a_k)\le2(q_{m+L}/q_m)^2`$, by $`q_k\ge(1+a_k)q_{k-2}`$ from the second digit onward in the window and $`1+a_{m+1}\le 2q_{m+1}/q_m`$. The power mean inequality proves (2) from (1).

For $`\theta=\alpha=\log_2 3`$ the original density is $`\rho=49/54-T(\alpha)/3`$ by [Li, Li and Yang, Theorems 1.1 and 1.2](https://arxiv.org/pdf/2612.11149v1) and the fixed-label reduction. Thus **exponentially bounded denominator growth on arbitrarily long windows would suffice for transcendence**. We do not know this growth bound for the actual logarithm ratio.

The [earlier theorem](bounded-runs.md) required arbitrarily long runs below one fixed digit bound. Here the digits on the windows can be unbounded. The additional work is to extract a limiting continued fraction with controlled *relative* growth at a sequence of scales and to prove the return and state estimates at those scales. The algebraic and local counting steps are the earlier ones.

## 1. Finding prefixes without a dominant logarithm

Suppose (1) fails. There are intervals of length $`L`$ tending to infinity on which $`\sum d_k^\sigma\le C L`$ for a fixed $`C`$. We claim there are centers $`n`$ tending to infinity for which

* the lists $`a_{n+1},a_n,a_{n-1},\ldots`$ and $`a_{n+2},a_{n+3},\ldots`$ converge coordinatewise to lists of finite positive integers,
* for the forward limit $`b_1,b_2,\ldots`$ of the second list, there are arbitrarily large $`r`$ with

```math
\max_{1\le j\le r}\log(1+b_j)
 \lt \delta S_r,\qquad
S_r=\sum_{j=1}^r\log(1+b_j),\qquad \delta=1/200 .
\tag{3}
```

We prove this deterministic selection statement. Fix an integer $`R\ge1`$. In any finite block of the numbers $`d_k`$, mark a start if **every** interval from there to a later or equal position in the block of length at least $`R`$ has maximum at least $`\delta`$ times its sum. Starts with less than $`R`$ terms remaining are marked.

If there are $`h`$ marks then the sum of the block is at least

```math
c_R h^{1+\kappa},\qquad \kappa=3/500 ,
\tag{4}
```

with a positive constant depending only on $`R`$. To see this, $`2^\kappa(1-\delta)\lt1`$, so for all sufficiently large $`h`$,

```math
2^{-\kappa}(h-1)^{1+\kappa}\ge(1-\delta)h^{1+\kappa}.
```

Use the bound $`h\log 2`$ for bounded $`h`$ and for $`h\le R`$, decreasing $`c_R`$ accordingly. The induction inequality already holds at $`h=2000`$ and thereafter by monotonicity of $`1-1/h`$. Induct on the block length. Discard any terms before the first mark. When $`h>R`$, the retained block has a term accounting for at least the fraction $`\delta`$ of its sum. Remove a largest term and apply induction on both sides. The surviving marks are still marked in their own subblocks, and their numbers total at least $`h-1`$. Convexity gives (4) by the displayed inequality.

Since $`\sum d_k^\sigma\ge(\sum d_k)^\sigma`$, a block with $`h`$ marks costs at least $`c_R^\sigma h^\nu`$ in this sum, where $`\nu=(1+\kappa)\sigma>1`$. Partition one of the original intervals into blocks of length $`K\ge R`$ and a remainder. By convexity the fraction of indices that are marked in their block or in the remainder is at most

```math
 (C/c_R^\sigma)^{1/\nu}K^{-(\nu-1)/\nu}+K/L.
```

For each $`R`$ fix a finite $`K_R`$ making the first term below $`2^{-R-5}`$. Every unmarked start has a prefix of length between $`R`$ and $`K_R`$ satisfying (3) in the actual digits.

Take any finite $`J`$. In a sufficiently long one of our intervals, exclude the bad starts above for $`1\le R\le J`$, and exclude the outer quarters of the interval. We can additionally require, at a chosen start $`k`$,

```math
 d_{k+i}^\sigma\le 100 C(1+\lvert i\rvert)^2
 \quad(-J\le i\le J).
```

Indeed for each $`i`$ the fraction violating this is bounded by $`1/(100(1+\lvert i\rvert)^2)`$, and the total excluded fraction is less than one. Choose such starts with $`J`$ tending to infinity and set $`n=k-2`$. A diagonal subsequence fixes each digit in either direction eventually. Each of the assertions about lengths from $`R`$ to $`K_R`$ involves only finitely many fixed digits, so survives in the limit. This proves the claim.

## 2. The scales and block states

We use [Sections 1–3 of the bounded-run proof](bounded-runs.md#1-a-word-in-two-kinds-of-blocks). To keep the notation of those sections, now denote the prefix length in (3) by $`l_0`$, and put $`S=S_{l_0}`$. Define

```math
 M=\lfloor\exp(9S/20)\rfloor,\qquad G=M^{1/80}.
```

These give arbitrarily large choices of $`M`$. Fix one large $`M`$ **before** sending $`n`$ to infinity along the selected subsequence. Constants may depend on the two limiting digit lists, but are independent of $`M`$. For each $`M`$ we can take $`n`$ as large as necessary. The digits $`b_1,\ldots,b_{l_0}`$ then agree with the actual forward digits, and $`1+b_j\le \exp(S/200)\lt G`$ in this range. Their continuant, the denominator of $`[0;b_1,\ldots,b_{l_0}]`$, is at least $`\exp(S/2)/\sqrt{2}`$ by the product bound above. This exceeds every fixed multiple of $`M`$ for all sufficiently large choices.

Pass to centers of one parity. Denote the upper and lower convergents at indices $`n,n+1`$ by $`p/q,r/s`$, respectively, and set

```math
P=p,\quad h=p-\theta q,\quad l=\theta s-r,
\quad \xi=l/(h+l),\qquad ps-qr=1 .
```

We have $`r/p\to\beta`$ and $`\xi\to\xi_0`$ with both limits irrational, $`\beta>0`$ and $`0\lt\xi_0\lt1`$. Indeed the reversed list gives the denominator ratio or its reciprocal, with the numerator ratio having the same limit. The forward list gives $`\xi_0=1/(1+z)`$ or $`1-1/(1+z)`$, where $`z=[b_1;b_2,\ldots]`$, by the continued fraction error identity. Thus $`p,q,r,s\asymp P`$ and $`h,l\asymp1/P`$, since $`sh+ql=1`$.

Two consequences will be used.

1. From the pair at $`n,n+1`$ through denominators exceeding any fixed multiple of $`MP`$, the next denominator is at most $`G`$ times the current one for sufficiently large $`M,n`$. Indeed at the end of the forward prefix the denominator is at least its continuant times $`q_{n+1}`$. For $`\xi_0`$ the same control through denominators exceeding any fixed multiple of $`M`$ follows from the digits $`[0;b_1+1,b_2,\ldots]`$ or $`[0;1,b_1,b_2,\ldots]`$, increasing the bound to $`2G`$ if needed.
2. For a scale $`D`$ between $`P`$ and $`MP`$ and all $`1\le k\le D`$ we have
```math
 \|\theta k\|_{\mathbb R/\mathbb Z}\gg 1/(GD).
 \tag{5}
```
Use the first convergent denominator $`Q>2D`$, with $`Q\ll GD`$. Its grid has distance at least $`1/Q`$ from an integer at each such index and the perturbation is less than $`1/(2Q)`$. The same argument gives the bound with $`\xi_0`$ for $`1\le D\le M`$. The estimates also hold when the upper limits on $`D`$ are increased by a fixed factor.

The [block decomposition](bounded-runs.md#1-a-word-in-two-kinds-of-blocks) is exact for this pair. The first $`M`$ block types stabilize to the coding of $`\xi_0`$. In [the state count](bounded-runs.md#2-a-small-set-of-states), the two phase sums determining the state have size $`O(G\log M)`$. In fact splitting positions modulo three again gives bounded step functions of a rotation by $`\xi_0`$, with cancelling means. Each block of a convergent denominator has bounded error by the grid comparison. There are $`O(\log M)`$ denominators through $`M`$ by Fibonacci growth, and greedy division uses at most $`2G`$ copies at each. No bound on digits beyond this scale is used.

There are therefore $`O((G\log M)^4)`$ states, counting two Eisenstein integers and the finite residues and block types. The dependence of the jump array on the two states on each product of blocks is unchanged. Including the constant 1, the coefficient vector of [Section 3](bounded-runs.md#3-what-algebraicity-would-force) has length

```math
 m=O((G\log M)^8)=o(M^{1/8}).
```

All remaining arithmetic estimates of that section apply. In detail the normalized denominator bound is the constant $`B_0=(1+\alpha/\theta)\max(1,\beta)`$, the four variables have no common integral kernel of their weights by irrationality of $`\beta`$, and truncation at $`M`$ blocks in both directions has error at most $`2^{-cMP+o(P)}`$ for a fixed $`c>0`$. If $`T(\theta)`$ is algebraic, the [width lemma](width.md) gives the support bounds (3) there with $`R_0=m B_0=o(M^{1/8})`$, after taking the stated subsequences for this fixed $`M`$.

We will use the following precise consequence. Let two block starts have indices $`t_+,t_-`$ between $`M^{1/5}`$ and $`M^{9/10}`$, with identical strings of the preceding $`J=\lfloor M^{1/6}\rfloor`$ states. Denote their horizontal coordinates by $`x_+,x_-`$. Then

```math
\left|\sum_{a\ge1,\ j\ge1}2^{-a}3^{-j}
 \big(e_\theta(x_++a,j)-e_\theta(x_-+a,j)\big)\right|\le 2^{-2P}.
\tag{6}
```

Indeed the cut argument giving (4) there needs only that the cuts lie $`o(M)`$ blocks from the origin, that $`J`$ exceeds $`R_0`$ by an unbounded factor, and that the cuts are much farther than $`J`$ from the origin. After shifting each polynomial to the corresponding cut, earlier terms beyond $`J`$ have negative horizontal weight even after multiplication by the width matrix. The last $`J`$ terms agree in the two shifted expressions. The remaining difference has nonnegative horizontal weight and total weight at least $`M^{1/3}`$ by the support bound $`cM-R_0-O(M^{9/10})`$. Dividing by the minor costs at most $`2^{2R_0P+o(P)}`$, which gives (6) after restoring the omitted tails.

## 3. Finding the two cuts

We supply the scale estimates needed in [the return construction](bounded-runs.md#4-producing-the-two-positions). Use thirteen targets

```math
 D_i=P M^{1/4+i/20}\qquad(0\le i\le12).
```

At each target take the first two consecutive convergent denominators at least $`D_i`$. Both are at most $`G^2 D_i`$. If one numerator-plus-denominator is zero modulo three, select that endpoint. Otherwise the next mediant has sum zero when the residues are opposite. When they agree, replace one endpoint by the mediant so as to keep bracketing $`\theta`$. The next mediant has sum zero. These are reduced fractions from adjacent brackets. The selected vector $`(u_i,v_i)`$ therefore satisfies

```math
D_i\le v_i\le 3G^2 D_i,\qquad 3\mid u_i+v_i,
\qquad 0\lt\lvert \theta v_i-u_i\rvert\le 1/D_i .
```

The last inequality uses the other endpoint of the bracket, whose denominator is at least $`D_i`$. Each chosen fraction also gives the correct floors of $`\theta k`$ for $`1\le k\lt v_i`$, since no rational with smaller denominator intervenes.

Choose four of the thirteen with equal error sign and equal denominator modulo three. This is possible since denominators are nonzero modulo three, leaving four classes. Relabel in increasing order with indices $`1,2,3,4`$, retaining the associated targets. For each index the total absolute error of all later choices is $`O(M^{-1/20}/D_i)`$. This is smaller than half the minimum of $`\|\theta k\|_{\mathbb R/\mathbb Z}`$ over $`1\le k\le v_i`$ for large $`M`$, since (5) gives a lower bound of order at least $`1/(G^3D_i)`$ and $`G^3=M^{3/80}`$. Successive denominators also grow by a factor tending to infinity.

Write $`V_i=(u_i,v_i)`$. As in the earlier construction, use

```math
 L=V_4-V_3,\qquad L'=V_4-V_3-V_2+V_1 .
```

Their coordinates are multiples of three and their errors have opposite signs by separation. Name them $`(u_\pm,v_\pm)`$ according to those signs. The equality of the two prefix sums $`B(v_+)=B(v_-)`$ in [Section 4](bounded-runs.md#4-producing-the-two-positions) applies exactly. Namely the four original sums $`B(v_i)`$ through position $`v_i-1`$ agree by the floor property and equal residue. Subtractions and additions of smaller vectors use the identities there for $`f(y\pm k)`$, valid by the half-minimum bound just proved. This computation requires no bounded digit assumption.

The cuts are at $`(u_\pm-p,v_\pm-q)`$. Their residuals in the block decomposition are $`h+O(1/(P M^{1/4}))`$ with corrections of opposite signs. They are block starts since the residuals are in $`[0,h+l)`$ and both coordinates in the unimodular block basis are positive, by $`v_\pm\asymp v_4`$ and $`h,l\asymp1/P`$. The block indices are comparable to $`v_4/P`$, between constant multiples of $`M^{1/4}`$ and $`M^{17/20}G^2=M^{7/8}`$. These lie inside the cut range for (6). For fixed $`M`$ pass to a subsequence on which the positions and sign and residue class are fixed.

In units of $`h+l`$, the two residuals differ from $`1-\xi`$ by $`O(M^{-1/4})`$. At the preceding $`J+1`$ steps, the unperturbed points are at distance $`\gg 1/(G(J+2))`$ from both coding boundaries by (5) for $`\xi_0`$ and convergence for fixed $`M`$. This dominates the perturbations. Hence the preceding block types agree. To recover the prefix sums in those states from the common value of $`B(v_\pm)`$, the backward comparisons use $`f(v_\pm-k)`$ with $`1\le k=O(JP)`$. By (5) for $`\theta`$, the relevant distances are $`\gg1/(GJP)`$, again larger than both errors. Thus the preceding $`J`$ states match, including the preceding type and coordinate residues. This proves the hypotheses of (6).

Finally [the local separation calculation](bounded-runs.md#5-separating-the-sums) gives a lower bound $`2^{-P}/20`$ on the same absolute value. Its grid comparisons for negative offsets require just $`k=O(P)`$ and are covered by (5). The two possible finite sums for nonnegative offsets through weight denominator 1024 are $`187/1458`$ and $`-2015/31104`$, with omitted mass less than $`1/100`$. Nothing in the calculation uses comparability of the four original returns, only the matching residues and sums and the opposite small errors just established. The lower bound contradicts (6) for large $`P`$. This proves (1).

## 4. Scope and checks

For an example of the difference between (1) and bounded runs, start the continued fraction with $`[1;1,1,2,2,2]`$, giving $`46/29`$. Append the pairs

```math
 (2^{v_2(j)},3),\qquad j=1,2,\ldots ,
```

where $`v_2(j)`$ is the exponent of two in $`j`$. The slope is between $`19/12`$ and $`8/5`$. For every fixed digit bound, larger digits occur with bounded gaps, by using multiples of a fixed power of two. Yet the average of the logarithms on the initial windows stays bounded, since $`\sum_{j\le n} v_2(j)\le n`$. Theorem (1) gives transcendence of the auxiliary sum for this order. The unbounded digits follow exceptional convergents because $`3\mid46+29`$ and the second digit of each pair is 3. Each first digit is at most $`j`$, so also at most a constant times the sum of the preceding digits.

The argument still allows the digit pattern with the same initial segment and pairs $`(j,3)`$ instead. It satisfies (1), has bounded next digits after nonexceptional convergents and has bounded ratio of a digit to the cumulative sum of the previous ones. We have no argument that excludes all such growth patterns for $`\log_2 3`$.

Run `python3 check_windows.py` in this directory for the finite checks, including the mark recursion and the selection of exceptional mediants. The [earlier checker](check_bounded_runs.py) computes the two local sums and tests the return identities. Neither check determines the digit growth of the logarithm ratio.

[Sources for the original density and earlier work](SOURCES.md) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1362)
