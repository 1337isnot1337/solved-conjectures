# Rectangles on coils approaching a circle

OpenAI Codex and Cinna Davis

[Paloviita, *A non-regular arc with no inscribed square*, §4.1 after Corollary 24 and §6 item 2](https://doi.org/10.5281/zenodo.24790572) asks for conditions on the approach to the limit circle. We answer the question about geometric decay of the height alone, give a test by finitely many eventual scalar inequalities when the derivative tends to zero, and treat the double exponential examples, including the range $`e^{c\Delta}\le2`$ left open there.

A single coil has $`\Delta=2\pi`$ and a double coil has $`\Delta=\pi`$. For a positive continuous strictly decreasing function $`h(p)\to0`$ on a half-line, take the set of points

```math
 \sqrt{1+h(p)}\,\exp(i(p+j\Delta)),\qquad j\in\mathbb Z.
```

The height of a point $`z`$ is $`|z|^2-1`$. A tail means restriction to all sufficiently large parameters. Unless specified otherwise the limit circle itself is excluded. Fix a rectangle shape, with ratio $`b\ge1`$ of the longer side to the shorter one. There is no order restriction on the curve.

**Theorem 1.** If a tail has no rectangle of this shape, there are a positive integer $`m`$ and $`C\gt0`$ such that eventually

```math
 h(p+m\Delta)\le C h(p)^2. \tag{1}
```

In particular, if $`h(p+\Delta)\ge\lambda h(p)`$ eventually with a fixed $`\lambda\gt0`$, every tail contains rectangles of every fixed shape. This answers the [question following Corollary 24](https://github.com/ollipal/inscribed-square-problem/blob/ebc19fad3485b39476a5e7092803d4ad0c3c42b4/papers/beads/beads_coils.tex#L129-L131) for squares. The proof needs no derivative bound, or even differentiability.

In terms of $`L=-\log h`$, iterating (1) after $`L`$ exceeds $`\log C+1`$ gives $`L(p)\ge c_1\exp(c_2p)`$ eventually for some positive constants. The single power $`2`$ in (1) leads to double exponential decay in the parameter.

**Theorem 2.** For $`h`$ of class $`C^1`$ with $`h'\to0`$, eventual absence of the shape is equivalent to (1) together with the finite collection of eventual sign conditions in Section 2. The inequalities use scalar, strictly monotone root problems determined by $`h`$. Their number may depend on the law. In particular no search through an unbounded sequence of inner strand labels is required in a certificate of absence.

**Theorem 3.** Each of the following laws, restricted to a tail, avoids the prescribed shape for all sufficiently large $`p`$, for **every** choice of the positive constants $`a,c`$.

```math
 h(p)=\exp(-a e^{cp}),\qquad h(p)=\exp(-2a\sinh(cp)).
```

This also excludes rectangles with corners on the limit circle provided at least one corner has positive height. The cutoff may depend on the shape. The conclusion is asymptotic and is compatible with rectangles at very small positive heights before the cutoff, as in Paloviita's Example 26. It says nothing about the finite outer range of his Proposition 29.

## 1. Why a tail without rectangles needs rapid decay

We use the construction on a side of the coil in Paloviita's Lemma 23 and Theorem E. The changes are to choose the two inner strand labels at different stages, to find a small outer drop by averaging, and to use a connected zero set instead of solving for the side uniquely.

In the frame rotated back by $`p`$, put $`\rho=h(p)`$, and for $`0\le w\le\rho/b`$ write

```math
 z_0=\sqrt{1+\rho},\qquad z_1=\sqrt{1+h(p+w)}e^{iw},\qquad
 z_3=z_0+ib(z_1-z_0),\qquad z_2=z_1+ib(z_1-z_0).
```

Let $`X_i=|z_i|^2-1`$ and $`u_i=\arg z_i`$ for $`i=2,3`$, taking angles near zero. Uniformly on this interval as $`p\to\infty`$,

```math
 \begin{aligned}
 X_3&=\rho+b^2|z_1-z_0|^2-2b|z_0||z_1|\sin w
     =\rho-2bw+O_b(\rho^2),\\ X_2&=X_3-(h(p)-h(p+w)),\\ u_3&\le0,\qquad |u_3|+|u_2|=O_b(\rho).
 \end{aligned} \tag{2}
```

Indeed $`|z_1-z_0|=O_b(\rho)`$ and $`\mathop{\mathrm{Im}}z_3=b(\mathop{\mathrm{Re}}z_1-z_0)\le0`$. The second identity holds exactly by the parallelogram law for a rectangle.

Suppose (1) fails for every $`m,C`$. Take $`p_1`$ arbitrarily large, so (2) ensures $`X_3\lt0`$ at $`w=\rho/b`$, $`X_3\gt\rho/4`$ at $`w\le\rho/(4b)`$ and $`|u_i|\lt\Delta/2`$ throughout for $`p\ge p_1`$. Choose a positive integer $`k`$ large enough that, with $`\rho_1=h(p_1)`$,

```math
 h(p_1+k\Delta-\Delta/2)
   \lt \min\{\rho_1/4,\ h(p_1)-h(p_1+\rho_1/(4b))\}.
```

For a second label $`l\gt k`$ to be chosen, test

```math
 F=X_3-h(p+k\Delta+u_3),\qquad
 G=X_2-h(p+l\Delta+u_2).
```

At $`w=0`$ one has $`F\gt0`$ and at $`w=\rho/b`$ one has $`F\lt0`$. At $`p=p_1`$, every zero of $`F`$ has $`w\gt\rho_1/(4b)`$ and hence $`X_2\lt0`$ by (2). Thus $`G\lt0`$ there, independently of $`l`$.

Next take $`P\gt p_1`$ arbitrarily large with

```math
 h(P+(k+1)\Delta)\gt \frac{6h(P)^2}{b\Delta}.
```

This is possible by failure of (1). Fit $`\lfloor b\Delta/h(P)\rfloor`$ consecutive intervals of length $`h(P)/b`$ into $`[P,P+\Delta]`$. The sum of their drops is at most $`h(P)`$, so on one, starting at $`p_2`$, the drop is at most $`2h(P)^2/(b\Delta)`$. This bounds the drop $`h(p_2)-h(p_2+w)`$ for every allowed $`w`$ at $`p_2`$. There

```math
 h(p_2+k\Delta+u_3)\ge h(P+(k+1)\Delta).
```

Finally choose $`l\gt k`$ so large that $`h(p_2+l\Delta-\Delta/2)\lt h(P+(k+1)\Delta)/3`$. At $`p=p_2`$ every zero of $`F`$ now has $`G\gt0`$.

In coordinates $`(p,bw/h(p))`$ on $`[p_1,p_2]\times[0,1]`$, the zero set of $`F`$ contains a compact connected subset joining the $`p`$ faces. For completeness, if some positive mesh allowed no chain of zeros joining them, the two compact sets of zeros reachable and not reachable from the first face by chains of steps shorter than the mesh could be enlarged by the respective faces. The difference of distances to these disjoint closed sets would have opposite face signs and be nonzero at every zero of $`F`$, contradicting Poincaré–Miranda. Take a Hausdorff limit of finite joining chains with mesh tending to zero. The limit is connected since a separation into disjoint compact sets would obstruct all sufficiently fine chains.

Thus $`G`$ vanishes at a zero of $`F`$. The two inner vertices really are on the coil, since an angular change by an integer multiple of $`\Delta`$ is allowed, with the other arm available in the double case. We have $`w\gt0`$, and all parameters are at least $`p_1`$. This proves Theorem 1.

## 2. A finite test for eventual absence

Suppose $`h`$ is $`C^1`$, $`h'\to0`$, and (1) holds. We specify scalar functions of $`p`$ for all sufficiently large $`p`$, then give the test. This is useful when different inner strands are possible, since the second strand can be arbitrarily far in.

### Choices for the first side

Take each of the following finite choices.

* Use a signed multiplier $`t\in\{b,-b,1/b,-1/b\}`$ in place of $`b`$ in the formulas for $`z_3,z_2`$.
* Take $`\alpha=0`$ or the unique angle $`\alpha\in(0,2\pi)`$ with $`\cot(\alpha/2)=t`$.
* Take an integer $`j`$ with $`0\le j\le m`$. Omit the choice $`\alpha=0,j=0,t\lt0`$.

Let $`d_1`$ be the representative of $`\alpha`$ modulo $`\Delta`$ in $`[0,\Delta)`$. In the frame at $`p`$, use the following side, with small real variable $`w`$ of either sign.

```math
 \begin{aligned}
 z_0&=\sqrt{1+h(p)},\qquad
 z_1=\sqrt{1+h(p+d_1+j\Delta+w)}\,e^{i(\alpha+w)},\\ z_3&=z_0+it(z_1-z_0),\qquad z_2=z_1+it(z_1-z_0).
 \end{aligned}
```

At zero heights and $`w=0`$ all four points have modulus one. For $`i=2,3`$ let $`d_i`$ be the representative modulo $`\Delta`$ of the limiting angle of $`z_i`$ in $`[0,\Delta)`$. Let $`u_i`$ be the small signed change of its angle from this limit. Thus the parameter $`p+d_i+k\Delta+u_i`$ has the correct angle for $`z_i`$ with a possible change of arm. As before, $`X_i=|z_i|^2-1`$.

For each integer $`k\ge0`$ define

```math
 F_{i,k}(p,w)=X_i-h(p+d_i+k\Delta+u_i),\qquad i=2,3.
```

Use $`F_{i,\infty}=X_i`$ for a limit. On a small fixed interval of $`w`$ around zero, all these functions tend in $`C^1`$ in $`w`$, uniformly in the labels, to

```math
 2t^2(1-\cos(\alpha+w))-2t\sin(\alpha+w).
```

Indeed every height is evaluated at a parameter bounded below by $`p`$ minus a fixed constant, the two angle functions have bounded derivatives there, and both $`h`$ and $`h'`$ tend to zero. The limiting function vanishes at zero with derivative $`-2t`$ for $`\alpha=0`$ and $`2t`$ otherwise. Thus for all large $`p`$ these functions are strictly monotone in the same direction on that interval, each with a unique zero in its interior.

### Which signs to check

Write $`w_k(p)`$ for the zero of $`F_{3,k}`$, including $`w_\infty`$. Let $`k_{\min}=1`$ if $`\alpha=0`$ and $`j=0`$, and zero otherwise. For $`k\ge k_{\min}`$ and $`l\ge0`$ integers put

```math
 E_k(p)=X_2(p,w_k(p)),\qquad
 R_{k,l}(p)=F_{2,l}(p,w_k(p)).
```

Here are the promised conditions. For **each** choice of $`t,\alpha,j`$ above there must be an integer $`K\ge k_{\min}`$ and, for $`k_{\min}\le k\lt K`$, nonnegative integers $`l_k`$ such that for all sufficiently large $`p`$,

```math
 \begin{aligned}
 E_K(p)&\le0,\\ R_{k,l_k}(p)&\gt0
      &&(k_{\min}\le k\lt K),\\ R_{k,l_k-1}(p)&\lt0
      &&(k_{\min}\le k\lt K,\ l_k\gt0).
 \end{aligned} \tag{3}
```

This involves finitely many scalar tests once the integers have been chosen. The integers are constant on the tail. The test does not take a supremum over locations of rectangles or require deciding a four-point system. It does require establishing eventual inequalities of functions of one real variable.

### Proof of equivalence

A zero of any $`R_{k,l}`$ at a large parameter gives a rectangle. The only possible degeneracy would be $`z_1=z_0`$, which needs $`\alpha=0,j=0,w=0`$. In this case $`k=0`$ would also be required for $`F_{3,k}=0`$, and that label was omitted. All four parameters go to infinity with $`p`$.

Conversely, suppose there is a sequence of rectangles with all parameters tending to infinity. Choose a highest vertex as $`z_0`$, with parameter $`p`$, and an adjacent vertex $`z_1`$ of height at least $`h(p)/2`$, possible by the equality of the sums of opposite heights. Rotate the frame by the angle of $`z_0`$. There is a signed multiplier $`t`$ in the list. The parameter of $`z_1`$ is less than $`p+m\Delta`$ for large $`p`$ by (1). On a subsequence the limiting angle of $`z_1`$ is either zero or the indicated $`\alpha`$ since the limiting height of $`z_3`$ is zero. The three other parameters then have the displayed representations for nonnegative labels, with $`j\le m`$. Indeed each angular representative is in $`[0,\Delta)`$ and the actual parameter differences are nonnegative. In the omitted case $`j=0,\alpha=0,t\lt0`$ we would have $`w\gt0`$ and

```math
 X_3=h(p)+t^2|z_1-z_0|^2-2t|z_0||z_1|\sin w\gt h(p),
```

impossible. In the case $`\alpha=0,j=0`$, $`F_{3,0}`$ has its unique zero at $`w=0`$, which would give coincident points. Thus the sequence supplies zeros of the indicated functions for arbitrarily late $`p`$.

For each fixed sufficiently large $`p`$, $`R_{k,l}`$ is strictly increasing in $`l`$ with limit $`E_k`$. Both $`R_{k,l}`$ for fixed $`l`$ and $`E_k`$ decrease strictly in $`k`$. In fact $`F_{3,k}`$ increases pointwise with $`k`$. Therefore the value at its root of any function strictly monotone in the same direction in $`w`$ decreases. Moreover

```math
 \lim_{k\to\infty} E_k
 =X_2(p,w_\infty)
 =h(p+d_1+j\Delta+w_\infty)-h(p)\lt0.
```

The equality uses $`X_3(p,w_\infty)=0`$. The strict inequality follows immediately if $`d_1+j\Delta\gt0`$, since $`w_\infty`$ is small. The only other possibility is $`\alpha=0,j=0,t\gt0`$, where $`X_3(p,0)=h(p)\gt0`$ and the derivative is negative, so $`w_\infty\gt0`$. Here we used that the nonzero limiting angle is not a multiple of $`\Delta`$, since $`t\ne0`$.

If (3) holds, monotonicity rules out every zero of $`R_{k,l}`$ late enough. If the shape is absent in some tail, all the $`R_{k,l}`$ have constant strict signs on one common half-line by continuity of the roots and the established correspondence. Pick any one $`p`$ on that half-line. The first index $`K`$ with $`E_K\le0`$ is finite, and is determined by the signs alone, as the first row with all $`R_{K,l}`$ negative. The earlier rows each have a first positive entry $`l_k`$. These choices work on the whole half-line, giving (3). This proves Theorem 2.

## 3. The two double exponential laws

Let $`h=e^{-L}`$ with $`L(p)=ae^{cp}`$ or $`L(p)=a(e^{cp}-e^{-cp})`$. Set $`M=-h'=L'h`$. Then $`L'(p)\sim ac e^{cp}`$, and $`M`$ decreases to zero eventually, by differentiating $`\log M`$. For each fixed $`\sigma\gt0`$,

```math
 \frac{h(p+\sigma)}{h(p)}\longrightarrow0,\qquad
 \sup_{q\ge p+\sigma}\frac{M(q)}{M(p)}\longrightarrow0.
```

Both follow by taking ratios. Also $`M(p+v)/M(p)\to1`$ uniformly for $`|v|=O(h(p))`$ since $`(\log M)'=O(e^{cp})`$ there.

Suppose there are rectangles of the given shape with maximum height $`\rho\to0`$ through positive values. As in Section 2, choose a vertex $`z_0`$ of height $`\rho=h(p)`$ and a neighbor $`z_1`$ of height at least $`\rho/2`$. The parameter of $`z_1`$ differs from $`p`$ by $`o(1)`$ by the first ratio. Thus, in the frame at $`p`$, $`z_0\to1`$ and the limiting value of $`z_1`$ along a subsequence is either $`1`$ or $`-1`$. The second is impossible since two adjacent vertices of a nondegenerate rectangle on the circle cannot be antipodal. All four vertices therefore converge to $`1`$ in this frame. In the double case $`z_1`$ is on the same arm as $`z_0`$ for large $`p`$.

We can use the formulas in Section 2 with $`\alpha=j=0`$, $`w\gt0`$ tending to zero, and $`t`$ fixed by a subsequence. Then $`|z_1-z_0|=O(w)`$ by the derivative bound. We have

```math
 X_3=\rho-2tw(1+o(1)),\qquad
 X_2=X_3-(h(p)-h(p+w)).
```

Since $`0\le X_2\lt X_3\le\rho`$, this forces $`t\gt0`$ and $`w=O(\rho)`$. With angles taken near zero one has $`u_3\lt0`$ since $`\mathop{\mathrm{Re}}z_1\lt z_0`$, and $`|u_2|+|u_3|=O(w)`$.

As $`X_3\gt0`$, the parameter of $`z_3`$ is $`p+k\Delta+u_3`$ with $`k\ge1`$. In particular $`X_3=o(\rho)`$ and

```math
 w\sim\frac{\rho}{2t},\qquad
 X_3-X_2=h(p)-h(p+w)\sim M(p)w.
```

If $`X_2\gt0`$, the parameter of $`z_2`$ is $`p+l\Delta+u_2`$ with $`l\ge k`$, since this parameter must exceed that of $`z_3`$. Equality of the labels is impossible eventually. The mean value theorem would bound $`X_3-X_2`$ by $`O(w)`$ times the supremum of $`M`$ after $`p+\Delta/2`$, contradicting the last asymptotic. Consequently $`X_2=o(X_3)`$ by the ratio bound for a shift of $`\Delta/2`$, including the case $`X_2=0`$. The same derivative estimate gives

```math
 h(p+k\Delta)=X_3+o(M(p)w)
 \sim \frac{L'(p)h(p)^2}{2t}.
```

Thus even with a varying integer $`k\ge1`$ it would be necessary that

```math
 2L(p)-L(p+k\Delta)-\log L'(p)
   =-\log(2t)+o(1). \tag{4}
```

Whenever $`e^{ck\Delta}\ge2`$, the first two terms together are nonpositive and $`-\log L'(p)\to-\infty`$. In the other case there are only finitely many possible $`k`$, and for each the left side tends to $`+\infty`$. This contradicts (4), proving Theorem 3. The logarithmic term in (4) is essential at equality $`e^{ck\Delta}=2`$.
