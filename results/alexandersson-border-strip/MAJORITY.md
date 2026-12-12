# Schur coefficients for every pair of large diagrams

**Theorem.** For every sufficiently large $n$, simultaneously for all $\lambda,\nu\vdash n$,

```math
C_{\lambda,\nu}=[s_\nu]\sum_{\mu\vdash n} b_\lambda(\mu)p_\mu
\ \ge\ f^\lambda f^\nu/250 .
```

The starting size is ineffective. In particular this leaves a finite, unspecified set of degrees to settle for [Alexandersson’s question](https://mathoverflow.net/questions/353150/schur-positive-expression-involving-border-strip-tableaux). The proof uses exact certificates for [the size-22 polynomials](tall.py) and [the compact parameter region](majority.py).

## Reduction

Suppose there are violations with $n\to\infty$. Pass to subsequences with convergent row and column proportions and use [the character estimates and notation](PROOF.md#setup). Transpose the input $\lambda$ as needed so that $\lambda_1\ge\lambda'_1$. This preserves the unsigned counts. Put $\alpha=\lim\lambda_1/n$ and $\beta=\lim\nu'_1/n$.

The [first theorem](PROOF.md) and [the 70 percent theorem](TALL.md) allow us to assume $\alpha\ge7/10$ and $\beta\ge2/3$. The [uniform asymptotic and its consequence](EDGE.md) exclude $\alpha=1$, including the joint endpoint $\alpha=\beta=1$. For $\alpha\lt1$ the commutator estimate still gives exponential domination in the support size. By [the restriction formula](TALL.md#limit-and-restriction), the normalized coefficient tends to

```math
S=\sum_\pi w(\pi)\prod_{j\in\pi}q_j,\qquad
w(\pi)=\sum_{\lambda\vdash |\pi|}b_\lambda(\pi)s_\lambda(P).
```

Here $\pi$ runs over partitions with parts at least two, including the empty partition. In finite sums we reuse $\lambda$ as a dummy shape. The power sums $P_j$ and $q_j$ come from the input and the index respectively. In particular $q_j$ has sign $(-1)^{j-1}$. We prove $S>1/250$.

## The bead estimate

This part works for any $1/2\lt\alpha\lt1$. Put $\delta=1-\alpha$, $x=\delta/\alpha$. Write $P=\alpha+\Gamma$ in alphabet notation, meaning $P_j=\alpha^j+\Gamma_j$ for each $j$. The residual specialization $\Gamma$ has nonnegative Schur functions and total mass $\Gamma_1=\delta$. Indeed, remove the first row of each input shape and apply the same limiting character formula to the remaining shapes. Scaling the power sums of these normalized limits by $\delta^j$ gives $\Gamma_j$.

Use $s=|\pi|$ and $\sigma\vdash u$. Let $B_\sigma(\pi)$ count all paths of strips of lengths $\pi$ ending at a shape $\lambda$ for which $\lambda/\sigma$ is a horizontal strip, possibly empty. Sum over such endpoints. By the Schur branching identity for one additional variable,

```math
w(\pi)=\alpha^s\sum_{u\ge0} x^u
\sum_{\sigma\vdash u} s_\sigma(\Gamma/\delta) B_\sigma(\pi).
\tag{1}
```

We use $`s_\sigma(\Gamma/\delta)=\delta^{-u}s_\sigma(\Gamma)`$. Terms with $u>s$ vanish. Equivalently, the branching identity follows by giving the new variable the last position in the tableau alphabet.

Write $F_\tau(c,\rho)$ for the number of ways to start at a column of $c$ boxes and add strips of lengths $\rho$ to reach $\tau$. In particular $c+|\rho|=|\tau|$ is necessary. Define

```math
L_\sigma(\rho)=
\sum_{\tau:\ \sigma/\tau\ \mathrm{horizontal}}
\sum_{c\ge0}F_\tau(c,\rho),\qquad
A_\sigma(\pi)=\sum_{J}L_\sigma(\pi_J),
```

where $J$ runs over subsets of the positions, including separate positions for repeated parts, with order preserved. We claim

```math
0\le B_\sigma(\pi)\le A_\sigma(\pi),\qquad
B_\sigma(\pi)=A_\sigma(\pi)\quad\text{if }\pi_1>u.
\tag{2}
```

Represent a partition $\lambda$ by beads at $\lambda_i-i$, $i\ge1$. They start at the negative integers. A strip of length $j$ moves one bead to a vacant site $j$ units to the right, as in [the beta-number description](ESTIMATES.md#from-an-unsigned-count-to-restriction-of-characters). Distinguish the bead that finishes rightmost, and suppose it starts at $-1-c$. Delete this bead from the whole history and shift all remaining positions right by one. The initial partition is now a column of height $c$. The remaining moves form the sublist $\pi_J$, ending at $\tau=(\lambda_2,\lambda_3,\ldots)$. Horizontal interlacing gives $\sigma/\tau$ horizontal. We can reconstruct every deleted move from $J$ and $c$, proving the upper bound.

Conversely, suppose $K=\pi_1>u$. The first move must be deleted since $|\pi_J|\le u$. In the shifted coordinates the distinguished bead starts at $-c$ and its first jump takes it to $K-c$. At every stage all other beads are at most $\tau_1-1$ (take $\tau_1=0$ for an empty shape). If $c\ge1$, then $\tau$ and $\sigma$ contain a column of height $c$, so $\sigma_1\le u-c+1$. For $c=0$ use $\sigma_1\le u$. Hence $K-c\ge\sigma_1\ge\tau_1$. No collision can occur, and the final top row is long enough to interlace $\sigma$. This proves (2).

Let $\widetilde w$ be (1) with $A$ in place of $B$, keeping **all** residual degrees $u$. Define the complete and elementary series at $1/\alpha$ by

```math
H=\sum_{h\ge0}h_h(\Gamma)\alpha^{-h},\qquad
E=\sum_{c\ge0}e_c(\Gamma)\alpha^{-c}.
```

They converge since each symmetric function of degree $i$ here is bounded by $\delta^i$. Pieri sums the horizontal strips in $L_\sigma$ to a factor $H$. Refining the strips of a fixed $\rho$ by deterministic standard fillings gives

```math
\sum_{\tau} F_\tau(c,\rho)s_\tau(\Gamma)
\le e_c(\Gamma)\delta^{|\rho|}.
```

Indeed, the right side counts all singleton continuations by Pieri. Thus

```math
w(\pi)\le\widetilde w(\pi)\le HE\prod_{j\in\pi}(\alpha^j+\delta^j),
\qquad
1\le HE=\exp\left(2\sum_{i\ {\rm odd}}\frac{\Gamma_i}{i\alpha^i}\right)
\le\frac{1+x}{1-x}=\frac1{2\alpha-1}.
\tag{3}
```

Use $0\le\Gamma_i\le\delta^i$ for odd $i$. This proves the bead estimate used in [the 70 percent proof](TALL.md). It also justifies absolute convergence in all the untruncated marked sums below, since $\alpha^j+\delta^j\lt1$ for $j\ge2$ and their sum is finite.

## Summing the marked positions

Now assume $\alpha\ge7/10$. Put

```math
z_j=\alpha^j q_j,\qquad
t=\alpha\beta,\qquad
Y=\alpha\sqrt{\beta^2+(1-\beta)^2},\qquad
y=\alpha\sqrt{2\beta-1}.
```

For $j\ge2$ we have $y^j\le|z_j|\le Y^j$. Indeed the upper bound is the norm inequality for the two masses $t,\alpha-t$. For the lower bound use $t^j-(\alpha-t)^j\ge(t^2-(\alpha-t)^2)^{j/2}$. Also $z_j\ge t^j$ for odd $j$.

Let $\widetilde S$ use $\widetilde w$ in place of $w$. Define $`\Phi=\prod_{j\ge2}(1-z_j)^{-1}`$. For a fixed sublist $\rho$ of marked positions, choosing $h$ of $m$ positions of a given length gives $\binom mh$ possibilities. Summing $z_j^m\binom mh$ over $m\ge h$ gives $(1-z_j)^{-1}(z_j/(1-z_j))^h$. Therefore

```math
\widetilde S=H\Phi\sum_{c,\rho}
\alpha^{-c-|\rho|}
\sum_{\tau}F_\tau(c,\rho)s_\tau(\Gamma)
\prod_{j\in\rho}\frac{z_j}{1-z_j}.
```

The empty $\rho$ gives $HE\Phi$. Relative to this, the magnitude of a sublist is at most the product of $x^j|z_j|/(1-z_j)$ over its parts by (3) and its refinement argument. For $e=xY$ the sums of the individual bounds for even and odd parts are at most

```math
V=\frac{e^2}{1+t^2}+\frac{e^4}{1-e^2},\qquad
W=\frac{e^3}{(1-e^2)(1-Y^3)} .
```

For the first term,
$`x^2|z_2|/(1+|z_2|)\le x^2Y^2/(1+Y^2)\le e^2/(1+t^2)`$
by monotonicity. We have $e\le\min(3/10,1-Y)$, since $Y\le\alpha$. In particular $V,W\lt1$. Every negative sublist contains an even part. Overcount by separate ordered lists of even and odd parts, with the former nonempty. This gives

```math
\widetilde S\ge HE\Phi g,\qquad
g=1-\frac{V}{(1-V)(1-W)}.
\tag{4}
```

## The discrepancy

For $\sigma\vdash u$ define $D_\sigma=A_\sigma-B_\sigma$ as a function of $\pi$. By (2) this is nonnegative and vanishes on nonempty lists with largest part greater than $u$. Write $z_\pi=\prod_{j\in\pi}z_j$. The discrepancy at the empty list in $\widetilde S-S$ is exactly $HE-1$. For $u=0,1$ there is no discrepancy on nonempty lists. Since $`\sum_{\sigma\vdash u} f^\sigma s_\sigma(\Gamma/\delta)=1`$, we have

```math
S\ge 1+HE(\Phi g-1)-\sum_{u\ge2} x^u d_u,
\quad
d_u=\max\left(0,\max_{\sigma\vdash u}
\frac{1}{f^\sigma}\sum_{\substack{\pi\ne\varnothing\\2\le \pi_j\le u}}
 z_\pi D_\sigma(\pi)\right).
\tag{5}
```

Here and below the list condition applies to every part. We give explicit majorants.

**All residual sizes.** We have $L_\sigma(\rho)\le (u-|\rho|+1)f^\sigma$ for $|\rho|\le u$, and zero otherwise. For fixed $c$ refine the initial column and strips and then complete the horizontal strip in a fixed order. From the resulting standard filling and the lengths one recovers $\tau$ and the original filling. There are at most $u-|\rho|+1$ choices of $c$.

Discard negative terms and replace $D_\sigma$ by $A_\sigma$ for positive ones. Introduce a variable $v$ recording marked size and take the coefficient of degree $u$ after multiplying by $(1-v)^{-2}$. This implements the preceding bound. To select the lists of positive sign, take the average over the two choices $r_j=Y^j$ and $r_j=(-1)^{j-1}Y^j$ simultaneously for all $j$. We obtain

```math
d_u\ \le\ C_u(Y)=
\mathop{\mathrm{avg}}_r [v^u]\frac1{(1-v)^2}
\prod_{j=2}^u\frac1{1-r_j(1+v^j)} .
\tag{6}
```

The positive projection includes the empty list, a permissible overcount. The result increases with $Y$ by the original unsigned sum.

**Small residual sizes.** For $2\le u\le8$ the calculation can use the exact $L_\sigma$ instead. For the two choices of $r$ define

```math
U_\sigma(Y)=
\mathop{\mathrm{avg}}_r
\left(\prod_{j=2}^u\frac1{1-r_j}\right)
\sum_{\rho}L_\sigma(\rho)
\prod_{j\in\rho}\frac{r_j}{1-r_j}
-L_\sigma(\varnothing).
```

The average applies to the product times the sum. This counts $A_\sigma$ on all nonempty positive lists at weights $Y^j$. Subtract the following corrections for every nonempty list of size at most 16 with parts in $[2,u]$,

```math
J_\sigma(y)=\sum_\pi y^{|\pi|}
\begin{cases}
 B_\sigma(\pi), & |\pi|-\ell(\pi)\ \text{even},
\\ D_\sigma(\pi), & |\pi|-\ell(\pi)\ \text{odd}.
\end{cases}
```

For positive lists this removes part of the overcount, and for negative lists it retains part of the actual negative contribution. Thus an upper bound on $d_u$ is the maximum of zero and the ratios $(U_\sigma(Y)-J_\sigma(y))/f^\sigma$.

**Large residual sizes.** With $0<R\lt1$ such that all $F_j=1-Y^j(1+R^j)>0$, use just the all-positive choice in (6) and evaluate at $R$. Then

```math
x^u d_u\le (x/R)^u(1-R)^{-2}\prod_{j=2}^u F_j^{-1}.
\tag{7}
```

For $u\ge25$ these bounds sum to at most the bound for $25$ divided by $1-x/(RF_{26})$ whenever this denominator is positive. Indeed $F_j$ increases with $j$.

## The compact calculation

For $t\lt31/32$, $Y\le97/100$. This follows by maximizing $t^2+(1-t)^2$ over $7/15\le t\le31/32$. The following finite lower bound suffices.

```math
\Phi\ge
\left(\prod_{\substack{2\le j\le18\\ j\ {\rm even}}}(1+Y^j)
\prod_{\substack{3\le j\le17\\ j\ {\rm odd}}}(1-t^j)\right)^{-1}.
```

For each omitted odd $j$ and the following even $j+1$, we have $|z_{j+1}|\le z_j$ by the power sums of the index. The product of their two reciprocal factors is at least one.

Here are the details of the [rational certificate](majority.py). On a rectangle $[a,A]\times[b,B]$ in $(\alpha,\beta)$, use $ab$ for the lower bound on $t$, $(1-a)/a$ for the upper bound on $x$, the lower left corner for $y$ and the upper right for $Y$. Round $y$ down to a multiple of $1/2000$ and round $Y$ to the next multiple, capped at $97/100$. Use the minimum of $3/10$, the product of the bounds on $x,Y$, and $1-ab$ to bound $e$ from above.

* Evaluate the last display and (4) with those bounds. Require positive lower bounds. In (5), use $HE\le1/(2a-1)$ when the bound for $\Phi g$ is below one, and $HE\ge1$ otherwise.
* In (7) use $R$ equal to $\sqrt{3(1-Y)/2}$ rounded down to a multiple of $1/2000$ with $Y$ replaced by its upper bound. Require all denominators positive.
* For sizes 2 through 24 use (6), multiplying each new factor into the truncated power series and reading coefficient $u$ after factor $u$. If needed use the small-size correction in place of (6) through size eight. The routines `actual` and `initial` enumerate horizontal strips by interlacing. They count ordinary and skew paths by beta-number moves.
* If the bounds do not certify $S>1/100$, bisect, alternating the two coordinates. Skip rectangles with $ab\ge31/32$, which the argument below covers. Starting with $[7/10,1]\times[2/3,1]$ gives 131 terminal rectangles at maximum depth 12. The program uses exact fractions and integer square roots and fails if depth 16 is insufficient.

## The corner near one

Suppose $t\ge31/32$ and set $\eta=1-Y$, so $0\lt\eta\le1/32$. We have

```math
\eta\le1-t\le\eta/t,\qquad x\le\eta/Y.
```

Indeed $Y^2\le t^2+(1-t)^2$ gives $\eta(1+Y)\ge2t(1-t)$. For even $j$ the magnitude of $z_j$ is at most $t^j+(1-t)^j$. For odd $j$ we still use $z_j\ge t^j$. Thus with $D$ as in [the uniform asymptotic](EDGE.md),

```math
\Phi\ge (1-t)D(t)\exp\left(-\frac{(1-t)^2}{1-(1-t)^2}\right)
\ge\eta\exp\left(\frac{3}{10\eta}-\frac1{100}\right).
```

Here $\log(1+v)\ge 2v/3$ on $[0,1]$ by concavity. Sum over odd powers of $t$ to get $`\log D(t)\ge 2t/(3(1-t^2))\ge3/(10\eta)`$. The bounds in (4) give $g\ge 17/20$, using $e\le\eta$ and $1-Y^3\ge\eta$.

Take $R=\sqrt\eta$ in (7). Since $Y^j\le1/(1+j\eta)$,

```math
F_j^{-1}\le
\left(1+\frac1{j\eta}\right)
\left(1-\frac{\eta^{(j-2)/2}}j\right)^{-1}.
```

The second factors multiply to less than three since the subtracted quantities sum to at most $1/(2(1-\sqrt\eta))\lt 2/3$. Including $(1-R)^{-2}$ costs less than five in total. With $v=x/R\le(32/31)\sqrt\eta\le1/5$, the generalized binomial series gives

```math
\sum_{u\ge2} x^u d_u
\le5\sum_{u\ge1}v^u\prod_{j=2}^u
\left(1+\frac1{j\eta}\right)
\le5\eta(1-v)^{-1-1/\eta}
\le5\eta\exp\left(\frac4{3\sqrt\eta}\right).
```

For the middle inequality restore the missing $j=1$ factor and include the constant term. For the last use $-\log(1-v)\le v/(1-v)$.

Finally $`3/(10\eta)-1/100-4/(3\sqrt\eta)>2`$, by checking at $1/\sqrt\eta=\sqrt{32}$ and increasing that variable. Since $(17/20)\exp(2)>6$, we have $\Phi g>6\eta\exp(4/(3\sqrt\eta))$. The quantity $\eta\exp(4/(3\sqrt\eta))$ exceeds $1/2$ by the quadratic term of the exponential series. Hence $\Phi g>1$, and (5) gives $S>1/2$. This excludes the final case and proves the theorem.
