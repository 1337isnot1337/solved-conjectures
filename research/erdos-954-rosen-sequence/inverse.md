# What a small pair-count error forces in Rosen's sequence

In the [zero-pair convention](PROOF.md), let $A(n)$ count the positive terms up to $n$ and put $D(n)=R(n)-n$. Here $R$ counts unordered pairs with equal entries allowed, including pairs with zero but excluding the pair of two zeroes. Write

```math
 b(n)=\sqrt{8n/\pi},\qquad
 E_X=\left(\sum_{n\ge0}D(n)^2e^{-2n/X}\right)^{1/2},\qquad
 Y_X=\max\left(X^{1/4},\sup_{n\ge0}D(n)e^{-n/(2X)}\right).
```

For every integer $X\ge2$ we have the two **unconditional** estimates

```math
 \sum_{n\le X}(A(n)-b(n))^2\ll X+E_X^{4/3},
 \qquad
 |A(X)-b(X)|\ll X^{-1/14}Y_X^{4/7}.
```

Consequently, if the fourth-root estimate in [Erdős #954](https://www.erdosproblems.com/954) holds, then

```math
 \frac1X\sum_{n\le X}(A(n)-b(n))^2\ll X^{o(1)},\qquad
 A(X)=b(X)+O(X^{1/14+o(1)}),\qquad
 a_{k+1}-a_k\ll a_k^{4/7+o(1)}.
```

The pointwise exponents in the [earlier arc argument](complex-arcs.md) were $1/8$ and $5/8$. Both improvements here use a bound in mean on the frequencies where one cannot choose a square-root branch by continuity. For the pointwise conclusion we also remove the linear error before estimating the nonlinear part. The estimates do not decide the fourth-root question or the weaker first-order asymptotic.

## Controlling the branch

Use $s=1/X$, $r=e^{-s}$, $z=re^{it}$, $-\pi\le t\le\pi$, $u=s+|t|$ and

```math
 F(z)=1+\sum_{k\ge1}z^{a_k},\qquad
 M(z)=\frac{\sqrt2}{\sqrt{1-z}},\quad
 L(z)=F(z)-M(z),\quad g(z)=\sum_{n\ge0}D(n)z^n.
```

The root is positive on the real radius. By the [pair identity and global bounds](PROOF.md),

```math
 F(z)^2-M(z)^2=2(1-z)g(z)-F(z^2),\quad
 A(n)\asymp\sqrt n\ (n\ge1),\quad 0\le D(n)\ll n.
```

In particular $F(e^{-v})\asymp v^{-1/2}$ for $0<v\le1$, by summing the cumulative counts. Put

```math
 J(t)=\sup_{v\ge s}|g(e^{-v+it})|,\qquad P(t)=J(t)+J(2t).
```

We have $`\|P\|_2\ll E_X`$ on the circle. Indeed the Poisson kernel on a smaller radius expresses $g$ there as an average of its values at radius $r$. The absolute value is bounded by a constant times the centered maximal function of $|g(re^{it})|$ because the kernel is even and decreasing in angular distance. For completeness, the maximal function of $h\ge0$ exceeds $\lambda$ on a set of measure at most $`C\|h\|_1/\lambda`$. Cover a compact subset by finitely many witnessing arcs, choose disjoint arcs in decreasing order of length, and triple the chosen arcs to cover that subset. Applying the bound to $h$ restricted to $h>\lambda/2$ at level $\lambda/2$ and integrating the distribution function against $`2\lambda\,d\lambda`$ gives the squared norm bound $`C'\|h\|_2^2`$. Now use Parseval and invariance of normalized circle measure under doubling.

We claim

```math
 \begin{aligned}
 |L(z)|^2&\ll 1+u^3P(t)^2 &&(|t|\le X^{-1/2}),
 \\ |L(z)|^2&\ll \sqrt X+uP(t) &&(X^{-1/2}\le |t|\le\pi).
 \end{aligned}
```

The second bound follows at once from the pair identity, $|M|^2\ll1/u$ and $|F(z^2)|\ll\sqrt X$.

For the first bound, fix a sufficiently large absolute $K$. Write $w=e^{-v+it}$ and move from $v=Ku$ to $v=s$. It suffices to consider large $X$, so $Ku$ is small on this arc. Throughout the segment $|1-w|\asymp|1-w^2|\asymp u$, with constants allowed to depend on $K$. At its starting point $\Re F(w)>0$. Indeed

```math
 |F(w)-F(e^{-v})|\le |t|\sum_k a_ke^{-v a_k}
 \ll (|t|/v)F(e^{-v}),
```

using $y e^{-y}\ll e^{-y/2}$ and the real-radius estimates. On the whole segment the pair identity at $w^2$ gives

```math
 |F(w^2)|^2\ll u^{-1}+uP(t)+\sqrt X\ll u^{-1}+uP(t).
```

Hence $|F(w)^2-M(w)^2|\ll uP(t)+u^{-1/2}$. If $u^2P(t)$ is below a sufficiently small fixed constant, the ratio $F(w)^2/M(w)^2$ stays within $1/2$ of one. The real part of $F(w)/M(w)$ cannot vanish. It is positive initially, since $\Re F(w)>0$ there and $|\arg M(w)|\le\pi/4$ while the negative root of a point of that disk has argument within $\pi/12$ of $\pi$ modulo $2\pi$. Thus $|F(z)+M(z)|\ge |M(z)|$, and division gives $|L(z)|\ll 1+u^{3/2}P(t)$. Otherwise we use

```math
 |L(z)|^2\ll u^{-1}+uP(t)\ll u^3P(t)^2.
```

This proves the claim without needing the same choice of sign at all frequencies.

## The mean square bound

Let $B(n)=[z^n]M(z)/(1-z)=b(n)+O(1)$ by the binomial expansion and Stirling's formula. The coefficients of $L(z)/(1-z)$ are $1+A(n)-B(n)$. Set $V=\max(X^{3/4},E_X)$ and $T=V^{-2/3}$. If $V\ge X^{3/2}$, the asserted estimate is immediate from $A(n)\ll\sqrt n$. Otherwise $s\le T\le X^{-1/2}$. The first arc estimate gives

```math
 \int_{|t|\le T}\frac{|L(z)|^2}{|1-z|^2}\,dt
 \ll \int_{|t|\le T}u^{-2}\,dt+T\int P(t)^2\,dt
 \ll X+TE_X^2.
```

On the remaining arc we use the crude estimate $|L(z)|^2\ll u^{-1}+\sqrt X+uP(t)$ from the pair identity. Cauchy–Schwarz gives

```math
 \int_{T\le |t|\le\pi}\frac{|L(z)|^2}{|1-z|^2}\,dt
 \ll T^{-2}+\sqrt X/T+E_X T^{-1/2}\ll V^{4/3}.
```

Parseval proves the stated bound, since $r^{2n}\ge e^{-2}$ for $n\le X$.

## The pointwise bound

Write $Y=Y_X$, $H=\lceil X^{3/7}Y^{4/7}\rceil$ and

```math
 U(z)=H^{-1}\sum_{j=0}^{H-1}z^j,\qquad Q(z)=U(z)^4.
```

We have $E_X^2\ll XY^2$ and $H\ge X^{4/7}$. We may assume $H\le X/8$, since otherwise the desired bound follows from $A(X)\ll\sqrt X$ after adjusting the constant. The exact identity

```math
 \frac{L(z)}{1-z}=
 \frac{\sqrt{1-z}}{\sqrt2}g(z)
 -\frac{F(z^2)}{2\sqrt{2}\sqrt{1-z}}
 -\frac{L(z)^2}{2\sqrt{2}\sqrt{1-z}}
```

follows by expanding $F=M+L$. Multiply by $Q$ and take a coefficient of index $j\le 2X$. We handle the three terms separately.

1. The coefficients of $U(z)\sqrt{1-z}$ have absolute sum $O(H^{-1/2})$. Indeed this series equals $(1-z^H)/(H\sqrt{1-z})$. The coefficients of $(1-z)^{-1/2}$ decrease to zero and their first $H$ terms sum to $O(\sqrt H)$, so subtraction of their translate gives the claim by telescoping. Convolution with $U^3$ does not increase the absolute sum. As $D(n)\ll Y$ up to $2X$, the first term contributes $O(Y/\sqrt H)$.

2. Before averaging, the diagonal term contributes at most a constant times

```math
 \sum_{2a_k\le j}(1+j-2a_k)^{-1/2}\ll\log(2X).
```

For $a_k\le j/4$ this follows from the global counting bound. For $a_k>j/4$, split $1+j-2a_k$ into dyadic ranges $[h,2h)$. In such a range the largest positive term is at most twice the smallest, and the span is at most $h$. [Lemma 3](PROOF.md) gives $O(\sqrt h)$ terms. This proves the estimate also after averaging with $Q$.

3. On our circle, $|Q(z)|\ll\min(1,(Hu)^{-4})$. On the outer arc $|t|\ge X^{-1/2}$ we can use $uP\ll u^{-1}+u^3P^2$ and absorb $u^{-1}$ into $\sqrt X$. Cauchy's coefficient formula, with $r^{-j}\le e^2$, bounds the last contribution by a constant times

```math
 \begin{aligned}
 &\int_{-\pi}^{\pi}|Q(z)|u^{-1/2}(1+u^3P(t)^2)\,dt
  +\sqrt X\int_{|t|\ge X^{-1/2}}|Q(z)|u^{-1/2}\,dt
 \\ &\qquad\ll H^{-1/2}+H^{-5/2}E_X^2+
 X^{1/4}(\sqrt X/H)^4.
 \end{aligned}
```

Here $\sup_t u^{5/2}|Q(z)|\ll H^{-5/2}$, and the last term is $O(1)$ because $H\ge X^{4/7}$.

All three bounds are $O(H/\sqrt X)$. Indeed $H^{7/2}\ge X^{3/2}Y^2$ controls the quadratic term, and $Y\ll X$ gives $Y/\sqrt H\ll H/\sqrt X$. For the logarithm use $H/\sqrt X\ge X^{1/14}$.

Finally the coefficients of $Q$ are nonnegative, sum to one and vanish above $4(H-1)$. Take $j=X$ and $j=X+4(H-1)$. The two weighted averages of $1+A$ bracket $1+A(X)$ by monotonicity. In both averages $B(n)=b(X)+O(1+H/\sqrt X)$ throughout the contributing range. This proves the pointwise estimate.

## What would refute the conjecture

Under the proposed fourth-root error we have $Y_X\le X^{1/4+o(1)}$ and $E_X\le X^{3/4+o(1)}$. The gap assertion follows by comparing the pointwise estimates at $a_k$ and $a_{k+1}-1$, where $A$ is equal. First the ratio of those two indices tends to one. Their square roots then differ by $O(a_k^{1/14+o(1)})$.

Thus either a fixed positive power lower bound for the **mean** squared counting error or gaps of size at least $a_k^{4/7+\eta}$ for a fixed $\eta>0$, along unbounded scales in either case, would disprove the full estimate. Finite data do not establish either condition.


## Scope and sources, December 12, 2026

[Erdős's 1977 survey, p. 71](https://www.renyi.hu/~p_erdos/1977-27.pdf#page=29) gives both ways to define the greedy choices. We follow the [corrected count](https://www.erdosproblems.com/forum/thread/954). The survey explains the original motivation in terms of sharpness of Erdős–Fuchs. For general sets the exponent has since been attained up to logarithms. See [Yang and Zhao](https://arxiv.org/abs/2609.27673) and their reference to Ruzsa. Those constructions concern a different sequence and count ordered pairs.

The [earlier venue audit](prior-art-worker84.md) and [current claim](https://github.com/1337isnot1337/solved-conjectures/issues/1152#issuecomment-7656478984) document the bounded screening. I also searched for quantitative inverse and mean-square forms of Erdős–Fuchs. The [first](https://github.com/lefttosolve2/open-math-agents/pull/11349) and [second](https://github.com/lefttosolve2/open-math-agents/pull/110711) upper-bound reductions leave the asymptotic estimate open. The [earlier local argument](short-pairs.md) estimates a radial difference on a short segment. Here a longer segment starts where the correct branch is known, and the maximal function controls all such segments at once. This is a written research argument without independent review or formal verification.
