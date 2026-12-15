# A superlinear number of positive roots from two products of unit binomials

[Overview](README.md) · [Issue 2458](https://github.com/1337isnot1337/solved-conjectures/issues/2458) · [Audit](AUDIT.md)

The linear bound for a divisibility chain fails for arbitrary gaps, even with all binomial coefficients equal to one and no repeated factors.

## Theorem

For every sufficiently large integer $k$ and every $\epsilon>0$, there exist positive integers $a_i,b_i$ for $1\le i\le k$ such that

```math
 F(x)=\prod_{i=1}^k(1+x^{a_i})-\prod_{i=1}^k(1+x^{b_i})
```

has at least

```math
 \left(\frac{2}{\pi^2}-o(1)\right)k\log k
```

distinct positive roots. The logarithm is natural, and the error is uniform in $\epsilon$. The two products are distinct. All $2k$ exponents are distinct, the largest divided by the smallest is less than $1+\epsilon$, and the two products have the same degree. Each product has coefficients in $`\{0,1\}`$.

The construction uses two limits for each fixed $k$. High derivatives create many sign alternations. Finite differences encode a high derivative by dilations, then small integer changes of exponents implement the signed weights. Neither limit imposes a degree bound. The result excludes a linear bound in the original expression size $mkt$ even at $m=t=2$. It is compatible with a polynomial bound.

## Many alternations of a derivative

Set

```math
 g(z)=\frac{1}{1+\exp(\exp z)},\qquad
 A=\frac{\pi}{2},\qquad r_j=(2j+1)\pi,\qquad c_j=\log r_j
 \quad(j\ge0).
```

The closest rows of poles to the real axis are $c_j\pm iA$, with respective residues $\pm i/r_j$. All other poles have absolute imaginary part at least $3A$. This follows by solving $e^z=\pm i r_j$ and differentiating the denominator.

Let $n=k-1$. For large $n$, set

```math
 J=\left\lfloor\frac{\sqrt n}{(\log n)^2}\right\rfloor,
 \qquad \eta=\frac1{\log n},\qquad
 \delta_j=c_{j+1}-c_j,\qquad w_j=(1-\eta)\delta_j/2.
```

For $1\le j\le J$, use the disjoint intervals $I_j=[c_j-w_j,c_j+w_j]$. The spacings decrease and are comparable to $1/j$. For any $t\in I_j$, the circle about $t$ of radius

```math
 R_j=\sqrt{A^2+\delta_j^2/4}
```

encloses precisely the pair $c_j\pm iA$. Indeed, each has horizontal displacement at most $(1-\eta)\delta_j/2$, and every other pole in these two rows has displacement at least $(1+\eta)\delta_j/2$. Comparing squared radii shows that the circle has distance at least $C\eta\delta_j^2$ from every pole for an absolute $C>0$. For the outer poles use the radius at the minimum allowed displacement, and note that all $R_j$ are less than $2A$.

On this circle $|g|=O(1/(\eta\delta_j^2))$ uniformly. To see this, put $u=1+\exp(\exp z)$. If $|u|<1/2$, then $e^z=i(2l+1)\pi+\log(1-u)$ for some integer $l$, with $|\log(1-u)|\le2|u|$. Factoring out the odd imaginary multiple of $\pi$ and taking a second logarithm shows that $z$ is within $4|u|/\pi$ of some pole, allowing all branches. If $|u|\ge1/2$ the bound is immediate.

Write $c_j+iA-t=\rho e^{i\theta}$ with $0<\theta<\pi$. The residue theorem applied to $g(z)/(z-t)^{n+1}$ gives

```math
 \frac{g^{(n)}(t)}{n!}
 =-\frac{2\sin((n+1)\theta)}{r_j\rho^{n+1}}
  +O\left(\frac{R_j^{-n}}{\eta\delta_j^2}\right).
```

After multiplication by $r_j\rho^{n+1}$ the error is $o(1)$ uniformly in the intervals. Indeed $R_j^2-\rho^2\ge\eta\delta_j^2/4$, so it is bounded in absolute value by

```math
 C_1\frac{J^3}{\eta}\exp(-C_2 n\eta/J^2)
```

for absolute positive constants. Here $n\eta/J^2\ge(\log n)^3$.

As $t$ increases along $I_j$, the angle increases by $2\arctan(w_j/A)$. Take the ordered points there with $(n+1)\theta$ an odd multiple of $\pi/2$. At these points the sine alternates between $1$ and $-1$ and controls the derivative's sign. The number of disjoint open intervals between successive opposite signs, counted separately in each $I_j$, is at least

```math
 \frac{n+1}{\pi}\sum_{j=1}^J 2\arctan(w_j/A)-2J
 =\left(\frac1{\pi^2}+o(1)\right)n\log n.
```

Indeed the sum of angles is $(1-\eta)(c_{J+1}-c_1)/A+O(1)$ since the sum of the cubes of the spacings is bounded. Also $c_{J+1}=\tfrac12\log n+o(\log n)$.

## Realizing the signs with integers

Fix $n$ and the resulting finite list of test points. Put

```math
 C_i=(-1)^{n-i}\binom ni,\qquad
 h=\log(1+1/M),\qquad
 D_i=M^{n-i}(M+1)^i\quad(0\le i\le n).
```

For all sufficiently large positive integers $M$, the sum $\sum_i C_i g(t+ih)$ has the derivative's sign at every test point. After division by $h^n$ this is the ordinary forward difference quotient converging to $g^{(n)}(t)$. Choose such an $M$ also satisfying $(1+1/M)^n<1+\epsilon$.

Now set $b_{i+1}=L D_i$ and $a_{i+1}=L D_i+C_i$ with $L$ a large positive integer. For each test point take $x=\exp(-e^t/(LM^n))\in(0,1)$. Then

```math
 -\frac{LM^n}{e^t}
 \log\left(\frac{\prod_i(1+x^{LD_i+C_i})}{\prod_i(1+x^{LD_i})}\right)
 \longrightarrow \sum_{i=0}^n C_i g(t+ih)
 \qquad (L\to\infty).
```

Indeed $x^{LD_i}=\exp(-e^{t+ih})$ is fixed, and differentiating $\log(1+x^{LD_i}e^v)$ in $v$ at zero gives $g(t+ih)$. Here $ih$ denotes the integer index times the real step. Taking $L$ large preserves all required signs, with a simultaneous sign reversal for $F$. The evaluation map in $t$ is strictly decreasing, so the disjoint intervals yield distinct roots in $(0,1)$. In particular $F$ is nonzero.

The two degrees agree since $\sum_i C_i=0$. Each product is reciprocal, so inversion supplies just as many distinct roots above one. This proves the claimed constant since $n=k-1$.

For sufficiently large $L$ all exponents are positive and distinct by strict increase of the $D_i$ and nonvanishing of each $C_i$. The ratio constraint persists by the strict margin at the choice of $M$. Finally, distinct subsets of the $D_i$ have distinct sums. A collision would give a nonzero polynomial with coefficients in $`\{-1,0,1\}`$ vanishing at $(M+1)/M$, impossible by the rational root theorem for $M>1$. Scaling by $L$ preserves this property, and bounded perturbations by $C_i$ preserve it for all sufficiently large $L$. Thus each product has only zero and one as coefficients.

## A small arithmetic example

For $n=3$, $M=3$, $L=8$, the two exponent lists are $(215,291,381,513)$ and $(216,288,384,512)$. Direct evaluation at $1-2^{-s}$ for $s=6,7,8$ gives signs $+,-,+$. This yields two roots below one and two above, in addition to one itself. The [exact test](check.py) clears denominators and checks the two subset-sum conditions. This example checks the encoding only. The growing root count follows from the uniform contour estimate.
