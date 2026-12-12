# A single large entry is necessary

**Partial theorem for the real van der Waerden radius.** Let $X$ be real with zero row and column sums. Write $`r=\|X\|_F`$, $h=\max_{ij}|X_{ij}|$ and use [the normalized permanent and the rook sum](README.md), $P_n(X)$ and $R(X)$. Along every sequence with $0\lt r\le1$ and $h\to0$,
```math
 \liminf\frac{\min(P_n(X),R(X))-1}{r^2}\ \ge\ \frac1{200}.
 \tag{1}
```

Consequently there is an absolute $a\gt0$ such that $r\le1$ and $h\le a$ imply **both** lower bounds $1+r^2/400$, in every order. The same statement holds for the [matching functional](matching.md) $F(B)$ on arbitrary rectangular real matrices using their own $r,h$. For that assertion first take $`\|B\|_F\lt1`$ and use the centered padding in the matching proof. Its extra entries tend uniformly to zero and its squared norm tends to $r^2$. Then use continuity on the boundary.

The radius under the single entry bound thus tends to one. For the upper bound use the [Hall construction](../hall-bound.md) whose centered perturbation has entries $O(1/n)$. The unrestricted [limit conjecture](https://hexagonmath.org/pdf/2612.00614v1#page=2) remains open. A counterexample in the equivalent finite rook criterion must have an entry of magnitude greater than $a$.

Both large row norms and large column norms are allowed simultaneously. For example take $X=(uv^T+vu^T)/\sqrt2$ where $u=(e_1-e_2)/\sqrt2$ and $v$ is supported on the remaining even number of coordinates with equal numbers of the two signs and constant nonzero magnitude chosen to give unit norm. Then $r=1$ and $h\to0$, yet the first row and first column each have norm $1/2$.

## A block approximation

We prove a formula also valid for bounded $r$ above one. Assume $h\to0$, $r\le L$ and $`\|X\|_{\mathrm{op}}\le b\lt1`$. Move rows and columns of Euclidean norm greater than $h^{1/4}$ to the front on their respective sides. For $h=0$ all conclusions are immediate. Write
```math
 X=\begin{pmatrix}A&U\\ V&W\end{pmatrix},
 \qquad
 D=\begin{pmatrix}0&U\\ V^T&0\end{pmatrix},
 \qquad
 M(z)=\begin{pmatrix}I&zW\\ zW^T&I\end{pmatrix}.
```
There are at most $L^2h^{-1/2}$ selected vertices on either side, so $`\|A\|_F\le L^2 h^{1/2}=o(1)`$. The column blocks of $D$ correspond in order to the unselected rows and columns.

Put $H(y)=\prod_j(1+i y_j)e^{-i y_j}$ and take a standard real Gaussian vector $g$ of the dimension of $M$. Locally uniformly on $|z|b\lt1$, both $R(zX)$ and $P_n(zX)$ equal
```math
 \det(M(z))^{-1/2}\ \mathbb E H\big(z D M(z)^{-1/2}g\big)+o(1),
 \tag{2}
```
with roots continued from zero. For $P_n$ take $n\to\infty$. In particular at $z=1$ we obtain one Gaussian for the selected rows and columns **jointly**. Its cross covariance can be nonzero even when $A=0$.

For example in the two-vector construction above, $W=0$. At one the two selected pairs have independent Gaussian vectors of the form $(g_0/2,-g_0/2)$ with $g_0$ standard normal. Each pair contributes $1+g_0^2/4$ to the product. The limit is therefore $25/16$, whereas applying the determinant formula for two diffuse sides would give $2$.

### Fixed coefficients

For each vertex variable use the linear functional on monomials given by $m_k=(-1)^k(1-k)$ in degree $k$. Take its tensor product $\mathcal L$ on the row variables $x$ and column variables $y$. Its exponential generating function in one variable is $(1+t)e^{-t}$. Thus, as formal series,
```math
 \mathcal L\exp(zx^TXy)=F(zX)=R(zX).
```
Indeed for an arbitrary matrix the product of the generating functions, acted on by the exponential of the mixed derivatives with coefficients $zX_{ij}$ and evaluated at zero, gives the left side. Conjugating those derivatives by the scalar exponential factors replaces each derivative by itself minus one. The constant term in the new operator gives the total exponential in $F$, the first derivatives translate the linear factors to the unmatched weights, and the mixed derivatives pick a matching. Centering gives the second equality.

At each fixed degree one can set $A=0$ and replace the unselected variables by independent imaginary standard Gaussians (each $i$ times a real standard Gaussian), with error $o(1)$. Here are bounds justifying both operations. Group the ordered edge terms by equality partitions of the row and column indices. Any vertex of degree one kills its term. For all other patterns bound the sum of absolute products by dropping distinctness and using Hölder in each row index of degree $d$ with exponent $d$, followed by the bound of each $d$-norm by the two-norm. For each edge this leaves the column norm as a function of its column index. The same argument in each column index bounds the sum by the product of the edge matrices' Frobenius norms. Thus a term requiring an edge from $A$ gives $o(1)$, using that block extended by zeros for this edge. All vertex moments are bounded in terms of the fixed degree.

The replacement moments agree through degree two. A difference requires an unselected vertex of degree $d\ge3$. For an unselected row sum over column indices **first**. The final sum for this row is bounded by
```math
 \sum_{j\text{ unselected row}}\|X_{j:}\|_2^d
 \le L^2 h^{(d-2)/4}.
```
Reverse the two steps for an unselected column. There are only boundedly many patterns and choices of selected vertices within the pattern.

With $A$ removed the exponent becomes $-z g_1^T W g_2+i z\ell^TDg$ for $g=(g_1,g_2)$ and selected variables $\ell$. Gaussian integration gives the determinant in (2) times the generating function of $i zDM(z)^{-1/2}g$ paired with $\ell$. This computation is valid near zero and hence coefficientwise. Applying the remaining vertex functionals gives (2) at each fixed degree. For $P_n$ the coefficient differs from that of $R$ by the multiplier $n^k(n-k)!/n!$ in degree $k$, tending to one.

### Summable tails

Use the [uniform coefficient estimate (2)](../hilbert_schmidt_limit.md#uniform-coefficient-estimate) on the matrix side. On the other side fix $\rho$ with $\rho b\lt1$ and $|z|\le\rho$. For a constant $b'$ strictly between $b$ and $1/\rho$, the matrix with $A$ removed has operator norm at most $b'$ eventually. The real block matrices
```math
 \begin{pmatrix}
 I & \pm \rho D
 \\ \pm \rho D^T & M(\pm\rho)
 \end{pmatrix}
 \succeq (1-\rho b')I
```
are the identity plus or minus $\rho$ times its symmetric dilation, after reordering. Minimizing the quadratic form over the second block shows $\rho^2 D M(\pm\rho)^{-1}D^T\preceq\rho b'I$.

Set $Q=zDM(z)^{-1/2}$. Diagonalize $M(z)$ in a real orthogonal basis independent of $z$. Since $|1+zt|\ge1+t\Re z$ for every eigenvalue $t$ of $M(1)-I$, and $s\mapsto(1+st)^{-1}$ lies below its chord on $[-\rho,\rho]$,
```math
 QQ^*\preceq \rho^2 D M(\Re z)^{-1}D^T\preceq \rho b'I,
 \qquad
 \|Q\|_F^2\le \rho^2 L^2/(1-\rho b).
```
Now $`|H(Qg)|\le\exp(\|Qg\|^2/2)`$ by $|1+w|^2\le\exp(2\Re w+|w|^2)$. The real quadratic form has matrix $`\Re(Q^*Q)`$ of norm at most $\rho b'$ and bounded trace. Thus the expectation of this majorant is uniformly bounded, by the Gaussian determinant formula. In each dimension the norm bound also gives an integrable majorant independent of $z$ for analyticity. The determinant prefactor is uniformly bounded since $\det M(z)=\det(I-z^2 W^TW)$, with $\rho b\lt1$ and bounded $`\|W\|_F`$. Cauchy's estimate gives the required tails on every smaller disk.

## The unit ball

Assume $r\le1$. In the gap case above write $`t=\|W\|_F`$ and $`u^2=\|U\|_F^2+\|V\|_F^2`$. The covariance in (2) at one is $C=D M(1)^{-1}D^T$. Taking the trace only uses the two diagonal blocks of the inverse, $(I-WW^T)^{-1}$ and $(I-W^TW)^{-1}$. It follows that
```math
 u^2\le\mathop{\mathrm{tr}} C
 \le\frac{u^2}{1-\|W\|_{\mathrm{op}}^2}\le1,
```
because $u^2+t^2\le1$. By the [Gaussian theorem](phase.md) the expectation in (2) is at least $1+u^2/200$. The determinant factor is at least $\exp(t^2/2)$. Thus the product is at least $`1+(r^2-\|A\|_F^2)/200`$. This proves (1) when $r$ stays away from zero and there is a spectral gap.

Pass to subsequences on which the Frobenius and operator norms have limits. If $r\to0$, the expansion at zero in the [one-sided proof](one-side.md#the-endpoints) applies without a row hypothesis. If $`s=\|X\|_{\mathrm{op}}\to1`$, write $X=suv^T+E$ for leading unit singular vectors $u,v$. Then $`\|E\|_F^2\le1-s^2`$ and
```math
 s\|u\|_\infty\|v\|_\infty\le h+\|E\|_F\to0.
```
After passing to a further subsequence one of the two infinity norms tends to zero. The maximum Euclidean row norm or the maximum Euclidean column norm therefore tends to zero. The [one-sided theorem](one-side.md) gives (1), completing the proof. A sequence with $h\to0$ violating the stated finite margin off zero would contradict (1).

## Scope and verification

Written proof by OpenAI Codex in Cinna Davis's project, 12 December 2026. No independent review or Lean verification. See the [source screen](audit.md), [Lavi, Theorem 6.1](https://hexagonmath.org/pdf/2612.00614v1) and [current problem page](https://yair-lavi.com/mincs-list/problem-13/index.html). I rechecked the two branches, open and closed issue and PR matches and indexed searches for signed permanents with small entries, Frobenius bounds, Lavi, Sinkhorn and [McCullagh's approximation](https://arxiv.org/abs/1205.5723). I found no previous proof of (1) in that bounded search. The essential additional case beyond a single diffuse side has large row and column norms at once. I checked the cross covariance, the complex disk bound and the trace at the real endpoint separately. The rational checks in [the Gaussian proof](phase.md) are unchanged.
