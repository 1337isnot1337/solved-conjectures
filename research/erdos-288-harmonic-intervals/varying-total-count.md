# A subpolynomial count with the total and both lengths unrestricted

For every $\epsilon>0$, the number of disjoint solutions of [Erdős–Graham #288](https://www.erdosproblems.com/288) whose lower interval ends at $b\le X$ is $O_\epsilon(X^\epsilon)$. This counts actual pairs of intervals. The upper interval can lie arbitrarily far beyond $X$, and the target integer can vary. In particular their lower endpoints $b$ have a convergent reciprocal sum. The bound does not establish finiteness.

Write the intervals as $[a,b]$ and $[c,d]$, their total as $m$, and the upper harmonic contribution as $r$. By [scale separation](scale-separation.md), $r=o(b^{-A})$ for every fixed $A$, uniformly over large solutions. For each fixed $a,m$ at most one sufficiently large $b$ occurs. Indeed increasing $b$ even by one increases $H_b$ by $1/(b+1)$, more than the whole available upper contribution. For each lower interval and total, uniqueness of the upper interval is the [Erdős–Niven theorem](https://users.renyi.hu/~p_erdos/1946-10.pdf). There are only finitely many pairs at bounded $b$, by the upper divisor property. Also $m=O(\log(2X))$ for $b\le X$.

## A uniform family of asymptotic expansions

Use the integer coordinates $x=a-1$, $y=b$, and put $\rho=e^{-m}$. Terms with small $x$, including zero, will be counted directly. For $n\to\infty$ the formal asymptotic series for $\exp(H_n-\gamma)/n$ is

```math
h(s)=\exp\left(s/2-\sum_{k\ge1}B_{2k}s^{2k}/(2k)\right),\qquad s=1/n.
```

Throughout, an expansion to degree $J$ has remainder $O_J(s^{J+1})$. This follows from Euler–Maclaurin. As a formal series $h$ is transcendental over $\mathbb R(s)$. Otherwise it would converge near the origin by the convergence theorem for algebraic power series. Its logarithm would also converge, whereas the Bernoulli coefficients in that logarithm grow factorially. [Harmonic asymptotics](https://dlmf.nist.gov/5.11). [Bernoulli asymptotics](https://dlmf.nist.gov/24.11).

Define the formal series $V(s,\rho)$ with constant term one by

```math
V(s,\rho) h(\rho s/V(s,\rho))=h(s).
```

Comparison of coefficients recursively determines each successive coefficient of $V$ with multiplier one. These coefficients are polynomials in $\rho$, and $V(s,0)=h(s)$. Write $V_J$ for its truncation at degree $J$. Uniformly in all $m\ge1$, every solution with large $x$ satisfies

```math
\frac{\rho y}{x}=V_J(1/x,\rho)+O_J(x^{-J-1}).
```

Indeed $\exp(H_y-\gamma)=\rho^{-1}\exp(H_x-\gamma)e^{-r}$. The harmonic asymptotic first makes $v=\rho y/x$ tend to one uniformly as $x\to\infty$. The truncated equation $v h_J(\rho s/v)=h_J(s)+O_J(s^{J+1})$ then follows since $r=o(y^{-J-1})$ and $y\ge x$. On $1/2\le v\le2$ the derivative of its left side in $v$ is $1+O_J(s)$, uniformly for $0\le\rho\le1/e$. The truncated formal solution has the same residual, proving the estimate by subtraction.

## Bounded intersection with each algebraic curve

Fix a degree $D$. There are constants $m_D,Q_D,K_D$ such that, whenever $m\ge m_D$ and $Q\ge Q_D$, any nonzero real polynomial $F(x,y)$ of total degree at most $D$ vanishes on at most $K_D$ solution points of that total with $Q\le x\le2Q$.

For proof, consider the $\mu=(D+1)(D+2)/2$ formal series $s^{D-i-j}V(s,\rho)^j$ for $i,j\ge0$, $i+j\le D$. At $\rho=0$ they are linearly independent by the transcendence of $h$. Thus some matrix of their coefficients through a fixed order $K$ has full column rank at zero. By continuity the coefficient matrix on this finite set of rows stays uniformly injective for $0\le\rho\le\rho_D$ with $\rho_D>0$. Concretely, every linear combination whose largest coefficient has absolute value one has, among its first $K+1$ series coefficients, one of absolute value at least a constant $c_D>0$.

Replace $V$ by $V_J$ with $J=2K+2$. Write $F=\sum f_{ij}x^iy^j$. Use coefficients $f_{ij}\rho^{-j}$ normalized by their largest absolute value to form the above linear combination with $V_J$, a polynomial $G(s)$. Its first $K+1$ coefficients are unchanged by truncation, so for some $0\le k\le K$ we have $|G^{(k)}(0)|\ge c_D$. Its derivatives through order $K+1$ are uniformly bounded on $[0,1]$, by the fixed truncation and normalization. Hence $|G^{(k)}(s)|\ge c_D/2$ throughout $[0,1/Q]$ once $Q$ is sufficiently large. Take $m_D$ so that $e^{-m_D}\le\rho_D$.

At each solution with $F(x,y)=0$ we have $G(1/x)=O_D(Q^{-J-1})$, by the uniform expansion after dividing the original equation by $x^D$ and the coefficient normalization. Distinct integer $x$ give nodes separated by at least $1/(4Q^2)$. If there were $k+1$ such nodes, their divided difference of order $k$ would be $O_D(Q^{2k-J-1})$ by its interpolation formula. The mean value theorem for divided differences identifies this with $G^{(k)}(s)/k!$ at an intermediate point, a contradiction. For $k=0$ use the point value directly. The initial uniqueness observation now gives the bounded intersection assertion.

## Covering by low-degree curves

Fix $\epsilon>0$, taking $\epsilon\le1$ without loss. The totals $m<m_D$ contribute $O_D(1+\log\log(3X))$ for fixed $D$, by the [three-point gap principle](fixed-total-sparsity.md). For each other total, $x\le 2X^{\epsilon/4}$ contributes $O(X^{\epsilon/4})$ by uniqueness. Cover the rest by dyadic ranges $Q\le x\le2Q$ with $Q\ge X^{\epsilon/4}$. In any occupied range $Q/\rho=O(X)$ by the expansion for $v$.

Choose $D$ so large that $3D/(\mu-1)<\epsilon/2$. Divide $[1,2]$ for $t=x/Q$ into intervals of length at most $\Delta=X^{-3D/(\mu-1)}$, using $O(1/\Delta)$ intervals. On each of them, all solution points lie on one algebraic curve of degree at most $D$. To check this, evaluate the $\mu$ monomials of total degree at most $D$ at any $\mu$ of the integer points. Their determinant is an integer. After scaling $x$ by $Q$ and $y$ by $Q/\rho$, passage back to the integer determinant costs a factor at most $(C X)^{D\mu}$.

The normalized ordinates differ from $tV_J(1/(Qt),\rho)$ by $O_J(Q^{-J-1})$. Here choose a new fixed $J$ so large that this is $O(X^{-2D\mu-2})$. The normalized monomials on this approximating graph have uniformly bounded derivatives up to order $\mu-1$ on $[1,2]$. Their evaluation determinant is $O_D(\Delta^{\mu(\mu-1)/2})$, with a constant also allowed to depend on $J$: subtract successive divided-difference rows, or factor the Vandermonde product from the evaluation determinant and bound the resulting divided differences by derivatives. Perturbing back to the actual bounded ordinates costs $O_{D,J}(X^{-2D\mu-2})$. The rescaled determinant therefore has magnitude less than one for large $X$, and vanishes. Since all maximal minors vanish, a common nonzero polynomial of degree at most $D$ contains the points; when there are fewer than $\mu$ points this is immediate.

The bounded intersection result gives $O_D(1)$ points per short interval. Summing over $O(\log X)$ dyadic ranges and $O(\log X)$ totals gives the claimed $O_\epsilon(X^\epsilon)$ counting bound. Partial summation with any fixed $\epsilon<1$ gives convergence of the reciprocal sum.
