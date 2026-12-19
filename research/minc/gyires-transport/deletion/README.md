# A deletion bound for the log Hessian in Gyires's problem

**Partial result, 12 December 2026.** Here is a different induction toward [Gyires's inequality](https://github.com/1337isnot1337/solved-conjectures/issues/56). We prove one step with an explicit gain on regular inputs. We also prove a sharp bound on the permanent of a positive semidefinite stochastic matrix in terms of a stochastic complement.

Let $p$ be homogeneous of degree $n$ in $n$ variables, real stable with nonnegative coefficients. We assume it is balanced, meaning
```math
 p(\mathbf1)=1,\qquad \partial_i p(\mathbf1)=1\quad(1\le i\le n).
```
Use the notation
```math
 G(p)=-\nabla^2\log p(\mathbf1),\qquad
 C(p)=[z_1\cdots z_n]p,\qquad
 d_n=n!/n^n,\quad g_n=(1-1/n)^{n-1}\quad(n\ge2)
```
with $d_1=1$. The extension we would like is
```math
 C(p)^2\ge d_n\mathop{\mathrm{per}}G(p).
 \tag{1}
```
**This is open here.** For $p(z)=\prod_i(Az)_i$ and $A$ doubly stochastic, $G(p)=A^TA$ and $C(p)=\mathop{\mathrm{per}}A$. Thus the two applications to $A$ and $A^T$ would give the separate Gram bounds sufficient for the survey's Conjecture 20 by permanent Cauchy–Schwarz. The equality question also requires strictness away from the flat matrix. The usual Fischer norm of this product polynomial gives the Gram permanent in the other order. After deleting a variable, the two methods involve different quantities.

## The deletion theorem

Suppose $d\ge3$ is an integer and **each separate marginal** has the form
```math
 p(\mathbf1+t e_j)=(1+t/d)^d.
 \tag{2}
```
Let $q_j=[z_j^1]p/g_d$ in the other variables. All $q_j$ are balanced real stable with nonnegative coefficients. Then
```math
 \left(\prod_{j=1}^n
 \frac{g_d^2\mathop{\mathrm{per}}G(q_j)}
      {\mathop{\mathrm{per}}G(p)}\right)^{1/n}
 \ \ge\ g_d\left(1-\frac{1}{(d-1)^2}\right).
 \tag{3}
```
For $n\ge27$ and $4\le d\le n-3$ the right side exceeds $g_n=d_n/d_{n-1}$. Consequently if (1) holds for the child with largest Gram permanent it holds **strictly** for $p$, since $C(p)=g_d C(q_j)$. Equivalently, any failure of (1) on such an input would give a strict failure in one lower degree. For products of row forms this applies to every simple $d$-regular bipartite graph after division of the biadjacency matrix by $d$. It also applies directly to the transpose. The children need not satisfy (2), so this is not an induction through all the degrees.

For the numerical range, the expansion
```math
 \log g_d=-1+\sum_{a\ge1}\frac{d^{-a}}{a(a+1)}
```
shows that $g_n$ is decreasing. When $d\ge12$,
```math
 \log(g_d/g_{d+3})\gt\frac{3}{2d(d+3)}
 \ge\frac1{d(d-2)}
 \ge-\log\left(1-\frac1{(d-1)^2}\right).
```
Direct rational comparison for $4\le d\le11$ gives $g_d(1-1/(d-1)^2)\ge3/8\gt g_{27}$.

## A bound for the stochastic complement

Let $G$ be any real symmetric positive semidefinite stochastic matrix, with first diagonal entry $0\lt s\lt1$. Put
```math
 G=\begin{pmatrix}s&b^T\\ b&H\end{pmatrix},\qquad
 H_+=H+\frac{bb^T}{1-s}.
```
Then $H_+$ is stochastic and
```math
 \mathop{\mathrm{per}}G\le
 \left(\max_{m\in\mathbb Z,\ m\ge1} sm(1-s)^{m-1}\right)
 \mathop{\mathrm{per}}H_+.
 \tag{4}
```
This is sharp at $s=1/d$ for every integer $d\ge2$, as seen on the flat matrix of order $d$.

Use real Gram vectors $v_i$ with $`v_1=\sqrt s\,u`$ for a unit vector $u$. In a real orthonormal basis starting with $u$, form the polynomial $P(z)=\prod_i(v_i\cdot z)$. Its Fischer norm squared, the sum of the squares of its coefficients times their multi-index factorials, is $\mathop{\mathrm{per}}G$. Indeed it equals the expectation of $|P(z)|^2$ for independent standard complex Gaussian coordinates with second absolute moment one. Pairing the linear factors with the conjugated ones gives the permanent. This also proves basis independence.

Remove the first factor and scale the first coordinate by $1/\sqrt{1-s}$. The new Gram matrix is $H_+$. For an original monomial whose first exponent is $m\ge1$ the new squared norm contribution is the old one divided by $sm(1-s)^{m-1}$. Distinct monomials remain distinct, proving (4). At $s=1/d$ the maximum is $g_d$, attained at $m=d-1,d$.

We also use monotonicity of permanent in the positive semidefinite order. Adding a positive semidefinite summand amounts to adding orthogonal coordinates to the Gram vectors. Terms in just the old coordinates still contribute their entire old squared norm.

## Third derivatives keep track of the loss

Write $G=G(p)$, with Gram vectors $v_i$ spanning a Euclidean space $E$. For $w\in\mathbb R^n$ put $v(w)=\sum_i w_i v_i$. Define operators $T_j$ by
```math
 \langle v(w),T_j v(w)\rangle
 =\tfrac12 D_{e_j}D_w^2\log p(\mathbf1).
 \tag{5}
```
We will show
```math
 0\preceq T_j\preceq sI,\qquad
 T_j v_j=s v_j,\qquad
 \sum_j T_j=I,\qquad s=1/d.
 \tag{6}
```

For fixed $j,w$ use the [ternary determinantal representation](../../finite-chord/stability.md#local-data-of-a-stable-polynomial)
```math
 p(\mathbf1+t e_j+yw)=\det(I+tX+yR).
```
This follows from the [ternary Lax theorem](https://arxiv.org/abs/math/0304104) applied to the form with first direction $\mathbf1$, which is hyperbolic by stability. The two matrices are real symmetric. Signed $w$ is allowed, also by adding a multiple of $\mathbf1$ and subtracting the corresponding multiple of the identity. We use a separate representation for each pair of directions. By (2), $X=s\Pi$ for an orthogonal projection of rank $d$.

Logarithmic differentiation gives
```math
 w^TGw=\mathrm{tr}(R^2),\quad
 (Gw)_j=\mathrm{tr}(XR),\quad
 \tfrac12 D_{e_j}D_w^2\log p(\mathbf1)=\mathrm{tr}(XR^2).
```
In particular $G$ is positive semidefinite, justifying the Gram vectors, and $G_{jj}=s$. The last quadratic form is between zero and $s w^TGw$. It therefore descends to $E$, proving the first assertion of (6). The attained upper bound at $w=e_j$ gives the eigenvector assertion. Differentiating the homogeneity identity for the Hessian, of degree minus two, gives the sum in (6).
## How the child changes the Gram matrix

Fix $j$ and take $w_j=0$. Write $v=v(w)$, $b=\langle v_j,v\rangle=\mathrm{tr}(XR)$ and
```math
 S=(I-X)^{-1/2}R(I-X)^{-1/2}.
```
Replacing $t$ by $z_j-1$ and taking the linear coefficient gives
```math
 q_j(\mathbf1+yw)=
 \det(I+yS)\,\mathrm{tr}\big(X(I+yS)^{-1}\big).
```
Here $w$ on the left omits its zero coordinate. We used $X(I-X)^{-1}=X/(1-s)$ and $\det(I-X)/(1-s)=g_d$. Thus the child is nonzero and normalized. It is stable by differentiation and real specialization, and its first logarithmic derivative is $\mathrm{tr}((I-X)S)=\mathrm{tr}(R)=\sum_i w_i$. This proves balance.

The negative second logarithmic derivative gives
```math
 \begin{aligned}
 w^T G(q_j)w
 &=\mathrm{tr}(S^2)-2\mathrm{tr}(XS^2)+(\mathrm{tr}(XS))^2
 \\ &=\mathrm{tr}(R^2)+\frac{b^2-\mathrm{tr}(XRXR)}{(1-s)^2}.
 \end{aligned}
```
Indeed $\mathrm{tr}(R^2)=\mathrm{tr}((I-X)S(I-X)S)$ and $\mathrm{tr}(XSXS)=\mathrm{tr}(XRXR)/(1-s)^2$.

Put $u=v_j/\sqrt{s}$, $v_\perp=v-(b/s)v_j$ and $R_\perp=R-(b/s)X$. Then $\mathrm{tr}(XR_\perp)=0$. In the same representation use the direction $w-(b/s)e_j$. This gives
```math
 \begin{aligned}
 \mathrm{tr}(XRXR)&=s b^2+s^2\|\Pi R_\perp\Pi\|_F^2,
 \\ \|\Pi R_\perp\Pi\|_F^2&\le\mathrm{tr}(\Pi R_\perp^2)
 =d\langle v_\perp,T_j v_\perp\rangle.
 \end{aligned}
```
Consequently with $\delta=1/(d-1)^2$,
```math
 w^TG(q_j)w\ge
 \frac{\langle u,v\rangle^2}{1-s}
 +\langle v_\perp,(I-\delta d T_j)v_\perp\rangle.
 \tag{7}
```
The first term and the identity on the orthogonal complement would give the stochastic complement in (4). We now pay for the additional loss using all choices of the deleted variable.

## Averaging over deletions

Choose an orthonormal eigenbasis for $T_j$ with $u$ first, and denote the eigenvalues by $\lambda_\ell$, so $\lambda_1=s$. In this basis let $P$ again be the product of the Gram forms, and use the probability law
```math
 \pi_j(\alpha)=\frac{\alpha!\,\lvert P_\alpha\rvert^2}{\mathop{\mathrm{per}}G},
 \qquad m=\alpha_1\ge1,\qquad
 L_j=\sum_\ell\lambda_\ell\alpha_\ell
```
where $P_\alpha$ is the coefficient of $z^\alpha$. Denote expectation by $\mathbb E_j$. We have
```math
 \mathbb E_j L_j=
 \left.\frac{d}{dx}\log\mathop{\mathrm{per}}
 \big(\langle v_i,(I+xT_j)v_k\rangle\big)_{ik}\right|_{x=0}.
```
Indeed each squared coefficient contribution gets multiplied by $\prod_\ell(1+x\lambda_\ell)^{\alpha_\ell}$. This derivative is linear in $T_j$. Summing by (6), the differentiated permanent for the identity operator is $(1+x)^n\mathop{\mathrm{per}}G$, so
```math
 \sum_j\mathbb E_j L_j=n.
 \tag{8}
```

Set $t=1-\delta$, $a=(1-s)t=(d-2)/(d-1)$. By (7), permanent monotonicity and the monomial calculation of (4),
```math
 \begin{aligned}
 \frac{g_d^2\mathop{\mathrm{per}}G(q_j)}{\mathop{\mathrm{per}}G}
 &\ge\mathbb E_j\left[
 \frac{g_d^2 d}{m(1-s)^{m-1}}
 \prod_{\ell\gt1}(1-\delta d\lambda_\ell)^{\alpha_\ell}
 \right]
 \\ &\ge\mathbb E_j\left[
 \frac{g_d^2 d}{m(1-s)^{m-1}}\,t^{dL_j-m}
 \right]
 \\ &=g_d\,\mathbb E_j\left[\frac{d}{m} a^{d-m}t^{d(L_j-1)}\right]
 \ge g_d t\,t^{d(\mathbb E_j L_j-1)}.
 \end{aligned}
```
The second inequality uses $\log(1-\delta x)\ge x\log t$ on $[0,1]$. In the last, consecutive ratios of $(d/m)a^{d-m}$ are $m/((m+1)a)$, so its minimum over positive integers occurs at $m=d-2,d-1$ and equals $t$. We then used Jensen's inequality. Taking the geometric mean and using (8) proves (3).

One can allow different integers $d_j\ge3$ in (2). All calculations for an individual deletion use its own $d_j$, and (8) still holds. Some $j$ has $\mathbb E_j L_j\le1$, so for that $j$ the lower bound is at least $g_{d_j}(1-1/(d_j-1)^2)$. In particular the strict induction step still works if all those bounds exceed $g_n$.

## Why this leaves a gap

Take the normalized cyclic matrix of order 27 with each row supported on four consecutive columns and with all 27 shifts as rows. For any column $j$, column $j+2$ overlaps it in exactly two rows. Given that exactly one row chooses $j$, that row is uniform among four. All other rows meeting $j$ choose uniformly from their remaining three columns. Hence for $q_j$ the marginal in column $j+2$ is
```math
 (1+y/4)^2\left(\tfrac12(1+y/3)+\tfrac12(1+y/3)^2\right).
```
It has distinct roots, so choosing a different $j$ cannot retain the hypothesis. For general marginals the normalized child can even fail balance. A proof of (1) through successive deletions would need additional arguments for these cases.

## Scope and checks

The [source audit](../AUDIT.md) concerns Gyires's inequality for doubly stochastic matrices. The stable polynomial inequality (1) is an auxiliary target. Compare [Goyal's stochastic complement argument](https://github.com/dvgyl/math-and-theory/blob/8f1442ce2683f482365437b1ab0910f1e9a2a0d9/papers/mathematics/gyires/paper.tex#L6182-L6206) for the input matrix and [McBee, Conjecture 5.2](https://hexagonmath.org/pdf/2612.00116v1#page=7) on a Fischer norm and capacity. Here we use the permanent of the child's log Hessian. A bounded follow-up search for Gyires, stochastic complements, Hessian permanents and stable polynomial deletion, including both repository branches and the earlier audit, did not locate the step above. This does not certify priority.

Run `python3 check.py` here for exact small examples of the Gram identity, balance, the averaged bound and the finite numerical comparisons. The argument is a written proof with author checks. No independent review or Lean verification is claimed.
