# Stability of the ten critical points

Put $`D=\sqrt{10/3}`$. Use $`I=\{1,\ldots,5\}`$, $`H=\mathbf1^\perp\subset\mathbb R^5`$ and, for each pair $`A\subset I`$,

```math
 \gamma=\sqrt{6/5},\qquad u_A=(\mathbf1_A-\tfrac25\mathbf1)/\gamma.
```

**Theorem.** There are absolute constants $`C,\epsilon_0>0`$ with the following property. Suppose five arbitrary sets $`E_i`$ cover the unit three-sphere and all have diameter at most $`D+\epsilon`$, where $`0\le\epsilon\le\epsilon_0`$. Then for one linear isometry $`R:H\to\mathbb R^4`$ there are ten points

```math
 x_A\in\bigcap_{i\notin A}\overline{E_i},\qquad \|x_A-Ru_A\|\le C\epsilon.
```

In particular **every optimal cover contains the regular critical configuration in the closures**, with the prescribed triple incidences. This answers a rigidity question beyond the [sharp diameter](global.md). The [local argument](four.md) gives an alternative proof of the incidence conclusion at equality under a neighbourhood condition. The theorem here needs no such condition. We make no assertion that the entire sets are close to simplex cells.

## 1. Persistence of a positive solution

We use the notation and numbered equations of the [global proof](global.md). Start with open covers of diameter at most $`D+\epsilon`$ per part, for sufficiently small $`\epsilon>0`$. We claim that at $`t=t_0=12/25`$ there is a solution of (4) with all $`q_{AB}>0`$ and with every $`x_A`$ on the original path. We give the compactness details because the estimates in that proof were for a strict improvement.

The [paths](selection.md) exist unchanged since $`D+\epsilon\lt 2`$. For disjoint labels, the inner products satisfy

```math
 -a\le x\cdot y\le 2a^2-1,\qquad a=(D+\epsilon)^2/2-1.
```

Indeed the open angular caps about the antipodes of radius $`\arccos a`$ are disjoint by precisely the same argument. The inequalities extend to convex combinations. In particular along any sequence with $`\epsilon\to0`$, limiting values obey the closed bounds $`[-2/3,-1/9]`$.

Here and below the compactness is only for finitely many chosen vectors, coefficients and parameters. No compactness of parametrized paths is required. Bound (1) holds for all sufficiently small $`\epsilon`$. Otherwise take limits of a violating pair and the four other unit vectors used in Section 1. The strict negativity between different labels in the limit ensures a basis as before. The proof of (1) works with the closed bounds because $`49/100>12/25`$. Use the same anchors, added segments and linear map as in Section 2. Every limiting choice of anchors has pairwise strictly negative inner products, so the normalized coefficients $`c_i`$ have limits in $`[1/2,3]`$ along convergent subsequences. Every limit of $`L`$ satisfies (2).

For clarity we detail the degree argument with these perturbed data.

* The outside entries of the normalized vectors are uniformly strictly negative, including at infinity. The same three-coordinate systems give (5) on the prescribed signs. At a zero with nonnegative coefficients, the normalized equations bound the coefficients as in Section 4 and imply the strict signs. At infinity the coefficients equal $`1/2`$. On the face $`s_A=0`$ the limiting inner product of the vector in parentheses in (5) with $`y_i`$ is at least zero, while that with $`y_j`$ is at most $`-(1+3/2)/9`$. Thus the required strict signs of (5) at the two ends hold uniformly for small $`\epsilon`$.
* No nonnegative zero can occur at a path end for $`t\ge t_0`$, or on either added segment at $`t=t_0`$, for sufficiently small $`\epsilon`$. Otherwise pass to limits, compactifying time as in Section 4. At finite limiting time the bounds on the sum of the coefficients in Section 3 still contradict each other even with non-strict inequalities. At infinity use the strict face signs just proved and continuity of the three-coordinate solution in the vector data.
* If positive zeros were missing at $`t_0`$ for a sequence $`\epsilon\to0`$, the degree argument in Section 4 would give, for each such cover, a limit of positive zeros with some coefficient zero. Take a subsequence along which one fixed coefficient vanishes and all the vector data and compactified times converge. The limiting time is finite since at infinity all coefficients would tend to $`1/2`$. The limit satisfies (4) with nonnegative coefficients and the prescribed strict signs. It is itself approximable by strictly positive solutions of the vector equations. For the $`k`$th cover choose such an approximant within $`1/k`$ in all ten normalized vectors and the thirty coefficients.
* For this last system (3) holds with non-strict bounds, $`1/2\le c_i\le3`$ and $`p\ge24/125`$. Sections 5 and 6 use only strict signs of the vectors and approximation by positive systems. Sections 7 and 8 still give strict contradictions with these closed numerical bounds, by the negative discriminant and $`24/125>1/6`$. Thus this system cannot exist.

This proves the claim. Fix such a positive solution at $`t_0`$. In particular all the chosen $`x_A`$ have norm one.

## 2. The limiting matrix

Choose orthonormal coordinates on $`H`$. Write $`X,U`$ for the arrays with rows $`x_A^\top,u_A^\top`$. Take the symmetric positive semidefinite matrix $`M`$ of the [matrix lemma](selection.md) for (4), normalized by $`\mathop{\mathrm{tr}}M=1`$. Its entries are nonnegative and vanish outside the diagonal and the Petersen edges. We have

```math
 M(XL^\top+\lambda U)=0,\qquad
 \lambda=t_0\gamma,\qquad \lambda^2\lt 5/18.
 \tag{7}
```

Write $`e_M(T)=\mathop{\mathrm{tr}}(T^\top M T)`$. Choose $`s`$ with $`\lambda\lt s\lt\sqrt{5/18}`$. For small $`\epsilon`$ all singular values of $`L`$ are at least $`s`$ by the limiting form of (2). Equation (7) and the unit lengths give

```math
 \lambda^2 e_M(U)=e_M(XL^\top)\ge s^2 e_M(X),
 \qquad e_M(X)\ge e_M(U)-O(\epsilon).
```

The second inequality uses $`x_A\cdot x_B\ge-2/3-O(\epsilon)`$ on each edge and bounded entries of $`M`$ by positivity and trace. Thus $`e_M(U),e_M(X)=O(\epsilon)`$.

For Petersen adjacency matrix $`J`$ put $`M_0=(I_{10}+J/2)/10`$. Among symmetric matrices $`N`$ supported on the diagonal and edges,

```math
 NU=0\quad\Longrightarrow\quad N=(\mathop{\mathrm{tr}}N)M_0. \tag{8}
```

Indeed the neighbour vectors are independent by the three-coordinate argument of Section 4. Thus every row relation is a multiple of the regular one, with the two off-diagonal entries on each undirected edge forcing equal multipliers by symmetry. The graph is connected. Also $`M_0`$ is positive semidefinite of rank six by the matrix lemma applied to $`U`$ and (8).

Consequently every limit of $`M`$ as $`\epsilon\to0`$ equals $`M_0`$, since its energy on $`U`$ vanishes. Any corresponding limit of $`X`$ is in its kernel column by column and hence is $`U B`$ for a four-by-four matrix $`B`$. Its rows have norm one, so $`B`$ is orthogonal. For this last implication use the following fact with $`K=BB^\top-I_4`$.

**Quadratic forms.** If a symmetric form $`K`$ on $`H`$ has $`u_A^\top K u_A=0`$ for all ten pairs, it vanishes. Extend by zero on $`\mathbf1`$. Then $`K_{ii}+2K_{ij}+K_{jj}=0`$ for $`i\ne j`$. Summing over $`j\ne i`$ and using the zero row sums gives $`K_{ii}+\mathop{\mathrm{tr}}K=0`$ for every $`i`$. Thus the trace and all entries vanish.

## 3. A linear bound on the error

Choose the orthonormal coordinates of the point space so as to minimize $`h=\|X-U\|_F`$ over orthogonal changes, using the corresponding matrix for $`L`$. Then $`U^\top X`$ is symmetric, by differentiating along all skew-symmetric generators of rotations. By Section 2, $`h\to0`$ as $`\epsilon\to0`$.

Suppose $`h=O(\epsilon)`$ fails. Take a sequence with $`h>0`$, $`\epsilon/h\to0`$ and put $`E=(X-U)/h`$. After passing to a subsequence let $`E\to E_*`$ and $`L\to L_*`$. The limit $`E_*`$ has Frobenius norm one. The diagonal entries of

```math
 W=E_* U^\top+U E_*^\top
```

vanish, by the unit lengths. Its edge entries are nonnegative, by the lower bound on edge inner products and $`\epsilon/h\to0`$. Since $`M_0 U=0`$, we have $`\mathop{\mathrm{tr}}(M_0 W)=0`$. The positive edge weights therefore give zero on every edge of $`W`$.

Now set $`P=(M-M_0)/h`$. Equation (7) implies

```math
 P U=-M E C_L,\qquad C_L=L^\top(L^\top+\lambda I_4)^{-1}.
```

The inverses are uniformly bounded since $`s>\lambda`$. By (8) the map $`P\mapsto P U`$ on the trace-zero symmetric matrices supported on the diagonal and edges is injective. Its inverse on its image is bounded in finite dimensions, so $`P`$ is bounded. Take a further subsequence with $`P\to P_*`$. Pairing the last display with $`E_*`$ in the limit gives

```math
 0=\tfrac12\mathop{\mathrm{tr}}(P_* W)
 =\mathop{\mathrm{tr}}(E_*^\top P_* U)
 =-\mathop{\mathrm{tr}}(E_*^\top M_0 E_* C_{L_*}).
```

The symmetric part of $`C_{L_*}`$ is positive definite. In fact its inverse is $`I_4+\lambda(L_*^\top)^{-1}`$, the identity plus a matrix of operator norm less than one. Inversion preserves strict positivity of the quadratic form by substitution. Since $`E_*^\top M_0 E_*`$ is positive semidefinite, the zero trace forces $`M_0 E_*=0`$.

Thus $`E_*=U K`$. The matrix $`K`$ is symmetric since $`U^\top E_*`$ is symmetric and $`U^\top U=(5/2)I_4`$, the latter by summing the ten outer products. The vanishing diagonal of $`W`$ now implies $`K=0`$ by the quadratic forms argument. This contradicts $`\|E_*\|_F=1`$. Hence the claimed uniform linear bound holds.

## 4. Arbitrary covers

Enlarge the sets of an arbitrary cover by open neighbourhoods of radius $`\eta>0`$ in the sphere. Each new diameter is at most $`D+\epsilon+2\eta`$. Apply the open-cover bound, reducing $`\epsilon_0`$ if needed. Let $`\eta\to0`$ and take simultaneous limits of the ten points and the common isometry by compactness. This gives the stated bound in the closures, including for $`\epsilon=0`$.

This is a written proof with author checks. The [source notes](sources.md) record scope and review status.
