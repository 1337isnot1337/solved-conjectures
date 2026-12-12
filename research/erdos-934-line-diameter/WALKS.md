# Few repeated walks suffice for the sharp coefficient

[Problem and limit theorem](README.md) · [Primary sources and scope](SOURCES.md) · [Issue 1357](https://github.com/1337isnot1337/solved-conjectures/issues/1357) · [Finite checks](check_walks.py)

**Partial theorem, 12 December 2026.** Fix $`t\ge4`$ and put $`k=t-1`$. Let $`G`$ range over finite simple graphs of maximum degree at most $`d`$, with $`d\to\infty`$ and line graph diameter at most $`t`$. Let $`A`$ denote the adjacency matrix and $`S`$ the zero-one support of $`A^k`$. Suppose

```math
\begin{aligned}
\sum_{x,y}\big((A^k)_{xy}-S_{xy}\big)&=o(d^{2k}),
\\ \sum_x\sum_{yv\in\vec E(G)} S_{xy}S_{xv}&=o(d^{2k+1})\qquad\text{if } k\text{ is odd}.
\end{aligned}
\tag{1}
```

Here each edge is oriented both ways. Then

```math
|E(G)|\le (1+o(1))d^t .
```

In particular this holds at **girth at least $`2t`$, without regularity**. For **odd line diameter bound $`t`$** only the first condition is needed. In that case no odd cycle exclusion is imposed. For even $`t`$ the second condition holds, for instance, at odd girth at least $`2t+1`$.

The target is [Cambie et al., Conjecture 4](https://arxiv.org/abs/2103.11898v2) restricted to $`t\ge4`$, within [Erdős 934](https://www.erdosproblems.com/934). Their upper bound for graphs excluding a cycle of length $`2t+1`$ does not require (1). Here cycles of precisely that length are allowed. A sequence of strict violations by a fixed factor would have to carry a positive density of one of the indicated errors, even after passing to a subsequence. The [product amplification](README.md) can preserve multiplicities from a seed. The unrestricted conjecture remains open here.

The proof uses two properties of the limiting walk. In one parity a short even power has a square-integrable kernel. The edge condition determines the next even power on its support, giving a trace inequality. In the other parity the walk kernel itself is positive semidefinite. An edge missing enough of a row then forces that row's neighbors into at most two classes.

## 1. Normalization and compactness

Suppose instead that $`m=|E(G)|\ge(1+\epsilon)d^{k+1}`$ along a sequence, for fixed $`\epsilon\gt0`$. Remove isolated vertices. For every edge $`xu`$ the union of the supports of rows $`x,u`$ of $`S`$ meets every edge. Indeed some endpoints of the two edges are at distance at most $`k`$. Switch the starting endpoint and first cross the edge if the parity needs to change, then pad by two-step walks. The number of vertices reached from $`x`$ in exactly $`k`$ steps is at most $`\deg(x)d^{k-1}`$. Hence

```math
m\le (\deg(x)+\deg(u))d^k .
```

Thus all degrees are at least $`\epsilon d`$, and $`m\le 2d^{k+1}`$. In particular $`s_i=n_i/d_i^k`$, where $`i`$ indexes the sequence and $`n_i`$ is its order, stays bounded above and away from zero. Take a subsequence with $`s_i\to s`$.

This also verifies the girth corollary once the theorem is proved. At girth at least $`2k+2`$ every nonbacktracking walk of length $`k`$ is a path, unique for its ordered endpoints among such walks. At most $`(k-1)n_i d_i^{k-1}`$ walks have an immediate reversal. These account for at least the entire first error. The second error vanishes since a contributing triple would give an odd closed walk of length $`2k+1`$.

Work on an interval $`X`$ of length $`s`$ with Lebesgue measure $`\mu`$. Represent each graph by equal vertex intervals. The operator $`P_i`$ averages on each interval, then applies $`A_i/d_i`$ to these averages. It is self-adjoint, positivity preserving and a contraction on every $`L^p`$, with row sum $`a_i=P_i1\in[\epsilon,1]`$. Write $`S_i`$ also for the corresponding zero-one kernel on the interval. The kernel of $`P_i^k`$ is $`(s_i/s)(A_i^k)_{xy}`$ on vertex pairs. By (1),

```math
\|P_i^k-S_i\|_{L^1(X^2)}\longrightarrow0.
\tag{2}
```

Here and below a kernel acts by integrating its second variable against $`\mu`$. The mass $`\int a_i`$ tends along a further subsequence to $`L\ge 2(1+\epsilon)`$.

We give the limit details because repeated walks can concentrate in a few rows. Write $`\|B\|_{\square}=\sup|\langle f,Bg\rangle|`$ with both test functions bounded by one in absolute value. All convergence in this norm uses common relabelings of both coordinates.

**Compactness of the operators.** Let $`h`$ be the odd member of $`\{k,k+1\}`$. By (2) the kernels of $`P_i^h`$ are within $`o(1)`$ in $`L^1`$ of kernels in $`[0,1]`$, using $`P_i S_i`$ if $`h=k+1`$. Such bounded kernels have a subsequence Cauchy in $`\|\cdot\|_\square`$ after relabeling. For completeness, approximate by block averages on a partition. If the error in this norm exceeds $`\delta`$, some rectangle has integral error exceeding $`\delta/4`$ in absolute value by decomposing the two tests into signed layers. Split every part by both sides of this rectangle. Orthogonal projection increases the squared $`L^2`$ norm of the averages by at least $`(\delta/(4s))^2`$, while their squared norm is at most $`s^2`$. Iterate at accuracies $`1,1/2,1/3,\ldots`$, refining the preceding partition each time. At each fixed level the size is bounded independently of $`i`$. For these step kernels the witnessing sets can be unions of vertex intervals. Order the nested parts consecutively, adding empty parts as necessary, and take a diagonal subsequence on which all part sizes and averages converge at every fixed level. At that level the step approximants converge in $`L^1`$, proving the assertion.

Products of row and column contractions in $`L^\infty`$ preserve the cut error when multiplying on either side. Thus every positive integer power of $`P_i^h`$ is cut-Cauchy by telescoping. Approximate the real odd root on $`[-1,1]`$ uniformly by polynomials. By the spectral theorem, and $`\|B\|_\square\le s\|B\|_{2\to2}`$, the operators $`P_i`$ are cut-Cauchy as well. Their weak operator limit $`P`$ exists by boundedness and density of bounded test functions. It is self-adjoint, positivity preserving and substochastic, and the cut-Cauchy estimates persist on taking this limit on one side. In particular

```math
P_i\to P\ \text{in cut norm},\qquad
a_i\to a=P1\ \text{in } L^1,\qquad
\epsilon\le a\le1,\quad \int a=L .
```

By telescoping and (2), $`S_i\to P^k`$ in cut norm. The bounded kernels $`S_i`$ therefore converge weakly against every $`L^1(X^2)`$ test to a kernel $`0\le W\le1`$ representing $`P^k`$. Indeed one first tests on rectangles and then uses density. Since $`P^k`$ is Hilbert–Schmidt, $`P`$ is compact by self-adjointness and the spectral theorem.

**Stronger convergence after one step.** We have

```math
r_i=P_i S_i\to r=PW=P^{k+1},\qquad
U_i=P_i S_i P_i\to U=PWP=P^{k+2}
\tag{3}
```

in $`L^1(X^2)`$. For the first assertion, $`\|(P_i-P)S_i\|_1\le s\|P_i-P\|_\square`$ by testing each column. For $`P(S_i-W)`$ first approximate $`P`$ in operator norm by finite-rank operators, with error controlled in Hilbert–Schmidt norm since $`S_i-W`$ is uniformly bounded there. For each fixed bounded test $`f`$ we have $`(S_i-W)f\to0`$ in $`L^1`$ by cut convergence and hence in $`L^2`$ by boundedness. Density gives this for all $`f\in L^2`$, proving the finite-rank case. The second assertion follows from the first by contraction and the same cut estimate for rows. All kernels in (3) are bounded by one. Also $`r`$ is symmetric with $`0\le r(x,y)\le\min(a(x),a(y))`$.

## 2. Odd $`k`$

All pair integrals below use $`\mu\otimes\mu`$. The second condition of (1) gives $`\int S_i r_i\to0`$, where the integrand is a pointwise product. Thus $`Wr=0`$ almost everywhere by (3) and weak convergence. We claim that

```math
U(x,y)=(a(x)-r(x,y))(a(y)-r(x,y))
\quad\text{wherever }W(x,y)\lt1,
\tag{4}
```

up to a null set. To see this, fix a pair with $`S_i(x,y)=0`$ and sum over steps $`xu,yv`$, giving each step weight $`1/d_i`$. If both $`S_i(u,y), S_i(x,v)`$ are zero, the edge condition forces $`S_i(u,v)=1`$. This gives

```math
U_i(x,y)\ge (a_i(x)-r_i(x,y))(a_i(y)-r_i(y,x)).
```

Any excess requires $`S_i(u,v)=1`$ together with $`S_i(u,y)=1`$ or $`S_i(x,v)=1`$. After integration each of these contributions is at most $`\int S_i r_i`$ by symmetry of the step measures and the row sum bound. Multiply the difference by $`1-S_i`$ and pass to the limit using (3) to obtain (4).

Put $`C=\langle a,W a\rangle`$ and $`T=\int r^2`$. Then

```math
L^2=4C-2T.
\tag{5}
```

Indeed the integral of $`(a(x)-r)(a(y)-r)-U`$ is $`L^2-3C+T`$ since $`\int a(x)r=\int U=C`$. By (4) this difference is unchanged on multiplication by $`W`$. Using $`Wr=0`$, its weighted integral is $`C-\int WU=C-T`$, by self-adjointness.

**Shorter powers.** The positive semidefinite operator $`r=P^{k+1}`$ has trace at most $`L`$. Compress it to functions constant on dyadic cells $`B`$ of the interval. Each diagonal entry in the normalized indicator basis is

```math
\frac1{\mu(B)}\int_{B\times B}r(x,y)\,d\mu(x)d\mu(y)
\le \int_B a .
```

The projections increase strongly to the identity, giving the trace bound by summing over eigenvectors and using monotone convergence. Hence $`Q=P^{k-1}`$ has a square-integrable kernel, since $`2k-2\ge k+1`$ and the eigenvalues of $`P`$ have absolute value at most one. The kernel is nonnegative by positivity preservation, testing on rectangles.

We have $`U=0`$ almost everywhere on $`\{Q\gt0\}`$ because

```math
\int Q U=\int (P^2Q) W=\int r W=0 .
```

Also $`W=0`$ there. Indeed for almost every $`y`$ the column $`W_y`$ satisfies $`\langle W_y,P^2 Q_y\rangle=0`$. If $`W_y,Q_y`$ were both bounded below by some $`c\gt0`$ on a common set $`B`$ of positive measure, this inner product would be at least $`c^2\|P1_B\|_2^2\gt0`$ since $`\int_B a\gt0`$. Thus (4) gives

```math
r(x,y)=\min(a(x),a(y))\qquad\text{almost everywhere on }\{Q\gt0\}.
```

This is the point where unequal degrees matter. Since $`Pa\le a\le1`$,

```math
C=\int Q(x,y)a(x)(Pa)(y)
\le \int Q r=\mathop{\mathrm{tr}} P^{2k}.
```

For each real eigenvalue $`\lambda`$ of $`P`$,

```math
2\lambda^{2k}-\lambda^{2k+2}
\le\lambda^{2k-2}\le\lambda^{k+1}.
```

The first inequality follows from the square of $`1-\lambda^2`$. Since $`T=\mathop{\mathrm{tr}} P^{2k+2}`$, summing yields $`2C-T\le L`$. Equation (5) gives $`L^2\le2L`$, a contradiction.

## 3. Even $`k`$

We use only the first condition in (1). In this case $`W=P^k`$ is positive semidefinite. We first transfer the edge condition without any parity assumption on the cycles of the graph.

Represent $`P`$ by a symmetric measure $`\nu(dx,du)=\mu(dx)P_x(du)`$ with both marginals $`a\,d\mu`$. Here $`P_x`$ has mass $`a(x)`$. Such a representation on the interval follows, for example, by taking the values $`P1_B(x)`$ simultaneously on the countable dyadic partitions. Off a null set they are consistent nonnegative masses on the binary tree, defining measures on infinite binary sequences. Project to the interval. The two expansions of dyadic endpoints cause no ambiguity almost surely since the integrated marginal $`a\,d\mu`$ has no atoms. Agreement on the dyadic cells suffices by density. Write $`\nu_i`$ for the corresponding step measures.

**Transfer of the edge condition.** For $`\nu(dx,du)\nu(dy,dv)`$-almost every quadruple,

```math
W(x,y)+W(x,v)\lt1
\quad\Longrightarrow\quad W(u,y)=1\ \text{or}\ W(u,v)=1.
\tag{6}
```

We include a proof since the two edge measures can be singular. In the finite graphs,

```math
(1-S_i(u,y))(1-S_i(u,v))(1-S_i(x,y)-S_i(x,v))\le0
```

on every two edges. Test against nonnegative bounded functions of the four separate variables and integrate against $`\nu_i(du,dx)\nu_i(dy,dv)`$. Integrating in $`x`$ first, with test $`f(x)`$, replaces the last factor by

```math
(P_i f)(u)-[P_i(f S_i(\cdot,y))](u)-[P_i(f S_i(\cdot,v))](u).
```

As in (3), each term converges in $`L^1`$ of its indicated variables to the corresponding expression with $`P,W`$. The fixed multiplier $`f`$ preserves the finite-rank argument. The marginal bounds therefore allow substitution inside the integral, and then approximation of these limiting terms by finite sums of products of single-variable bounded functions.

It remains to pass the first two factors to the limit against tests $`b(u)c(y)e(v)`$ and $`\mu(du)\nu_i(dy,dv)`$. Replace $`P_i`$ on $`y,v`$ by $`P`$ with an error tending to zero by cut convergence, uniformly in the remaining row $`u`$. Approximate $`P`$ in operator norm by finite-rank operators. The error is uniform since the row tests have bounded $`L^2`$ norms. For each rank-one term the two integrals in $`y,v`$ converge in $`L^2(du)`$ by the fixed-test convergence of $`S_i`$ in Section 1. Thus the limiting inequality holds on all test rectangles and hence almost everywhere for $`\nu\otimes\nu`$. It implies (6).

**Only a few possible rows.** As $`W`$ is positive semidefinite with kernel bounded by one, there are vectors $`z_x`$ of norm at most one in a separable real Hilbert space with

```math
W(x,y)=\langle z_x,z_y\rangle
```

almost everywhere for $`\mu\otimes\mu`$. Indeed take the coordinates $`|\lambda_j|^{k/2}\phi_j(x)`$ for the nonzero eigenvalues and real orthonormal eigenfunctions of $`P`$, counting multiplicity. Each finite sum of squared coordinates is at most one almost everywhere. To see this, the squared norm of their vector of averages on a dyadic cell is bounded by the average of $`W`$ on the square of that cell, by positivity of the omitted spectral terms. Shrinking the cells gives the bound. The kernel representation follows by the Hilbert–Schmidt expansion. It also holds on all four cross pairs for $`\nu\otimes\nu`$-almost every quadruple by the marginal bounds.

For almost every $`x`$,

```math
\int (W(x,y)+W(x,v))\,d\nu(y,v)=2(P^k a)(x)\le2\lt L .
```

Since $`\nu`$ has mass $`L`$, there is a positive measure of deficient edges $`yv`$ where the sum is less than one. For such a typical edge, (6) forces $`P_x`$-almost every $`u`$ to satisfy $`z_u=z_y`$ or $`z_u=z_v`$, with the common vector of norm one by equality in Cauchy–Schwarz. The vector can be taken from a **positive-measure level set**. Indeed independent $`u,y`$ with laws dominated by $`\mu`$ have zero probability of agreeing outside the countably many atoms of the vector distribution, and likewise for $`u,v`$. It follows by integrating in $`x`$ and using $`a\ge\epsilon`$ that almost every point lies in one of the countably many positive-measure classes of equal unit vector.

On each such class the operator $`P`$ has the same row almost everywhere. Its nonzero eigenfunctions are constant there, so $`Pf`$ is constant there for every $`f\in L^2`$, and we may use the countably many dyadic tests to identify the row measures. In the graph on classes join two classes when their edge measure is positive, allowing a loop for now. Every class has a neighbor. For each class $`X_0`$ a deficient edge as above has endpoints in classes $`Y,Z`$ which together contain all neighbors of $`X_0`$. Neither endpoint class is $`X_0`$, since $`W`$ equals one within every class. Hence there are no loops. Each class has at most two neighbors and if there are two, they are adjacent to one another. There can be only one connected component. Otherwise $`P^k`$ vanishes across two components and two edges in different components contradict (6).

The class graph is therefore a single edge or a triangle. The operator $`P`$ vanishes on the orthogonal complement of the class indicators, since its range lies in their span and it is self-adjoint. In the normalized indicator basis its matrix has zero diagonal. Its at most three eigenvalues sum to zero and lie in $`[-1,1]`$. Consequently the sum of their squares is at most two, since either the positive or the negative eigenvalues have at most one member and the two absolute sums agree. But

```math
L\le\mu(X)=\mathop{\mathrm{tr}} W=\sum_j\lambda_j^k
\le\sum_j\lambda_j^2\le2 .
```

Here the trace identity uses the value one of $`W`$ within each class. This contradicts the assumed excess and finishes the proof.

## Verification and scope

The [finite checks](check_walks.py) test the support constraints, the integrated error bounds and the trace comparison on small examples. They do not certify the limit argument. The [regular high-girth result](RADIAL.md) also gives an eventual structural conclusion and an exact count. This proof gives an asymptotic bound under (1), with neither independent review nor Lean verification.
