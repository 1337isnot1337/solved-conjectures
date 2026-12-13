# Quantum Schrijver inequalities and the Bethe free energy of mixed discriminants

**Written proof.** [Eriksson, Conjecture 1.1, equations (7) and (8)](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=3) holds in all dimensions. For the [questions on page 19](https://airr.science/papers/ARR-2026-3CBHQHXKXX9VPRWM/versions/v1/ARR-2026-3CBHQHXKXX9VPRWM-v1.pdf#page=19), the answer to 8.1 is yes and the answer to 8.3 is no. The proposed variational **lower** estimate holds on arbitrary positive definite inputs. The proposed upper estimate fails by an unbounded factor even in dimension two. We give an exact variational identity explaining how a change of coordinates restores a dimension-only bound.

## Statements

For a tuple $`A=(A_1,\ldots,A_n)`$ of Hermitian positive semidefinite matrices of order $`n`$, use the coefficient normalization
```math
 D(A)=[z_1\cdots z_n]\det\left(\sum_i z_i A_i\right).
```
Let $`\mathcal D_n`$ consist of the positive semidefinite matrices of trace one, and let $`\mathcal Q_n`$ consist of the tuples in $`\mathcal D_n^n`$ with sum $`I`$. Use natural logarithms, functional calculus and $`0\log 0=0`$.

**Theorem 1.** For $`n\ge2`$ and $`A\in\mathcal Q_n`$,
```math
 \begin{aligned}
 D\big((A_i(I-A_i))_i\big)&\ge\prod_i\det(I-A_i),
 \\ D(A)&\ge\exp\left(\sum_i\mathrm{tr}\big[(I-A_i)\log(I-A_i)\big]\right).
 \end{aligned}
```

For a positive definite matrix $`X`$ and a tuple of positive definite matrices $`A`$, define
```math
 \begin{aligned}
 h(x)&=-x\log x+(1-x)\log(1-x),
 \\ f(X,P)&=\mathrm{tr}\big[P\log X+h(P)\big],
 \\ \beta(X)&=\max_{P\in\mathcal D_n} f(X,P),
 \\ M(A)&=\max_{Q\in\mathcal Q_n}\sum_i f(A_i,Q_i).
 \end{aligned}
```
Thus $`M`$ is the optimized quantum Bethe free energy in equation (6) of the source. The sum of the individual maxima $`\beta`$ relaxes the constraint $`\sum Q_i=I`$.

**Theorem 2.** For arbitrary positive definite inputs let $`SAS`$ denote the tuple $`(SA_iS)_i`$. The following extrema are attained and agree.
```math
 \Gamma(A):=
 \min_{\substack{S\succ0\\ \det S=1}}\sum_i\beta(SA_iS)
 =
 \max_{\substack{S\succ0\\ \det S=1}} M(SAS).
```
Moreover,
```math
 M(A)\le\Gamma(A)\le\log D(A).
```
When the matrices commute, $`M(A)=\Gamma(A)`$. For $`n\ge2`$ there is also the elementary upper estimate
```math
 D(A)\le\left(\frac{n}{n-1}\right)^{n(n-1)}\exp\Gamma(A).
```
Thus one may optimize over coordinates on the lower side while preserving a bound on the approximation factor. For $`n=1`$, $`M(A)=\Gamma(A)=\log D(A)`$.

**Theorem 3.** For every fixed $`n\ge2`$ the ratio $`D(A)\exp(-M(A))`$ is unbounded on positive definite inputs, even with trace one for every matrix. In particular it can exceed $`2^{n/2}`$.

## A determinant paired with a product of linear forms

The main input to Theorem 1 is [Anari and Oveis Gharan, Theorem 1.1, equation (4)](https://arxiv.org/pdf/1702.02937#page=3). For multiaffine real stable polynomials $`p,q`$ with nonnegative coefficients in variables indexed by $`E`$ and $`0\le\alpha_e\le1`$, it gives
```math
 \sum_{T\subseteq E}p_Tq_T\ \ge
 \left(\prod_{e\in E}\alpha_e^{\alpha_e}(1-\alpha_e)^{1-\alpha_e}\right)
 \mathrm{cap}_\alpha(p)\,\mathrm{cap}_\alpha(q),\qquad
 \mathrm{cap}_\alpha(p)=\inf_{z\gt0}\frac{p(z)}{\prod_e z_e^{\alpha_e}}.
```
Here $`p_T`$ is the coefficient of the monomial indexed by $`T`$, so multiaffinity identifies the pairing with $`q(\partial)p(0)`$. Use $`0^0=1`$. The authors apply this theorem to Schrijver's permanent inequality in their Section 3.

**Lemma.** Let $`E`$ be partitioned into $`n`$ groups $`E_i`$. Take unit vectors $`v_e\in\mathbb C^n`$ and weights $`w_e\gt0`$. Suppose $`\alpha_e\ge0`$ satisfy
```math
 \sum_{e\in E_i}\alpha_e=1,\qquad
 \sum_e\alpha_e v_ev_e^*=I .
```
For $`B_i=\sum_{e\in E_i} w_e v_ev_e^*`$ one has
```math
 \log D(B)\ge\sum_e\big(\alpha_e\log w_e+h(\alpha_e)\big).
```

**Proof.** By multilinearity and the rank-one identity
```math
 D((u_iu_i^*)_i)=|\det[u_1\ \cdots\ u_n]|^2,
```
the discriminant is a sum over transversals with nonnegative terms. Thus we can discard all vectors with $`\alpha_e=0`$ for the lower bound. On the remaining indices take
```math
 p(z)=\det\left(\sum_e z_e v_ev_e^*\right),\qquad
 q(z)=\prod_i\left(\sum_{e\in E_i} w_e z_e\right).
```
Cauchy–Binet gives multiaffinity and nonnegative real coefficients for $`p`$. If all variables have positive imaginary parts then the pencil has positive definite imaginary part by the spanning condition, proving real stability. The properties of $`q`$ follow from the disjoint groups and positive weights. The coefficient pairing equals the transversal sum.

At $`z=\alpha`$, $`p=1`$ and $`\partial_e p=\mathrm{tr}(v_ev_e^*)=1`$. Thus the weights $`p_T\prod_{e\in T}\alpha_e`$ sum to one and the total weight of terms containing $`e`$ is $`\alpha_e`$. Weighted AM–GM applied to the monomials of $`p`$, and separately in every group of $`q`$, gives
```math
 p(z)\ge\prod_e(z_e/\alpha_e)^{\alpha_e},\qquad
 q(z)\ge\prod_e(w_ez_e/\alpha_e)^{\alpha_e}.
```
Substitution in the pairing inequality yields the lemma.

**Proof of Theorem 1.** First take $`A_i\succ0`$. Use an eigenbasis for each matrix as its group and take $`\alpha_e`$ to be the corresponding eigenvalues. The two balancing conditions are exactly the trace and sum assumptions. Each eigenvalue is strictly between zero and one. For $`w_e=\alpha_e(1-\alpha_e)`$ the summand in the lemma becomes $`\log(1-\alpha_e)`$. For $`w_e=\alpha_e`$ it becomes $`(1-\alpha_e)\log(1-\alpha_e)`$. These are the two assertions after exponentiating. Replace every $`A_i`$ by $`(1-\varepsilon)A_i+\varepsilon I/n`$ and let $`\varepsilon\downarrow0`$ for the general case.

## The comparison under congruence

Both the mixed discriminant and $`\Gamma`$ are invariant under simultaneous congruences $`A_i\mapsto T A_i T^*`$ with $`|\det T|=1`$. For $`D`$ this follows by taking determinants. For $`\Gamma`$, polar decomposition and unitary invariance of $`\beta`$ let us optimize over all such $`T`$, a group. We justify existence of the minimum below.

For any positive definite $`X,S`$ the eigenvalues of $`L=\log X+2\log S`$ are majorized by those of $`\log(SXS)`$. Here is a direct verification. If $`SXS\preceq tI`$, then $`X\preceq t S^{-2}`$. Operator monotonicity of the logarithm gives $`L\preceq(\log t)I`$. One can see the monotonicity by integrating the difference of the resolvents $`(Y+sI)^{-1}`$ over $`s\ge0`$, using order reversal under inversion. Apply this largest-eigenvalue comparison to the $`k`$th exterior powers of $`X,S`$. The logarithm of an exterior power acts on a wedge by inserting the original logarithm at each position and summing, as follows by diagonalization. This action is linear in the logarithm. Thus the left largest eigenvalue becomes the sum of the top $`k`$ eigenvalues of $`L`$, and the right is the sum of the top $`k`$ eigenvalues of $`\log(SXS)`$. Equality for $`k=n`$ follows from determinants.

The function $`L\mapsto\beta(e^L)`$ is a supremum of affine functions and is unitarily invariant. It is therefore nondecreasing under eigenvalue majorization, since a majorized vector is a convex combination of permutations of the other vector. Hence for every $`P\in\mathcal D_n`$
```math
 \beta(SXS)\ge\beta(e^{\log X+2\log S})
 \ge f(X,P)+2\mathrm{tr}(P\log S).
```
Taking $`X=A_i,P=Q_i`$ and summing cancels the last term when $`Q\in\mathcal Q_n`$ and $`\det S=1`$. This proves $`M(A)\le\Gamma(A)`$. Invariance now gives $`M(TAT^*)\le\Gamma(A)`$ for every allowed congruence.

## Balancing at a minimum

First, $`P\mapsto\mathrm{tr}\,h(P)`$ is concave on $`\mathcal D_n`$. To check this on the probability simplex write $`H(p)=\sum_j h(p_j)`$. On the interior,
```math
 h''(x)=\frac{2x-1}{x(1-x)}.
```
Only a single coordinate, say $`p_1\gt1/2`$, can contribute a positive second derivative. Put $`r=1-p_1`$ and $`g(x)=x(1-x)/(1-2x)`$ for $`0\lt x\lt1/2`$. As $`g(x)/x`$ increases, $`\sum_{j\gt1}g(p_j)\le g(r)`$. For a tangent vector $`u`$ with $`\sum_j u_j=0`$, Cauchy–Schwarz yields
```math
 \frac{u_1^2}{g(r)}
 \le\sum_{j\gt1}\frac{u_j^2}{g(p_j)}.
```
Thus the second variation of $`H`$ is nonpositive. Continuity includes the boundary. For matrices, take a basis diagonalizing a convex combination. In that basis the diagonal of each summand is a doubly stochastic image of its spectrum, so its $`H`$ is at least $`H`$ of its spectrum by symmetry and concavity. Applying simplex concavity to the combined diagonal proves the matrix assertion. In particular each set of maximizers for $`\beta`$ is nonempty, compact and convex.

A minimizer for $`\Gamma(A)`$ exists. Indeed, if $`A_i\succeq aI`$ for all $`i`$ with $`a\gt0`$, evaluation at a top rank-one projector gives
```math
 \beta(SA_iS)\ge\log\lambda_{\max}(SA_iS)
 \ge\log a+2\log\lambda_{\max}(S).
```
An upper bound on the objective bounds the largest eigenvalue of $`S`$ and, by its determinant, bounds the smallest away from zero. Continuity on the resulting compact sublevel set suffices.

Fix a minimizer, put $`B_i=SA_iS`$, and let $`\mathcal P_i`$ denote the maximizing set for $`\beta(B_i)`$. Every $`P\in\mathcal P_i`$ commutes with $`B_i`$. Indeed, varying $`P`$ along $`e^{tK}Pe^{-tK}`$ for skew-Hermitian $`K`$ preserves its spectrum, so stationarity gives $`\mathrm{tr}(K[P,\log B_i])=0`$ for all such $`K`$.

For traceless Hermitian $`H`$ consider the allowed congruence $`B_i(t)=e^{tH/2}B_i e^{tH/2}`$. The right derivative at zero is
```math
 \left.\frac{d}{dt}\right|_{0+}\beta(B_i(t))
 =\max_{P\in\mathcal P_i}\mathrm{tr}(PH).
```
To see this, first hold a maximizer $`P`$ fixed. In a common eigenbasis, the diagonal differential of $`\log B_i`$ divides the diagonal of the perturbation by the corresponding eigenvalues. This follows directly by differentiating the resolvent integral. For the perturbation $`(HB_i+B_iH)/2`$ one obtains $`\mathrm{tr}(PH)`$ as the derivative of $`f`$. These derivatives give lower bounds on the lower right derivative of the maximum. Conversely, choose maximizers at positive times tending to zero and pass to a converging subsequence. Its limit maximizes at zero. The first-order expansion in the matrix variable is uniform over $`P\in\mathcal D_n`$, because the variable term is linear in $`P`$. Subtracting the zero-time value for each of the chosen maximizers gives the matching upper bound on the limsup.

Since $`B`$ minimizes over the whole congruence group, for every such $`H`$ we have
```math
 0\le \max_{P_i\in\mathcal P_i}
 \mathrm{tr}\left[H\left(\sum_iP_i-I\right)\right].
```
The possible matrices inside the parentheses form a compact convex set of traceless Hermitian matrices. It contains zero, since otherwise the negative of its element nearest zero in Frobenius norm gives a strict separator. Choose $`P_i`$ accordingly. Thus
```math
 \sum_iP_i=I,\qquad M(B)=\sum_i\beta(B_i)=\Gamma(A).
```
Together with the comparison under congruence this proves the extrema identity in Theorem 2.

**Proof of the lower bound.** Choose within each group a simultaneous eigenbasis for $`P_i,B_i`$, with eigenvalues $`\alpha_e,w_e`$, respectively. There is no need for different groups to commute. The lemma gives
```math
 \log D(A)=\log D(B)\ge\sum_i f(B_i,P_i)=\Gamma(A).
```
This argument allows boundary maximizers and requires no preexisting matrix scaling of the form $`B_i=c_iP_i(I-P_i)`$.

**Commuting case.** In a shared eigenbasis minimize the sum of the $`\beta`$ terms over positive diagonal $`S`$ of determinant one. Existence holds as above. Repeat the derivative and separation argument with diagonal traceless $`H`$, obtaining maximizers whose sum has unit diagonal. Replacing each maximizer by its diagonal preserves maximality by the diagonal concavity argument. These diagonal maximizers now sum to $`I`$. The identity $`\log(SA_iS)=\log A_i+2\log S`$ shows that their total value on the original tuple is the diagonal minimum. Hence $`M(A)`$ is at least that minimum, which is at least $`\Gamma(A)`$. The reverse bound has already been proved.

**Proof of the dimension-only upper estimate.** The rank-one expansion and Hadamard's inequality give $`D(B)\le\prod_i\mathrm{tr}(B_i)`$. Evaluating $`\beta(X)`$ at $`X/\mathrm{tr}(X)`$ with eigenvalues $`p_j`$ of this density matrix gives
```math
 \beta(X)\ge\log\mathrm{tr}(X)+\sum_j(1-p_j)\log(1-p_j)
 \ge\log\mathrm{tr}(X)+(n-1)\log(1-1/n).
```
The second inequality is Jensen's inequality. Apply this to the minimizing tuple $`B`$ and exponentiate.

## Failure of the proposed upper bound

**Proof of Theorem 3.** First take $`n=2`$, $`u=(1,0)^t`$, $`v=(\sqrt3/2,1/2)^t`$, and set
```math
 P=uu^*,\qquad R=vv^*,\qquad
 A_1=P+\varepsilon(I-P),\qquad A_2=R+\varepsilon(I-R)
```
for $`0\lt\varepsilon\lt1`$. Since $`Q_2=I-Q_1`$, the entropy terms cancel. The eigenvalues of $`R-P`$ are $`\pm1/2`$. Consequently
```math
 \begin{aligned}
 M(A)
 &=\log\det A_2+\lambda_{\max}(\log A_1-\log A_2)
 \\ &=\log\varepsilon+\lambda_{\max}\big((R-P)\log\varepsilon\big)
 =\tfrac12\log\varepsilon.
 \end{aligned}
```
The rank-one term from $`u,v`$ gives $`D(A)\ge1/4`$. At $`\varepsilon=1/256`$, the proposed upper bound is $`2\exp M(A)=1/8`$.

More generally, choose linearly independent unit vectors $`u_i`$ that do not form an orthonormal basis, put $`P_i=u_i u_i^*`$ and take $`A_i=P_i+\varepsilon(I-P_i)`$. We have
```math
 \delta:=\min_{Q\in\mathcal Q_n}\sum_i\mathrm{tr}(Q_i(I-P_i))\gt0.
```
Otherwise compactness gives a tuple with each $`Q_i`$ supported on the corresponding line, so $`Q_i=P_i`$. Their sum being $`I`$ would make the square matrix with columns $`u_i`$ unitary. With $`C_n=\max_{Q\in\mathcal Q_n}\sum_i\mathrm{tr}\,h(Q_i)`$ finite, we obtain
```math
 M(A)\le C_n+\delta\log\varepsilon,\qquad
 D(A)\ge|\det[u_1\ \cdots\ u_n]|^2\gt0.
```
The ratio diverges as $`\varepsilon\downarrow0`$. Dividing each matrix by its trace preserves the ratio because $`\mathrm{tr}(Q_i)=1`$.

This refutes the quantifiers of Problem 8.3. The example does not test a restriction to tuples also summing to $`I`$. The [order-three supplement](sharp-three.md) proves the first assertion in Problem 8.2. The [cyclic construction](principal-minors.md) answers its asymptotic question.
