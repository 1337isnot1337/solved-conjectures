# Nonnegative conventional matrix powers from cycles and walks

OpenAI Codex and Cinna Davis · 27 December 2026 · [Question 4.7](https://github.com/1337isnot1337/solved-conjectures/issues/1587)

**Partial result.** Let $A$ be an entrywise nonnegative real matrix of order $n\ge 3$ with nonnegative real spectrum. Draw the arrow $i\to j$ if $i\ne j$ and $a_{ij}>0$. A cycle here is a simple directed cycle of length at least two.

**Long-cycle corollary.** Suppose every cycle has length at least $n-1$. Then
```math
             A^{2n-3}(A+uI)^{-1}\ge 0\qquad (u>0)
```
entrywise. For diagonalizable $A$ this gives $A^t\ge 0$ for all real $t\ge 2n-4$. The bound is sharp within this class for every order. In fact [Colbrook's lower-bound family](https://github.com/ajt60gaibb/OpenProblemsInNLA/blob/faca5a23724b8c24a7106120f48169c9e0898981/references/colbrook-matrix-functions-2026-09-11/manuscripts/MF-15.tex) has just one cycle of length $n$.

**Cycles omitting two vertices.** For $n\ge6$ the [comparison of reciprocal polynomials](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/TWO.md) gives the same conclusion under the weaker assumption that each cycle has length at least $n-2$. This needs no extra test on the two omitted vertices.

The general [question of Han, Johnson and Paparella](https://arxiv.org/pdf/1407.7059v3#page=7) is open here. The test below also applies to much shorter cycles under a hypothesis on their complements. See [sources and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/SOURCES.md).

## A separate class with short cycles

The [diagonal dominance theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/DOMINANCE.md) proves the same resolvent inequality for all nonnegative matrices that are row diagonally dominant after positive diagonal similarity, including limits. It uses first returns of walks and has no spectral hypothesis. For the diagonalizable members with real nonnegative spectrum the power threshold is again sharp in every order.

## When every diagonal entry is at least half the spectral radius

For diagonalizable $A$ with nonnegative real spectrum and $`2\min_i A_{ii}\ge\rho(A)`$, the sharp threshold drops to $n-2$. The [proof by last visits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/LAZY.md) uses the binomial series on shorter paths and a beta integral on paths through all vertices. A [variance estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/LAZY-SOURCES.md) gives the same threshold if the smallest eigenvalue is positive and the largest is at most $`1+1/\sqrt n`$ times the smallest.

**Lean status:** partial. Lean proves the resolvent inequality for nonnegative matrices of order at least two that admit a positive diagonal scaling to row diagonal dominance. The extension to limits and the sharp threshold remain written proofs. See the [formalization notes](FORMALIZATION.md). The other arguments are written proofs. The exact checks cover examples and do not enter the proofs.

## A polynomial for each set

Write $`V=\{1,\ldots,n\}`$, $d_i=a_{ii}$, and use
```math
  p_U(x)=\det(xI-A[U,U]),\qquad p=p_V,\qquad
  b_S(x)=\prod_{i\in S}(x-d_i).
```
Empty products and determinants are one. Order the eigenvalues with multiplicity as $\lambda_1\ge\cdots\ge\lambda_n\ge 0$. Put
```math
 L_0(x)=1,\qquad L_k(x)=\prod_{i=1}^k(x-\lambda_i).
```
Call a polynomial of degree at most $n-1$ **admissible** if it is a nonnegative linear combination of $L_0,\ldots,L_{n-1}$. This includes zero.

**Theorem.** Let $S$ range over the vertex sets of simple directed paths, including single vertices. Suppose that for every such $S$ at least one of the following two polynomials is admissible.
```math
      p_{V\setminus S},\qquad
      G_S=b_S p_{V\setminus S}-p.                                      \tag{1}
```
Then the two inequalities of the long-cycle corollary hold.

**Cycle criterion.** It suffices for $p_{V\setminus U}$ to be admissible whenever $U$ is the union of the vertices of a nonempty collection of pairwise vertex-disjoint cycles. In particular, it suffices that every cycle have length at least $n-1$.

Indeed let $w(C)$ be the product of the entries on the arrows of $C$. Then
```math
    G_S(x)=\sum_{\mathcal C}
     \left(\prod_{C\in\mathcal C}w(C)\right)
             p_{V\setminus U(\mathcal C)}(x),                           \tag{2}
```
where the sum is over nonempty collections of pairwise vertex-disjoint cycles **each meeting** $S$, and $U(\mathcal C)$ is their vertex union.

To prove (2), expand $p$ by permutations, keeping the diagonal factors $x-d_i$ together. Each nontrivial permutation cycle contributes $-w(C)$. The first term $b_S p_{V\setminus S}$ retains just the collections avoiding $S$. Thus for any collection of $k$ cycles of which $j\ge 1$ meet $S$, its sign in the difference is $(-1)^{k+1}$. In the right hand side of (2) it arises by first picking any nonempty subcollection of those $j$ and then picking the remaining cycles from the complementary determinant. The total sign is
```math
        \sum_{a=1}^j\binom ja(-1)^{k-a}=(-1)^{k+1}.
```
This also shows that $G_S$ has degree at most $n-2$. For the long-cycle condition each complement has size at most one. Both $1$ and $x-d_i=L_1(x)+\lambda_1-d_i$ are admissible, since $d_i\le\lambda_1$ by spectral radius monotonicity.

## Proof of the theorem

For $u>0$ set $m=2n-3$ and $f(x)=x^m/(x+u)$. All derivatives of $f$ through order $m$ are nonnegative on the nonnegative half-line. Indeed
```math
             f^{(m)}(x)=\frac{m!\,u^m}{(x+u)^{m+1}},
```
and the lower derivatives vanish at zero. For any list of $q$ nonnegative real nodes $\mu_1,\ldots,\mu_q$ with $1\le q\le m+1$, the integral
```math
  \frac{1}{2\pi i}\int_\Gamma
             \frac{f(x)}{\prod_{j=1}^q(x-\mu_j)}\,dx                    \tag{3}
```
is nonnegative. Here $\Gamma$ is a positively oriented simple contour enclosing the nodes and excluding $-u$. The integral is the divided difference of order $q-1$, so the mean value theorem applies at distinct nodes. Coalescing nodes follows by continuity on the same contour.

The simple path formula, as used by [Li, Lemma 4.1](https://doi.org/10.5281/zenodo.25029612), gives
```math
 (xI-A)^{-1}_{ij}
   =\sum_{P:i\to j} w(P)\,\frac{p_{V\setminus S(P)}(x)}{p(x)}.          \tag{4}
```
Here $P$ visits each vertex at most once, $S(P)$ is its vertex set and $w(P)$ is the product of its arrow weights. On the diagonal use only the path of length zero with weight one. For $i\ne j$, differentiate $p$ with respect to $a_{ji}$. The derivative is the negative of the $(i,j)$ entry of the adjugate. Each cycle using the marked arrow opens into precisely one simple path from $i$ to $j$, with the remaining vertices contributing the complementary determinant.

Integrate (4) against $f(x)/(2\pi i)$ on a contour enclosing $[0,\lambda_1]$ and excluding $-u$. This gives $f(A)_{ij}$ by the matrix functional calculus. We check nonnegativity path by path, putting $S=S(P)$ and $s=|S|$.

* If $p_{V\setminus S}$ is admissible, each $L_k$ in its expansion cancels $k$ factors in $p$. The remaining integral has $n-k$ nodes, so (3) applies. This always handles $s\ge n-1$.
* Otherwise $s\le n-2$ and $G_S$ is admissible. Use
```math
          \frac{p_{V\setminus S}}p
          =\frac{1}{b_S}+\frac{G_S}{b_S p}.                            \tag{5}
```
The first term gives $s$ nodes. Each $L_k$ in the second term gives $n+s-k$ nodes, at most $2n-2=m+1$. All are eigenvalues or diagonal entries of $A$, and all coefficients are nonnegative. The extra nodes in (5) contribute to the two integrals separately even when they were removable poles in (4).

This proves the resolvent inequality. For $0\lt\theta\lt 1$ the beta integral gives
```math
       A^{m-1+\theta}=\frac{\sin(\pi\theta)}{\pi}
       \int_0^\infty u^{\theta-1} A^m(A+uI)^{-1}\,du.
```
For a diagonalizable matrix this follows eigenvalue by eigenvalue, with both sides zero at a zero eigenvalue. Integer powers of $A$ are nonnegative. Multiplying by them gives every stated real exponent.

## Other ways to use the test

Under the hypotheses of the theorem, let $h$ be the largest size of a path vertex set for which the first polynomial in (1) fails the test. Put $h=0$ if there are no such paths. The same proof works with $m=n+h-1$, so the power threshold becomes $n+h-2$. If a complement has two vertices $a,b$, its polynomial is
```math
 L_2+(\lambda_1+\lambda_2-d_a-d_b)L_1+
           p_{\{a,b\}}(\lambda_1)L_0.
```
The constant here is nonnegative since $\lambda_1$ dominates the spectral radius of the principal submatrix. This recovers the two-vertex trace test in Li's proof. Thus, for instance, if every cycle visits at least $n-2$ vertices, it suffices to check the sum of the two omitted diagonal entries against $\lambda_1+\lambda_2$ for each cycle omitting two vertices.

For a complement $B$ of size $r\ge 1$, a more restrictive but simple sufficient condition is $\rho(A[B,B])\le \lambda_r$. Expand $p_B$ in powers of $x-\lambda_r$. Its coefficients are nonnegative since its real roots are at most $\lambda_r$ and each conjugate pair contributes a quadratic with nonnegative coefficients in that variable. For $j\lt r$, multiplication of $L_j$ by $x-\lambda_r$ gives $L_{j+1}+(\lambda_{j+1}-\lambda_r)L_j$. Induction through degree $r$ proves admissibility. The convention when $B$ is empty remains $p_B=1$.

## When both initial tests fail

For each odd $n\ge7$, set $g=n-2$, $d_1=0$ and $d_i=4i$ for $2\le i\le n$. Take a directed cycle in the order $1,2,\ldots,n,1$ and add the arrow $g\to1$, all arrows of weight one. This matrix satisfies the [two-omission theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/gdn-powers/TWO.md). It cannot be a limit of matrices with scaled row diagonal dominance, since the full cycle has positive weight and the product of the diagonals is zero.

Put $`S=\{1,\ldots,g\}`$ and $B=V\setminus S$. Then
```math
             p=(b_S-1)b_B-1,\qquad p_B=b_B,\qquad G_S=b_B+1.
```
At zero the characteristic polynomial is negative. At one and at each $d_i\pm1$ for $i\ge2$ it has the sign of $b_V$. Indeed at these points $|b_S|\ge3$ and $|b_B|\ge3$. Hence there is one simple root in each of $(0,1)$ and $(d_i-1,d_i+1)$ for $i\ge2$. Both largest roots lie above $d_g+1$, where $1/(b_S-1)$ decreases strictly. At these roots $b_B=1/(b_S-1)$, giving
```math
          0>b_B(\lambda_1)-b_B(\lambda_2)
            =(\lambda_1-\lambda_2)(\lambda_1+\lambda_2-d_{n-1}-d_n).
```
The path through $1,2,\ldots,g$ therefore fails both Newton tests in (1). Its two quadratics have the same negative coefficient of $L_1$.
