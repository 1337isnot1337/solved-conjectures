# Positive factorization after a change of low rank

[Original question and normalization](README.md) · [Sharp fractional-power theorem](rank-update.md) · [Checks](check_rank_update.py) · [Issue 1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513)

**Partial result.** We give a bound in terms of the distance of a resolvent to a matrix with simple spectral projections. In particular, if a positive semidefinite matrix differs by rank at most $r$ from a positive semidefinite block diagonal matrix with blocks of order at most $s$, then its Balan–Jiang ratio is

```math
 O\left(\frac{s+r}{\log^2(2+s+r)}\right)
 \tag{1}
```

in every ambient dimension. The update may have either sign, and the comparison matrix can have arbitrarily large norm. No sparsity, conditioning or eigenvalue-count assumption inside the blocks is required. The proof also covers non-coordinate subspaces with a bound on the entrywise modulus of the relevant matrix functions.

## 1. Comparison at the inverse logarithmic scale

For a nonzero positive semidefinite $A$ remove its zero rows and columns and put

```math
 d_i=\sum_j |A_{ij}|,\quad D=\mathop{\mathrm{diag}}(d_i),\quad
 B=D^{-1/2}AD^{-1/2},\quad
 R(A)=\frac{\gamma_+(A)}{\sum_i d_i}.
```

We use $`\rho(M)=\|\,|M|\,\|_{2\to2}`$. By the [normalization argument](README.md#normalization), $\rho(B)=1$ and $`R(A)\le\rho(\sqrt B)^2`$. For an integer $m\ge2$ put $`G=(I+m^2B)^{-1}`$. Let $J$ be **any** positive contraction of the same order. Write

```math
 \sigma(J)=\sup_{0\le t\le1} \rho(\mathbf1_{[0,t]}(J)).
```

The projections are in the original coordinate system. For an orthogonal projection, the regular norm may be much larger than one. Write $`\|\cdot\|_1^{\rm tr}`$ for the trace norm.

**Comparison theorem.** There is an absolute constant $C$ such that

```math
 R(A) \le C\left(7^{8m}+
          \frac{\sigma(J)^2+\|G-J\|_1^{\rm tr}}{m^2}\right).
 \tag{2}
```

One can replace $\sigma(J)$ in (2) by a constant times the regular norm bound for the single bounded function of $J$ used below.

### Proof

Use (4) of the [fractional-power proof](rank-update.md#1-a-polynomial-with-a-controlled-residual) with $\alpha=1/2$. In its notation $`m E_m(x)=Q_m(u) I_m(u)`$ with $u=m^2 x$. As a function of

```math
 z=\sqrt{u/(1+u)}
```

the right side has a uniform Lipschitz constant. Indeed $`0\le I_m(u)\le\sqrt u`$, and differentiating its integral gives $`0\le I'_m(u)\le1/(2\sqrt u)`$ for $u>0$ by dropping the denominator $Q_m(-v)\ge1$ and differentiating the integral for $\sqrt u$. Differentiation on compact subintervals of $u>0$ is justified by the integrable differentiated majorant. Thus the derivative of the product is bounded by

```math
 C(1+u)^{-4}(\sqrt u+1/\sqrt u)
 \le C' \frac{dz}{du},\qquad
 \frac{dz}{du}=\frac1{2\sqrt u(1+u)^{3/2}} .
```

Continuity includes zero. Extend this function constantly from the endpoint at $u=m^2$ to $z=1$, calling the extension $g_m$. Its supremum and total variation are bounded absolutely.

For positive matrices $X,Y$, the square-root trace inequality is

```math
 \|\sqrt X-\sqrt Y\|_F^2\le\|X-Y\|_1^{\rm tr}.
```

For completeness let $P=\sqrt X$, $Q=\sqrt Y$, $W=P-Q$. Pair $`X-Y=PW+WQ`$ with the sign of $W$. The trace pairing is $`\mathop{\mathrm{tr}}(|W|(P+Q))`$, at least $`\mathop{\mathrm{tr}}W^2`$, since in a basis diagonalizing $W$ the diagonal of $P+Q$ dominates that of $|W|$. The sign has operator norm at most one.

Now $`m E_m(B)=g_m(\sqrt{I-G})`$. Applying the Frobenius Lipschitz estimate from the [upper bound](rank-update.md#2-upper-bound) and the square-root inequality gives

```math
 \|m E_m(B)-g_m(\sqrt{I-J})\|_F^2
 \le C\|G-J\|_1^{\rm tr}.
```

The function $`t\mapsto g_m(\sqrt{1-t})`$ has uniformly bounded variation and supremum. Ordering the eigenvalues of $J$ and summing by parts expresses its matrix function as a linear combination of the initial spectral projections with absolute coefficient sum bounded by that variation plus the supremum. Thus $`\rho(g_m(\sqrt{I-J}))\le C\sigma(J)`$. Add the polynomial term of regular norm at most $`3\cdot7^{4m}`$ and square to prove (2).

## 2. Low-rank changes, separators and spectral projections

For any positive semidefinite comparison $A_0$, compress it to the surviving coordinates of $A$ and use $`B_0=D^{-1/2}A_0D^{-1/2}`$ with the **same** $D$. With $`J=(I+m^2B_0)^{-1}`$ the difference $G-J$ has operator norm at most one and rank at most $`r=\mathop{\mathrm{rank}}(A-A_0)`$ by the inverse difference identity. The bound $\sigma(J)$ is independent of $m$, since it uses the upper spectral projections of $B_0$. It follows that

```math
 R(A)\le C \frac{L}{\log^2(2+L)},\qquad L=\sigma(J)^2+r.
 \tag{3}
```

Indeed take $`m=\max(2,\lfloor\log(2+L)/(16\log 7)\rfloor)`$ in (2). For a block diagonal comparison with largest block size $s$, the spectral projections have the same blocks and each block has Frobenius norm at most $\sqrt s$. This proves (1). In particular deleting $q$ vertices from the support graph and leaving components of order at most $s$ gives (1) with $r=2q$, by zeroing the corresponding rows and columns. The remaining blocks need no common eigenbasis.

A second comparison follows directly from [the sharp update theorem](rank-update.md). If $`\rho(B_0)\le1`$, then

```math
 R(A)^{1/2}\le \rho(\sqrt{B_0})+
                  C\frac{\sqrt r}{\log(2+r)}.
 \tag{4}
```

For example, consider the [polynomial obstruction](polynomial-limit.md), the stochastic circulant with multiplier $`(1-q)^2/|1-q e^{i\theta}|^2`$ for $0<q<1$. Its positive square root has nonnegative entries and row sum one. Indeed the square-root multiplier is the product of $1-q$ and the two conjugate series for $`(1-q e^{i\theta})^{-1/2}`$, whose coefficients in the two respective directions are nonnegative and absolutely summable. Grouping them modulo the order gives the assertion. Thus if $B$ differs by rank $r$ from such a circulant, $`R(A)\ll1+r/\log^2(2+r)`$. The obstruction to the columnwise polynomial error estimate survives as a warning about that method, but these low-rank modifications cannot by themselves attain the current general upper scale when $r=o(n)$.

**Necessary condition.** If $`R(A)\ge c n/\log^2(2+n)`$ in dimension $n$, take $`m=\lfloor\log(2+n)/(16\log 7)\rfloor`$ in sufficiently large dimension. Then **every** positive contraction $J$ satisfies

```math
 \sigma(J)^2+\|G-J\|_1^{\rm tr} \ge c' n
```

for some $c'>0$ depending only on $c$. This adds a condition on spectral projections to the [spectral concentration requirement](bands.md). For example, at least one upper spectral projection of $B$ must have regular norm of order $\sqrt n$. Such a projection and its complement both have rank of order $n$, by the Frobenius bound and the triangle inequality.

## 3. Paths with nonconstant blocks

Here is a use of (3) with potentially large connected components. Consider an already normalized matrix $B$ on $T$ time slices of width $N$. Suppose it differs by rank $r$ from a positive semidefinite matrix which, after orthogonal or unitary changes of basis $O_t$ at the slices, is $`H\otimes I_N`$ for a positive semidefinite tridiagonal $H$. Assume each transition $`O_t^* O_{t+1}`$ has at most $d$ nonzero entries per row and column, for fixed $d\ge2$. When $`T\asymp\log N`$ and $r=O(N)$,

```math
 R(A)\ll_d \frac{n}{\log^3(2+n)},\qquad n=NT ,
 \tag{5}
```

where constants also depend on the bounds in the two assumptions.

Cut into consecutive intervals of length at most $`h=\max(1,\lfloor\log N/(2\log d)\rfloor)`$ by zeroing the cross blocks. This adds at most $`2N\lfloor(T-1)/h\rfloor=O_d(N)`$ to the rank change and preserves positivity of the comparison. Within an interval each spectral projection has blocks $`P_{ij}O_i^* O_j`$ for a scalar projection $P$ on at most $h$ time coordinates. The transition product has at most $d^h$ nonzeros per row and column and norm one. Its regular norm is at most $`d^{h/2}`$ by Cauchy–Schwarz and the row and column sum bound. Applying the block norm inequality to the slice norms, the projection has regular norm at most $`d^{h/2}\rho(P)\le d^{h/2}\sqrt h`$. Hence its square is at most $`h d^h=O_d(N)`$ and (3) proves (5). No spectral assumption on $H$ or randomness assumption on the transitions is required.

In the [random path lower bound](paths.md) take width $bN$. The absolute row sums before normalization depend only on time, because at each transition every row and column has the same absolute sum, and the endpoint penalties average copies. After dropping the two endpoint penalties the transported scalar form may have negative eigenvalues. To obtain a positive comparison, instead retain only the interior principal submatrix, setting both endpoint rows and columns of blocks to zero. This costs rank at most $4bN$ and makes the transported scalar matrix positive semidefinite, with the same diagonal normalization on the interior. The lower bound $`\gg n/(\log^3 n\log\log n)`$ thus applies to examples in the class of (5). It shows that the bound as a function of $L$ in (3) is attained within a factor $O(\log\log L)$ with the indicated comparisons. The sharper [moving-cut proof](path-order.md) determines the order on that particular distribution.

## 4. Sources and scope

The target is [Bandeira, Oberwolfach Report 21/2024, Open Problem 11, p. 1174](https://ems.press/content/serial-article-files/49476#page=12), for the whole positive semidefinite cone. We obtain an exact order for the auxiliary rank perturbation problem and structural upper bounds for that target. We do not deduce the sharp unrestricted order from (1) or (5).

I used the [source audit](REVIEW.md), [path audit](paths-audit.md), [Balan–Jiang](https://arxiv.org/abs/2409.20372), [Bandeira–Mixon–Steinerberger](https://arxiv.org/abs/2405.06154), [Vaseghi's record](https://doi.org/10.5281/zenodo.25090762), and the elementary integral for fractional powers. Related low-rank matrix-function work includes [Beckermann, Kressner and Schweitzer](https://arxiv.org/abs/1707.03045), [rational Krylov updates](https://arxiv.org/abs/2008.11501) and [low-rank updates of matrix square roots](https://arxiv.org/abs/2201.13156). I found no previous sharp regular-norm rank bound or unrestricted order estimate in the bounded search of 12 December 2026. The refresh covered the source and author pages, identifiers and equivalent optimization terms, regular norms and entrywise moduli, fractional powers and rank updates, recent papers, DataCite including Zenodo, Crossref, Hexagon, Palomar, GitHub issues, PRs, personal repositories, both branches, and the formal and research indexes in the linked audit. Some checks used saved indexes. OpenAlex citations and the arXiv export query were throttled, and Semantic Scholar citation calls were throttled or had no matching record. The two earlier growth papers and the separate projector estimates do not resolve the sharp order for general matrices.

Run `python3 research/balan-jiang-factorization/check_rank_update.py` with assertions enabled. The [exact checks](check_rank_update.py) cover the polynomial identities and signs, inverse formula, rank changes and normalized Hadamard products. The asymptotic proof is written. Author checks only for Cinna Davis's project by OpenAI Codex. No independent review, peer review or Lean verification claimed.
