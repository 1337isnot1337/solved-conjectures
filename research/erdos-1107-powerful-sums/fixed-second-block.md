# Square-root cancellation with the second block held fixed

Put $a=r+1$, $b=r$, $s=r+1$, with $r\ge3$ and $p\nmid2ab$. For every $v\in(\mathbb F_p^\times)^s$ and every $m\in(\mathbb F_p^\times)^s$, the nonnegative [minimal zero-sum indicator](minimal-subsums.md) satisfies

```math
\left|\sum_{u\in\mathbb F_p^s} M_p(u,v)e_p(m\cdot u)\right|
    \ll_r p^{(s-1)/2}.
```

This is uniform in *both* the fixed primal factors and the frequencies. It saves an additional square root over multiplying the individual one-variable Weil bounds. Holding $v$ fixed is needed for summing prime-modulus frequency orbits against a small positive box.

### The one-variable family

For a finite field of size $k$ with nontrivial additive character $\psi$ put $A(t)=\sum_x\psi(x+tx^a)$, for $t\ne0$. In a field containing the multiplicative characters of order dividing $a$, set $`T=\mu_a\setminus\{1\}`$ in the character group, $C=\prod_{\rho\in T}G(\rho)$, and $c=-1/a^a$. Then

```math
A(t)=\frac{k}{C}\sum_{\prod x_\rho=c/t}
         \prod_{\rho\in T}\rho(x_\rho)\,\psi\left(\sum_{\rho\in T}x_\rho\right).
```

The Mellin transform of $A-1$ is $G(\chi)G(\bar\chi^a)$. Hasse–Davenport multiplication and the dual Gauss pair give the claimed transform for nontrivial $\chi$, as in the [two-variable calculation](kloosterman-fibre.md). At $\chi=1$ the Mellin transforms of $A-1$ and $A$ are respectively $1$ and $k$, which verifies the constant. The [cyclotomic specialization](check_mellin.py) matched this identity at 124 parameters in four split fields.

On the original prime field, $-A$ is the trace of a lisse pure weight-one sheaf of rank $r$ on the nonzero parameter line. For Fu's one-dimensional affine theorem the exponents are $1,a$, the outer vertex is $a$ prime to $p$, and the normalized length minus the origin face is $a-1$. Cohomological degree one accounts for the minus sign. Over a splitting field it is the twisted rank-$`r`$ Kloosterman sheaf evaluated at $c/t$ up to a constant twist. The comparison on all extensions follows from the preceding Mellin identity: the $r$ Gauss factors in $C$ each lift with sign $(-1)^{e-1}$ in relative degree $e$, and the signed constant $(-1)^r k/C$ is raised to its $e$-th power. Use the normalization by $\sqrt p$ (and its powers on extensions) for weight-zero traces. [Fu, Theorem 0.4 and Corollary 0.10](https://arxiv.org/abs/1208.1373)

The tuple $T$ has no nontrivial translation stabilizer: a stabilizer belongs to $\mu_a$ by taking a quotient of members, and must fix its single missing character. Thus it is not Kummer induced. For $r$ odd the connected group is $\mathrm{SL}_r$. For $r$ even the tuple is self-dual under inversion with trivial product since $a$ is odd; its connected group is $\mathrm{Sp}_r$. In the odd-rank case $a$ is even and $A(-t)=\overline{A(t)}$ on every finite extension, by negating $x$ in the conjugated sum. Purity and equality of these traces identify the two normalized sheaves at opposite parameters as arithmetic duals. [Kowalski–Michel–Sawin, Definition 2.1 and Theorem 6.2](https://people.math.ethz.ch/~kowalski/kloosterman-characters.pdf)

### Distinguishing shifts and dilations

At a nonzero multiplier $t$, substituting $x=m_i u_i$ in the torus row yields $A(t/W_i)-1$, where $W_i=m_i^a/v_i^b$. As in the [minimal-fibre proof](minimal-subsums.md), inclusion-exclusion introduces a further shift $b_i(y)$ per row and we average over the common multiplier line. The connected groups for distinct shifts are independent because their adjoints have nontrivial wild characters at different poles. For a common shift, distinct dilations are independent except for $W'=-W$ in odd rank, which is the dual just identified.

Indeed after the tame cover the wild characters of the defining representation at its pole are indexed by $r(cW)^{1/r}\zeta_i$ for the $r$-th roots of unity $\zeta_i$, by the [Katz wild-inertia calculation](kloosterman-fibre.md). In the odd-rank special linear case the adjoint wild characters have parameters proportional to $(cW)^{1/r}(\zeta_i-\zeta_j)$, omitting a single zero for the scalars. Their moment of order $2r$ detects $W^2$, since

```math
\sum_{i,j}(\zeta_i-\zeta_j)^{2r}
   =r^2\left(2-\binom{2r}{r}\right)\ne0 .
```

In the even-rank symplectic case the adjoint is the symmetric square. The moment of order $r$ detects $W$, since $\sum_{i\le j}(\zeta_i+\zeta_j)^r=r^2+r2^{r-1}$. These identities follow by summing the binomial expansions and are nonzero outside finitely many primes depending on $r$. The simple-Lie-algebra graph argument from the [orthogonal calculation](pairing-removal.md) now proves product independence. All excluded primes can be absorbed in the asserted constant.

### Which invariant tensors can occur?

Each curve sum is over the prime field with boundedly many poles removed. A zero multiplier in a torus row gives $-1$ since $m_i\ne0$, so dropping those points costs $O_r(1/p)$ in the normalized multiplier average. Dropping the $-1$ summands in $A-1$ costs $O_r(p^{-1/2})$. As before, a missing degree-two trace leaves $O_r(p^{-1/2})$ by the bounded conductor and the weight bound on degree one.

For even $r$, the total degree $s=r+1$ is odd. Some symplectic group in the product then acts through an odd tensor degree and its central $-1$ excludes invariants. For odd $r$, group the rows by their shift and the unordered dilation class $`\{W,-W\}`$. If there are $j$ standard and $k$ dual factors in a group, its center requires $j-k=0\pmod r$. The only unbalanced possibility uses at least $r$ factors. With $s=r+1$ and $r$ odd, a group of size $r+1$ cannot have difference $\pm r$ by parity; a group of size $r$ would leave a singleton in another group, which has no invariants. Hence a nonzero invariant requires balanced factors in every group. In each such group $j=k\le(r+1)/2<r$. The contractions of a standard with a dual, indexed by bijections between the two lists, are a basis. This follows from the usual tensor invariant theorem for $\mathrm{GL}_r$: scalar matrices act trivially on balanced tensors, so the special linear invariants coincide with the general linear ones. Independence also follows by evaluating on distinct basis vectors for a prescribed pairing. Each contraction is fixed by arithmetic Frobenius by the arithmetic duality above.

The only possible leading term is therefore a count of pairings of rows with equal shifts and opposite $W$. At generic $y$, equal shifts mean that every selected subsum constraint contains both members of a pair or neither. For each matching toggle the two-element subset of one of its pairs in the inclusion-exclusion expansion. This preserves compatibility and reverses its sign, exactly as in the [nonnegative restriction](minimal-subsums.md). All leading terms cancel. The remaining normalized average is $O_r(p^{-1/2})$; multiplication by $p^{s/2}$ proves the bound.
