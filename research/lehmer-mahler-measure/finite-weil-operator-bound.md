# A discriminant-sensitive finite Weil operator bound

**Partial research (2026-11-30).** The compressed finite Weil kernel on
the whole discriminant module has an integrable operator norm retaining
the factor $`D^{-1/2}`$. For reciprocal trace lattices of degree
$`n\ge8`$, its integral is at most
$`C_0D^{-1/2}n^{21}M(P)^{42}`$, with an absolute constant $`C_0`$.
The finite-place argument has no real-signature restriction.
The real Gaussian integral is also explicit in Salem signature.

The [adjoint theta-norm argument](slow-theta-norm.md) supplies the
classical normalization and component transfer needed to apply these
bounds to the slow shell projection. Neither note bounds its Cartan
period or proves a Mahler gap.

## 1. Local setup and an exact compression

Let $`L`$ be an even integral lattice of rank $`n=2d`$, $`d\ge4`$,
with nondegenerate bilinear form $`B`$, quadratic form $`Q=B/2`$,
and determinant $`D=|\det B|`$. No real-signature condition is
needed until Section 4. At a prime $`p`$, put
```math
 A_p=L_p^\vee/L_p,\qquad D_p=|A_p|,\qquad
 v_p=\mathop{\mathrm{vol}}(L_p)=D_p^{-1/2}.
 \tag{MC1}
```
The volume is for the self-dual additive measure relative to $`B`$
and the standard additive character of conductor $`\mathbb Z_p`$.
Let $`e_\mu=1_{\mu+L_p}`$, $`\mu\in A_p`$. These functions are
orthogonal and have squared norm $`v_p`$.

Let $`V_p`$ be their span in the local Schwartz space and define the
matrix
```math
 M_p(g)_{\nu,\mu}
   =\langle\omega_p(g)e_\mu,e_\nu\rangle,\qquad
       g\in SL_2(\mathbb Q_p).
 \tag{MC2}
```
Here matrix operator norms use the standard Euclidean norm on
$`\mathbb C[A_p]`$, not the Hilbert--Schmidt norm. Equivalently
$`M_p(g)`$ is $`v_p`$ times the orthogonal compression of
$`\omega_p(g)`$ to $`V_p`$, expressed in the normalized indicator
basis. Harmless unit Weil scalars will not affect its norm.

The subgroup $`K_p=SL_2(\mathbb Z_p)`$ preserves $`V_p`$ and acts
unitarily on that normalized basis. This follows directly from the
usual finite-Weil $`T`$ and Fourier $`S`$ formulas; evenness of
$`L_p`$ ensures the assertion also at $`p=2`$.
Write $`a_j=\mathop{\mathrm{diag}}(p^j,p^{-j})`$, $`j\ge0`$.
The dilation formula gives
```math
 M_p(a_j)_{\nu,\mu}
 =\chi_p(p^j)v_p p^{-dj}
                 1_{\{\mu=p^j\nu\ {\rm in}\ A_p\}}.
 \tag{MC3}
```
Indeed every point of $`\nu+L_p`$ is sent into $`\mu+L_p`$
precisely under that congruence. The matrix of the displayed
indicator has one nonzero entry in every row, and every nonempty
column has $`|A_p[p^j]|`$ such entries. Therefore
```math
 \boxed{\ \|M_p(a_j)\|_{\rm op}
       =v_p p^{-dj}|A_p[p^j]|^{1/2}.\ }
 \tag{MC4}
```
Multiplication on either side by $`K_p`$ does not change this norm.
This is where using the operator norm avoids a factor $`|A_p|`$
from summing all cosets.

Normalize Haar on $`SL_2(\mathbb Q_p)`$ by
$`\mathop{\mathrm{vol}}(K_p)=1`$. For $`j\ge1`$,
$`\mathop{\mathrm{vol}}(K_pa_jK_p)=(p+1)p^{2j-1}`$.
For example the cosets are the projective lines over
$`\mathbb Z/p^{2j}\mathbb Z`$, whose number is
$`p^{2j}+p^{2j-1}`$. Consequently the following identity is exact:
```math
 \mathcal J_p:=\int_{SL_2(\mathbb Q_p)}
                  \|M_p(g)\|_{\rm op}\,dg
 =v_p\left(1+\frac{p+1}{p}
       \sum_{j\ge1}p^{-(d-2)j}|A_p[p^j]|^{1/2}\right).
 \tag{MC5}
```

## 2. Good-rank primes and a determinant charge

Let $`r_p`$ be the dimension of the radical of $`B\bmod p`$.
Smith normal form gives $`r_p`$ nonzero elementary-divisor
exponents, and hence $`|A_p[p^j]|\le p^{r_pj}`$.
If $`\mathop{\mathrm{rank}}(B\bmod p)\ge8`$, MC5 implies
```math
 \mathcal J_p/v_p
 \le\frac{1+p^{-3}}{1-p^{-2}}.
 \tag{MC6}
```
For an arbitrary prime write $`e_p=v_p(D)`$, using $`v_p(D)`$
here only for the additive valuation, not the volume in MC1.
Then
$`|A_p[p^j]|^{1/2}\le\min(p^{dj},p^{e_p/2})`$.
Set $`J=\lfloor e_p/(2d)\rfloor`$. In MC5, the part
$`1\le j\le J`$, after removal of the factor $`(p+1)/p`$,
is bounded by
```math
 \sum_{1\le j\le J}p^{2j}
 \le \frac{p^{e_p/d}}{1-p^{-2}}.
```
The remaining part is bounded by
```math
 \sum_{j\ge J+1}p^{e_p/2-(d-2)j}
 \le \frac{p^{e_p/d}}{1-p^{2-d}}.
```
For the second inequality, write
$`e_p/(2d)=J+\theta`$, $`0\le\theta<1`$;
the ratio of the first tail term to $`p^{e_p/d}`$ is
$`p^{(d-2)(\theta-1)}\le1`$.
Since $`d\ge4`$ and $`p\ge2`$, both denominators have reciprocal
at most $`4/3`$, while $`(p+1)/p\le3/2`$. Thus
```math
 \mathcal J_p/v_p\le5p^{e_p/d}.
 \tag{MC7}
```
Each prime not covered by MC6 has
$`r_p\ge n-7`$, so $`e_p\ge n-7`$.

## 3. The finite-adelic operator integral

Let $`V_A=\bigotimes_pV_p`$, with the tensor indicator basis,
and $`M_f(g_f)=\bigotimes_pM_p(g_p)`$. Use finite Haar with
all $`K_p`$ of volume one. Tensor-product operator norms and
nonnegative Tonelli give
```math
 \begin{aligned}
 \mathcal J_f
   &:=\int_{SL_2(\mathbb A_f)}\|M_f(g_f)\|_{\rm op}\,dg_f
   \\ &\le C_0D^{-1/2+1/d+
                  \log5/((n-7)\log2)},
 \\ C_0&=\frac{\zeta(2)\zeta(3)}{\zeta(6)}.
 \end{aligned}
 \tag{MC8}
```
In fact the good-prime product is bounded by $`C_0`$; the
bad-prime powers contribute at most $`D^{1/d}`$, and their
number is at most $`\log D/((n-7)\log2)`$.
In particular this integral is finite. This argument includes
all dyadic factors.

For the trace-norm lattice $`L=\mathcal O_E`$, the
[Vandermonde--Hadamard estimate](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness)
is
```math
 D\le n^n M(P)^{2n-2}.
```
Since $`n/(n-7)\le8`$ for $`n\ge8`$, and
$`8\log5/\log2<19`$, MC8 gives the more convenient bound
```math
 \boxed{\ \mathcal J_f
   \le C_0D^{-1/2} n^{21}M(P)^{42}.\ }
 \tag{MC9}
```
No dimension of the full discriminant representation appears
outside the retained determinant factor and this explicit
polynomial. MC9 concerns the compressed finite Weil kernel;
it is not yet a norm estimate for a theta lift.

## 4. The real Gaussian factor in Salem signature

Now assume signature $`(2d-1,1)`$, physical
$`Q_z(x)=|x|^2`$, and put $`\varphi_\infty(x)=e^{-2\pi|x|^2}`$.
The $`B=2Q`$ self-dual measure is $`2^d\,dx`$, so
$`\|\varphi_\infty\|^2=2^{-d}`$.
For $`a_t=\mathop{\mathrm{diag}}(e^t,e^{-t})`$ in $`SL_2(\mathbb R)`$,
direct Gaussian integration gives
```math
 \langle\omega_\infty(a_t)\varphi_\infty,
                         \varphi_\infty\rangle
       =(2\cosh t)^{-d}.
```
Normalize real Haar as $`du\,dv/v^2\,dk`$, where the right
$`SO(2)`$ factor has probability mass one. Its Cartan radial
measure is $`4\pi\sinh(2t)\,dt`$. Thus
```math
 \mathcal J_\infty
 :=\int_{SL_2(\mathbb R)}
   |\langle\omega_\infty(g)\varphi_\infty,
                         \varphi_\infty\rangle|\,dg
 =\frac{2^{3-d}\pi}{d-2}.
 \tag{MC10}
```
The Gaussian has compact weight $`k=d-1`$. If its coefficient
is paired with the conjugate normalized lowest-weight
coefficient of the holomorphic discrete series $`D_k`$, that
coefficient equals $`(\cosh t)^{-k}`$ on $`a_t`$, so the
corresponding integral is exactly
$`2^{3-d}\pi/(2d-3)`$. This last equality is a local integral
in the explicitly specified Haar normalization, not a claim
about an unspecified adelic or classical Petersson factor.

## 5. The adelic convolution bound

For any unitary representation of $`SL_2(\mathbb A)`$, convolution
against the matrix kernel $`M_\infty\otimes M_f`$ has operator
norm at most $`\mathcal J_\infty\mathcal J_f`$, by the ordinary
vector-valued Schur/triangle inequality. In particular the bound
is at most
```math
 \frac{2^{3-d}\pi C_0}{d-2}\,
                  D^{-1/2}n^{21}M(P)^{42}.
 \tag{MC11}
```
The [global continuation](slow-theta-norm.md#3-doubling-and-the-source-measure)
identifies the square of the classical adjoint theta lift with
this convolution, using probability measure on the chosen
orthogonal quotient and ordinary vector-valued Petersson measure.
It also proves the required component transfer.
The convergent range is available:
$`\dim V>3+r_{\mathbb Q}`$ holds for
$`\dim V=2d\ge6`$, $`r_{\mathbb Q}=1`$; see
[Bruinier--Funke, Section 2 and Proposition 4.8,
arXiv v1](https://arxiv.org/pdf/math/0606178).
That paper's Kudla--Millson norm formulas use a different
Schwartz form and weight; they are not substituted for MC11.

## Written-proof review

The coordinating researcher and an independent reviewer read the
complete actual proof and passed its mathematical review. The
convergence source was checked directly. The coordinating researcher
and the independent reviewer also read the final integrated file and
navigation; both final reviews passed. No numerical verification or
Lean check is claimed. The global theta-norm application is proved in the
separate linked continuation; a uniform Cartan-period bound remains open.
