# Good-rank coercivity for the fixed-vector Rallis operator

The normalized Rallis factors at primes where the lattice form has
rank at least eight have product between one quarter and an absolute
constant. Every possible kernel or small positive eigenvalue of the
fixed-vector theta norm is therefore contained in the remaining joint
finite operator. For trace lattices, the product of those remaining
primes is at most a polynomial in degree and Mahler measure.

The lower bound covers every saved positive reciprocal weight and
retains the smallest positive eigenvalue of that finite operator.
The [elementary odd-prime continuation](elementary-prime-rallis-gap.md)
bounds positive eigenvalues in that subset below by one third and
controls its total cost. Higher-exponent and dyadic gaps and the
actual curve-source norm remain uncontrolled. The curve application
remains Salem-only.

## 1. Scope, fixed source and exact doubling input

Let $`L`$ be the reciprocal trace lattice of rank $`n=2d`$, $`d\ge5`$,
signature $`(p,q)`$, $`p\ge q\ge1`$, and positive compact weight
$`k=d-q\ge1`$. Write $`D=|\det B|`$, where $`Q=B/2`$, and
```math
 \mathscr S=S_k(\rho_L)^{O(A_L)}.
```
The same argument works without the finite orthogonal invariants on
the discriminant-kernel cover. Retain ordinary unnormalized Petersson
measure on the source and probability Haar measure on a fixed target
component. Let $`\mathcal B=\mathcal B_E`$ be the antilinear classical lift and
```math
 S=\mathcal B^\dagger\mathcal B,\qquad
 \langle Sf,f\rangle=\|\mathcal Bf\|_2^2,\qquad W=(\ker S)^\perp .
 \tag{RC1}
```
All inner products are linear in the first slot.

The inputs are the saved statements:

* [MC1--MC7](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression) give the exact finite coset compression, its compact
  covariance and its integrable operator-norm tail.
* [GN4--GN6](slow-theta-norm.md#2-the-doubled-kernel-is-the-same-on-every-component) give equality of the doubled probability kernels on all
  target components, the exact open-orbit convolution for cusp
  sources, and the classical factor two.
* [AN Section 1](all-signature-theta-norm.md#1-extending-the-adjoint-norm) and [LW Section 3](low-weight-theta-norm.md#3-the-adjoint-bound-does-not-need-weight-at-least-three) extend this equality to the present
  signatures and to weights one and two. The absolute convergence
  conditions are $`n-r_{\mathbb Q}>3`$ and $`d-3/2>3/2`$.

In particular, the [GN5 open-orbit identity](slow-theta-norm.md#3-doubling-and-the-source-measure) is an equality of quadratic forms before its Schur
upper bound is taken. We will use that equality. There is no assertion
that nonvanishing of a lift with some Schwartz function makes the
present fixed coset/Gaussian vector nonzero.

## 2. Local operators on one common invariant source space

At a prime $`p`$, let
```math
 A_p=L_p^\vee/L_p,\qquad
 v_p=|A_p|^{-1/2},\qquad
 E_p=\mathbb C[A_p].
```
The basis of $`E_p`$ is orthonormal. The Schwartz embedding sends its
$`\mu`$-basis vector to $`1_{\mu+L_p}`$, whose squared norm is $`v_p`$.
Write
```math
 M_p(g)_{\nu,\mu}
   =\langle\omega_p(g)1_{\mu+L_p},1_{\nu+L_p}\rangle,\qquad
 m_p(g)=v_p^{-1}M_p(g).
 \tag{RC2}
```
For $`K_p=SL_2(\mathbb Z_p)`$, of Haar mass one, write
$`\rho_p`$ for its unitary action on $`E_p`$. Orthogonal compression
and the $`K_p`$-invariance of the Schwartz subspace give
```math
 \begin{aligned}
 m_p(k)&=\rho_p(k),
 \\ m_p(k_1gk_2)&=\rho_p(k_1)m_p(g)\rho_p(k_2),
 \\ m_p(g^{-1})&=m_p(g)^* .
 \end{aligned}
 \tag{RC3}
```

Here is a concrete source/dual convention. Put $`E=\bigotimes_pE_p`$
and realize the finite source data as a $`K_f`$-intertwiner
$`F:E\longrightarrow\mathcal H_{\mathrm{cusp}}`$, where the unitary
right-regular action is $`R`$:
$`R(k)F=F\rho(k)`$. If $`e_i`$ is the orthonormal coefficient basis,
write $`f_i=F(e_i)`$. The linearized theta source is
```math
 w_f=\sum_i\overline{f_i}\otimes e_i
          \in\overline{\mathcal H_{\mathrm{cusp}}}\otimes E .
```
Unitarity of $`\rho(k)`$ shows directly that
$`(\overline R(k)\otimes\rho(k))w_f=w_f`$.
Indeed the coefficient of $`\overline{f_j}\otimes e_\ell`$ after
the action is $`\sum_i\overline{\rho(k)_{ji}}\rho(k)_{\ell i}
=\delta_{j\ell}`$. Thus the fixed source and the Weil kernel are
matched, rather than choosing their duals independently.

The GN5 contraction is exactly
$`\overline R(g)\otimes m_p(g)`$ in this model. This is the
conjugate classical source; conjugating every factor gives the
equivalent alternative convention. The real source weights are
$`-k`$, opposite to the Gaussian weight $`+k`$.
Work on the common global finite-compact invariant Hilbert space
```math
 \mathcal H=
 \left(\overline{\mathcal H_{\mathrm{cusp}}}\otimes
                \bigotimes_pE_p\right)^{K_f},
 \qquad K_f=\prod_pK_p ,
```
and retain its real antiholomorphic weight-$`-k`$ sector and the
finite $`O(A_L)`$-invariants. It is the conjugate Hilbert realization
of the same finite-dimensional $`\mathscr S`$ as in Section 1.

Write $`\mathcal D_p(k)=\overline R_p(k)\otimes\rho_p(k)`$.
On this common space define
```math
 \mathcal T_p=\int_{SL_2(\mathbb Q_p)}
                 \overline R_p(g)\otimes m_p(g)\,dg .
 \tag{RC4}
```
This integral converges in operator norm by MC5. In this display the
identity acts on all other finite coefficient factors.

The covariance RC3 implies
$`\mathcal D_p(k)\mathcal T_p=\mathcal T_p=\mathcal T_p\mathcal D_p(k)`$, by left and right
changes of variable. Thus $`\mathcal T_p=P_p\mathcal T_pP_p`$, where $`P_p`$ is the
orthogonal compact-average projection. It preserves the common
$`K_f`$-invariant space, not only the $`p`$-invariants. It also
preserves cusp forms and the real antiholomorphic sector: finite right
translations commute with the real Lie algebra and preserve
cuspidality. Inversion of Haar and RC3 give $`\mathcal T_p=\mathcal T_p^*`$.

The operators $`\mathcal T_p`$ for different primes commute, because their
right translations and coefficient factors commute. They preserve
the $`O(A_L)`$-invariant source as well. Indeed local discriminant
automorphisms commute with $`\rho_p(K_p)`$, and with the MC3 matrix
whose entries are $`1_{\{\mu=p^j\nu\}}`$; Cartan decomposition then
gives commutation with every $`m_p(g)`$. The primary decomposition
of the discriminant module gives the corresponding global statement.

Most importantly, the $`K_p`$-cell in RC4 is exactly $`P_p`$. On the
common invariant source it is the identity. Consequently
```math
 \|\mathcal T_p-I\|\le t_p,\qquad
 t_p=(1+p^{-1})\sum_{j\ge1}
          p^{-(d-2)j}|A_p[p^j]|^{1/2}.
 \tag{RC5}
```
Here $`A_p[p^j]`$ is the torsion subgroup of the discriminant module.
The bound follows by integrating the operator norm over the noncompact
Cartan cells. There is no factor $`|A_p|`$ from a sum over its basis.

Whenever $`t_p<1`$, self-adjointness yields the fixed-vector estimate
```math
             (1-t_p)I\le\mathcal T_p\le(1+t_p)I .
 \tag{RC6}
```
This holds on the whole common source and therefore on every coherent
linear combination of its automorphic constituents.

## 3. The entire good-rank product is uniformly coercive

Let $`r_p`$ be the radical dimension of $`B\bmod p`$. If
$`\mathop{\mathrm{rank}}(B\bmod p)\ge8`$, then $`r_p\le2d-8`$ and
Smith normal form gives $`|A_p[p^j]|\le p^{r_pj}`$. Hence
```math
 t_p\le(1+p^{-1})\sum_{j\ge1}p^{-2j}
                  =\frac1{p(p-1)}.
 \tag{RC7}
```
This includes the dyadic prime; its upper bound is $`1/2`$.

Put
```math
 \mathcal B_{\mathrm{bad}}
   =\{p:\mathop{\mathrm{rank}}(B\bmod p)<8\},\qquad
 G_{\mathrm{good}}=\prod_{p\notin\mathcal B_{\mathrm{bad}}}\mathcal T_p .
```
The bad set is finite, and the good product converges in operator norm
because $`\sum_p t_p<\infty`$. It acts on the same finite-dimensional
source used above. The commuting positive bounds RC6 give
```math
 \boxed{\quad \tfrac14 I\le G_{\mathrm{good}}\le C_0I,\qquad
             C_0=\frac{\zeta(2)\zeta(3)}{\zeta(6)}.\quad}
 \tag{RC8}
```
For the lower bound the prime two contributes at least $`1/2`$, when
present. For the other primes use
```math
 \prod_{p\ge3}\left(1-\frac1{p(p-1)}\right)
 \ge1-\sum_{p\ge3}\frac1{p(p-1)}
 \ge1-\sum_{j\ge3}\frac1{j(j-1)}=\tfrac12.
```
Omitting any primes only improves these positive products. For the
upper bound,
```math
 1+\frac1{p(p-1)}=\frac{1+p^{-3}}{1-p^{-2}},
```
whose full Euler product is $`C_0`$.

Define the joint normalized bad block on the actual source by
```math
 R_{\mathrm{bad}}=\prod_{p\in\mathcal B_{\mathrm{bad}}}\mathcal T_p ,
 \tag{RC9}
```
with the empty product equal to $`I`$. This is a finite product of
commuting self-adjoint bounded operators. At this stage we have not
asserted that an arbitrary bad local operator is positive.

## 4. The exact real scalar, including weight one

The real Gaussian coefficient has compact weight $`k`$ and radial
value $`2^{-d}(\cosh t)^{-d}`$, in every signature under consideration.
Every unitary holomorphic cusp constituent generated by a source
vector of weight $`k>0`$ has normalized radial lowest-weight coefficient
$`(\cosh t)^{-k}`$; its conjugate convention has the same radial value.

For completeness this formula also holds at $`k=1`$. In the disk model
the lowest-weight representation is generated by the constant vector
with reproducing kernel
$`(1-z\overline w)^{-k}`$. Its binomial coefficients
$`(k)_j/j!`$ are positive for every $`k>0`$. The disk action of $`a_t`$
sends the origin to $`\tanh t`$ with constant multiplier
$`(\cosh t)^{-k}`$, which gives the coefficient. The same formula follows
from the raising/lowering ladder generated by any unitary holomorphic
weight-$`k`$ vector; at $`k=1`$ it is the limit representation, not an
invocation of a square-integrable matrix coefficient.

The opposite compact characters in the theta contraction cancel.
The real operator on the holomorphic source sector is therefore the
scalar
```math
 \begin{aligned}
 j_\infty(d,k)
 &=2^{-d}4\pi\int_0^\infty
                \sinh(2t)(\cosh t)^{-(d+k)}\,dt
 \\ &=\frac{2^{3-d}\pi}{d+k-2}>0 .
 \end{aligned}
 \tag{RC10}
```
The Haar is exactly MC10/GN6, with real compact mass one. Integrability
uses $`d+k>2`$, including the limit weight. Different multiplicity
copies of the same holomorphic representation receive this same
scalar; no Hecke diagonalization is used.

## 5. Exact classical operator identity and the bad-block kernel

Since $`\prod_pv_p=D^{-1/2}`$, absolute convergence of the GN5
convolution and RC4 give its finite part as
$`D^{-1/2}G_{\mathrm{good}}R_{\mathrm{bad}}`$. Products here are
operator products on the common invariant source, justified first for
finite sets of primes and then by the norm-convergent good product.
The finite operators commute with the real convolution.

The central normalization must still be applied. If $`\mathcal I f`$
is the adelic source in GN6, then
```math
 \|\mathcal I f\|^2=\tfrac12\|f\|_{\mathrm{Pet}}^2,\qquad
 \mathcal B_{\mathrm{ad}}(\mathcal I f)=\tfrac12\mathcal Bf .
```
Thus $`\sqrt2\,\mathcal I`$ is the unitary identification on the
conjugate source of Section 2, and equality of the open-orbit
quadratic forms gives, after transporting the finite operators back
to the classical source,
```math
 \boxed{\quad
 S=2j_\infty(d,k)D^{-1/2}
                G_{\mathrm{good}}R_{\mathrm{bad}} .
 \quad}
 \tag{RC11}
```
Conjugating a Hilbert space changes neither the ordered inequalities
nor eigenvalues; the transported operators in RC11 are complex linear
on the original $`\mathscr S`$.

Now the bad block is positive on this actual global source. Indeed
$`G_{\mathrm{good}}>0`$ commutes with $`R_{\mathrm{bad}}`$, and
```math
 R_{\mathrm{bad}}
 =\frac{D^{1/2}}{2j_\infty(d,k)}
       G_{\mathrm{good}}^{-1/2}S G_{\mathrm{good}}^{-1/2}\ge0 .
 \tag{RC12}
```
This proves positivity from the actual global Rallis equality, without
claiming it for an arbitrary unattached local source. Moreover
```math
                   \ker S=\ker R_{\mathrm{bad}} .
```
In particular $`W`$ is a common invariant space for the good and bad
blocks. If $`W\ne0`$, let
$`\kappa_{\mathrm{bad}}=\lambda_{\min}(R_{\mathrm{bad}}|_W)>0`$.
Then RC8--RC11 give
```math
 \boxed{\quad
 S|_W\ge
 \frac{2^{2-d}\pi}{d+k-2}\,
         D^{-1/2}\kappa_{\mathrm{bad}} I_W .
 \quad}
 \tag{RC13}
```
The corresponding upper bound is
```math
 S|_W\le
 \frac{2^{4-d}\pi C_0}{d+k-2}\,
         D^{-1/2}\|R_{\mathrm{bad}}\|I_W .
```
If there are no bad primes, then $`R_{\mathrm{bad}}=I`$, the fixed
classical lift is injective, and its positive operator has condition
number at most $`4C_0`$ after removing the common scalar. These are
sufficient fixed-lattice hypotheses, not properties asserted for every
trace lattice.

## 6. Exact finite test and arithmetic size of the remaining support

The condition $`t_p<1`$ can sometimes certify a low-rank prime too.
If the positive elementary-divisor exponents are $`a_1,\ldots,a_r`$,
put $`a_{\max}=\max a_i`$, $`e=\sum a_i`$, with both zero for the
trivial group. The exact tail from RC5 is the finite computation
```math
 \begin{aligned}
 t_p=(1+p^{-1})\bigg[
 &\sum_{j=1}^{a_{\max}}
       p^{-(d-2)j+\frac12\sum_i\min(a_i,j)}
 \\ &+\frac{p^{e/2-(d-2)(a_{\max}+1)}}{1-p^{-(d-2)}}\bigg].
 \end{aligned}
 \tag{RC14}
```
It bounds the full local operator rather than just a spherical
eigenvalue. If it is below one at every remaining prime, RC6 gives
a fully explicit product lower bound and injectivity. Failure of this
sufficient test means no conclusion about the local kernel.

For every prime in $`\mathcal B_{\mathrm{bad}}`$,
```math
 v_p(D)\ge r_p\ge n-7 .
```
Therefore the product of distinct bad primes satisfies
```math
 \begin{aligned}
 \prod_{p\in\mathcal B_{\mathrm{bad}}}p
 &\le D^{1/(n-7)}
 \\ &\le n^{\,n/(n-7)}M(P)^{(2n-2)/(n-7)}
 \le n^{10/3}M(P)^6,\qquad n\ge10 .
 \end{aligned}
 \tag{RC15}
```
The middle step is the saved [Vandermonde--Hadamard discriminant bound](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness).
Consequently the number of such primes is at most
$`(10/3)\log_2 n+6\log_2 M(P)`$. This radical estimate alone does not bound higher valuations or source
multiplicities, and it supplies no positive-eigenvalue lower bound. MC7 only supplies the already available
upper bound
```math
 \|R_{\mathrm{bad}}\|
       \le5^{|\mathcal B_{\mathrm{bad}}|}D^{1/d}.
```

## 7. Exact relevance and the remaining lower-bound problem

For the [minimal source and positive-operator quotient](minimal-theta-source.md#5-the-exact-quotient-estimate-is-a-generalized-eigenvalue) in KS7, if $`U`$ is the actual common-level
Salem curve extension, RC13 implies
```math
 B_s^\theta\le
 \frac{2^{d-2}(d+k-2)}{\pi}\,
 D^{1/2}\kappa_{\mathrm{bad}}^{-1}\,
                 \|U|_W\|_{\mathrm{Pet}\to H^s}^2 .
 \tag{RC16}
```
The zero-space convention is $`B_s^\theta=0`$ when $`W=0`$.
This is an exact sufficient reduction, not a curve norm estimate.
Its determinant cost is retained; no favorable final Mahler exponent
is inferred from RC16.

RC localizes every kernel and small positive eigenvalue in the joint
bad block, on a radical of the size RC15. The [elementary odd-prime
calculation](elementary-prime-rallis-gap.md#8-consequence-for-the-remaining-joint-block)
and [consecutive-depth extension](consecutive-depth-rallis-gap.md)
give its first explicit local bounds. The [general odd mixed-frame
argument](mixed-compact-frame-gap.md) and [complete dyadic
argument](complete-dyadic-rallis-gap.md) now control all finite
factors of the cyclic source below in maximal-trace rank at least 66.
These proofs retain the fixed Weil vectors and their multiplicity
spaces; absolute convergence or nonvanishing with freely chosen
Schwartz data does not replace them.

The [cyclic coefficient continuation](cyclic-theta-coefficient-source.md)
preserves the selected zero-component theta source and compresses the
exact bad-prime product using only cross-prime commutation. Its bad
coefficient dimension is subexponential at bounded Mahler measure.
The [scalar Hecke continuation](scalar-hecke-rallis-form.md) converts
that product to an exact form on its actual evaluation image, with
every automorphic multiplicity retained. A positive scalar gap
transfers without an inverse evaluation-Gram loss. For even
$`n\ge66`$, [OD10--OD11](complete-dyadic-rallis-gap.md#6-an-explicit-global-lower-norm-on-the-cyclic-source)
give a bad inverse-gap cost $`\exp(O((\log n)^2))`$ at bounded
Mahler measure and the exact global lower scalar. This is on
$`W_C`$ after the cyclic restriction; it does not identify that
space with the original $`W`$ in RC16. The explicit determinant
cost $`D^{1/2}`$ and the curve-source norm remain.

The operator construction and RC13 cover every saved positive
reciprocal signature in degree at least ten. The curve operator
$`U`$, its physical marked level and the period consequence remain
Salem-only. No new higher-rank period realization is asserted.

## Written-proof review

The author reread the complete saved MC proof, GN1--GN7, AN Section 1,
LW Section 3 and KS1--KS8. The source-normalization input is precisely
the previously reviewed GN/AN/LW doubling equality; no new external
nonvanishing theorem is imported.

The coordinating and five-flow researchers independently read the
complete actual RC1--RC16 proof and its saved dependencies. Both
mathematical reviews passed. Their checks included the common
invariant source, conjugate-tensor contraction, cross-prime commutation,
weight-one real scalar, classical factor two and positive joint bad
block. Both reviewers then read the complete saved proof and both
navigation changes; both final saved-file mathematical and navigation
reviews passed. The final change records only these completed reviews.
No numerical tests or formal verification are claimed.
