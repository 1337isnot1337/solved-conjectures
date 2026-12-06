# A uniform gap for elementary odd-prime Rallis blocks

On the exact fixed-vector source of the [Rallis factorization](rallis-good-rank-coercivity.md), every odd-prime factor whose discriminant module is killed by that prime has a uniform positive gap above its exact kernel in the rank-below-eight set. The gap is at least one third. The proof retains every compact-source multiplicity and does not assert injectivity.

For maximal trace lattices this controls all odd tame factors at a polynomial total cost. The remaining higher-exponent and dyadic gaps, the determinant cost in the Rallis comparison, and the actual curve-source norm remain unresolved. The local result covers every saved positive reciprocal weight in degree at least ten; the curve application remains Salem-only.

## 1. Local setup and phases

Use the [common source and contraction conventions](rallis-good-rank-coercivity.md#2-local-operators-on-one-common-invariant-source-space) of RC with $`n=2d`$, $`d\ge5`$, and an odd prime $`p`$. Suppose
$`A=L_p^\vee/L_p`$ is killed by $`p`$, has dimension $`r\ge3`$ over
$`\mathbb F_p`$, and put $`\ell=n-r`$. For an elementary prime in
RC's rank-below-eight set, $`r=n-\mathop{\mathrm{rank}}(B\bmod p)
\ge n-7\ge3`$. Thus this dimension hypothesis covers the entire
elementary subset used in Section 8. Its induced quadratic form
$`q:A\to\mathbb F_p`$ is nondegenerate. Let $`E=\mathbb C[A]`$, with
orthonormal basis $`e_x`$, and $`u=\sum_xe_x`$. Put
```math
w=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
 a_j=\mathop{\mathrm{diag}}(p^j,p^{-j}),\qquad
 \rho(w)e_0=\gamma p^{-r/2}u .
```
The finite Weil formulas give
```math
|\gamma|=1,\qquad
 \epsilon(a)=\left(\frac a p\right)^r,\qquad
 \rho(\mathop{\mathrm{diag}}(a,a^{-1}))e_0=\epsilon(a)e_0,\qquad
 \gamma^2=\epsilon(-1).
 \tag{EP1}
```
Here $`\epsilon`$ is the quadratic or trivial character on
$`\mathbb F_p^\times`$. The last identity follows by squaring the
finite Fourier transform and comparing $`\rho(w^2)=\rho(-I)`$.

Write $`\chi=\chi_V(p)\in\{1,-1\}`$ for the dilation character in MC3.
Since $`pA=0`$, the [exact coset compression MC3](finite-weil-operator-bound.md#1-local-setup-and-an-exact-compression) simplifies, for every $`j\ge1`$, to
```math
m_p(a_j)=\chi^j p^{-dj}\,u e_0^* .
 \tag{EP2}
```
No uncontrolled scalar is suppressed here.

Let $`C=\mathop{\mathrm{span}}\rho(K_p)e_0`$. Since $`u\in C`$, EP2
and compact covariance show that the noncompact part of
$`\mathcal T_p`$ is supported on the coefficient factor $`C`$ on
both sides. On the contracted $`C^\perp`$ sector,
$`\mathcal T_p=I`$ exactly.

## 2. The entire orthogonal-invariant coefficient space is cyclic

The upper Borel of $`SL_2(\mathbb F_p)`$ preserves the line
$`\mathbb Ce_0`$, with character $`\epsilon`$. Hence
```math
\dim C\le p+1 .
```
On the other hand, the $`p`$ vectors
```math
\rho\!\begin{pmatrix}1&t\\0&1\end{pmatrix}\rho(w)e_0,
       \qquad t\in\mathbb F_p,
```
span all functions of $`q(x)`$, by finite Fourier inversion.

A nondegenerate quadratic space of dimension $`r\ge3`$ over
$`\mathbb F_p`$ has a hyperbolic plane. Consequently it represents
every scalar and has nonzero isotropic vectors. Its orthogonal group
is transitive on each nonzero-norm fiber and on the nonzero isotropic
vectors. For the nonzero-norm fibers this follows by extending the
isometry between the two one-dimensional nondegenerate spans; for
isotropic vectors extend each to a hyperbolic pair and map the two
pairs and their isometric complements. The existence of an isotropic
vector in dimension three follows, for a diagonal ternary form, by
intersecting two sets of squares of sizes $`(p+1)/2`$; larger dimension
contains a nondegenerate ternary subspace.

Thus the orbits are $`0`$, the nonzero isotropic vectors, and the
$`p-1`$ nonzero-norm fibers. There are $`p+1`$ orbits. The functions
of $`q`$ have dimension $`p`$, and $`e_0`$ is independent of them
because the zero fiber also contains a nonzero vector. All these
vectors belong to $`C`$ and are $`O(A)`$-invariant. Therefore
```math
C=E^{O(A)},\qquad \dim C=p+1 .
 \tag{EP3}
```
The natural surjection
$`\mathop{\mathrm{Ind}}_{B(\mathbb F_p)}^{SL_2(\mathbb F_p)}\epsilon
\to C`$ is consequently an isomorphism. This identifies the
coefficient module, not the automorphic multiplicities.

## 3. Two normalized Iwahori operators

Let $`I=K_0(p)\subset K_p`$, and inflate $`\epsilon`$ to $`I`$ by
its upper-left diagonal entry. In the conjugate scalar source
representation $`\overline R`$ of RC, let $`\mathcal V`$ be its
$`(I,\epsilon)`$-isotypic space, retaining all other finite source
conditions and the real antiholomorphic weight. Let $`P`$ be its
orthogonal projection. Define
```math
s_1=w,\quad s_0=w^{-1}a_1,\qquad
 h_i=P\,\overline R(s_i)\,P|_{\mathcal V}\quad(i=0,1).
```
The $`I`$-average defining $`P`$ has probability mass one even though
the ambient Haar has $`\mathop{\mathrm{vol}}(K_p)=1`$.

The exact normalized rank-one Hecke relations are
```math
h_i^*=\epsilon(-1)h_i,\qquad
 \begin{cases}
 h_i^2=(1-p^{-1})h_i+p^{-1}I,&\epsilon=1,
 \\ h_i^2=\epsilon(-1)p^{-1}I,&\epsilon\ne1.
 \end{cases}
 \tag{EP4}
```
In the first case $`h_i`$ is self-adjoint with spectrum contained in
$`\{1,-p^{-1}\}`$, and $`\|h_i\|\le1`$. In the second case it is
normal, has spectrum contained in
$`\{\zeta/\sqrt p,-\zeta/\sqrt p\}`$, where
$`\zeta^2=\epsilon(-1)`$, and $`\|h_i\|=p^{-1/2}`$ unless
$`\mathcal V=0`$.

Here is the double-coset calculation behind the normalizations.
The right $`I`$-cosets of $`IwI`$ are represented by
$`n(t)w`$, $`t\in\mathbb F_p`$, and those of $`Is_0I`$ by
$`\bar n(pt)s_0`$, $`t\in\mathbb F_p`$. Each cell has $`p`$
cosets. In the square, the identity cell has coefficient
$`\epsilon(-1)/p`$; the other cell has coefficient
$`p^{-1}\sum_{t\in\mathbb F_p^\times}\epsilon(t)`$.
This is $`1-p^{-1}`$ for the trivial character and zero otherwise.
Also $`s_i^2=-I`$, which gives the adjoint formula.

Alternating words in $`s_0,s_1`$ are reduced. Multiplying the displayed
coset representatives successively produces $`p^a`$ distinct cosets
for a word of length $`a`$, so the normalized operators multiply
without an extra power of $`p`$. Since
```math
s_0(s_1s_0)^{j-1}=w^{-1}a_j,
```
we have exactly
```math
H_j:=P\,\overline R(w^{-1}a_j)\,P
       =h_0(h_1h_0)^{j-1}\quad(j\ge1).
 \tag{EP5}
```
These formulas hold on every unitary representation with the
indicated $`I`$-character; no Satake or Ramanujan restriction enters.

## 4. The exact evaluation Gram

The compact contracted source with coefficient $`C`$ consists of
```math
w_f=\sum_x\overline{f_x}\otimes e_x,\qquad
 F:C\to\mathcal H_{\mathrm{cusp}},\quad R(k)F=F\rho(k).
```
Here $`F`$ is extended by zero on $`C^\perp`$, and
$`f_x=F(P_Ce_x)`$ for the orthogonal projection $`P_C:E\to C`$.
Let $`\mathcal E w_f=\overline{f_0}\in\mathcal V`$. This evaluation
is an isomorphism, by EP3 and finite Frobenius reciprocity. Define
```math
b=\gamma p^{1-r/2},\qquad D_0=I+b h_1 .
```
Then the exact Hilbert-space normalization is
```math
\mathcal E=(p+1)^{-1/2}D_0^{1/2}\mathcal U,\qquad
 \mathcal U\text{ unitary},\qquad
 (1-p^{-1})I\le D_0\le(1+p^{-1})I .
 \tag{EP6}
```

We prove the Gram identity, including the phase for odd $`r`$.
The finite induction in EP3 has a two-dimensional commutative
intertwining algebra, from the two Borel double cosets. Its two
irreducible summands each have an $`(I,\epsilon)`$-line. In the
trivial-character case their dimensions and $`h_1`$-eigenvalues are
$`(1,1)`$, $`(p,-p^{-1})`$. In the nontrivial-character case they
are $`((p+1)/2,\zeta/\sqrt p)`$ and
$`((p+1)/2,-\zeta/\sqrt p)`$. These dimension assertions also follow
directly by taking the zero trace of the nonidentity Hecke matrix on
the $`p+1`$ coset basis and using EP4; its two distinct roots and the
two-dimensional commutative algebra give multiplicity one.

Work in the conjugate module $`\overline C`$, as required for
$`\mathcal E`$. Let $`\alpha_\tau`$ be the squared norm of the
projection of $`e_0`$ into a summand of dimension $`d_\tau`$ with
line eigenvalue $`\lambda_\tau`$. The two equations are
```math
\sum_\tau\alpha_\tau=1,\qquad
 \sum_\tau\lambda_\tau\alpha_\tau
       =\overline\gamma\,p^{-r/2}.
```
Solving them gives in both cases
```math
\frac{\alpha_\tau}{ d_\tau}
             =\frac{1+b\lambda_\tau}{ p+1}.
```
For odd $`r`$, this uses
$`\gamma\zeta=\overline\gamma\,\zeta^{-1}`$, since
$`\gamma^2=\zeta^2=\epsilon(-1)`$.
Schur orthogonality now gives, for every multiplicity of each
summand, evaluation squared norm $`\alpha_\tau/d_\tau`$.
This proves EP6 and retains all multiplicities.

Finally $`b h_1`$ is self-adjoint. If $`r`$ is even then $`r\ge4`$
and $`\|b h_1\|\le p^{1-r/2}\le p^{-1}`$. If $`r`$ is odd then
$`r\ge3`$ and $`\|b h_1\|=p^{(1-r)/2}\le p^{-1}`$.
This proves the ordered bounds and the invertibility in EP6.

## 5. Summing the exact Rallis tail

For two contracted vectors $`w_f,w_g`$, EP2 and
$`u=\gamma^{-1}p^{r/2}\rho(w)e_0`$ give
```math
\begin{aligned}
 &\langle(\overline R(a_j)\otimes m_p(a_j))w_f,w_g\rangle
 \\ &\qquad=\chi^j\gamma^{-1}p^{r/2-dj}
       \langle \overline R(w^{-1}a_j)\mathcal E w_f,
                                      \mathcal E w_g\rangle .
 \end{aligned}
 \tag{EP7}
```
The factor $`\gamma^{-1}`$ includes conjugation in the second slot:
$`\sum_x\overline{g_x}
 =\gamma p^{r/2}\overline R(w)\overline{g_0}`$.
This is why the conjugate-source convention matters.

The matrix coefficient is constant on each $`K_pa_jK_p`$ when
paired against compact invariant tensors. Its cell volume is
$`(1+p^{-1})p^{2j}`$. Put
```math
t=\chi p^{-(d-2)},\qquad C_t=I-t h_1h_0 .
```
Since $`|t|\le p^{-3}`$, this is invertible, and EP5 implies
```math
\sum_{j\ge1}t^j H_j=t h_0 C_t^{-1}.
```
Substituting EP6 into EP7 and adding the compact cell gives the exact
operator on $`\mathcal V`$:
```math
\begin{aligned}
 \widehat T
   &:=\mathcal U\mathcal T_p\mathcal U^{-1}
   \\ &=I+b^{-1}D_0^{1/2}\,t h_0C_t^{-1}\,D_0^{1/2}
   \\ &=D_0^{-1/2}(I+c h_0)C_t^{-1}D_0^{1/2},
       \qquad c=t/b=\chi\gamma^{-1}p^{1-\ell/2}.
 \end{aligned}
 \tag{EP8}
```
For the last line multiply the bracket on the right by $`C_t`$:
```math
C_t+(t/b)D_0h_0
     =I-t h_1h_0+(t/b)h_0+t h_1h_0=I+c h_0.
```
No commutation of $`h_0,h_1`$ was used. The first line of EP8 is
self-adjoint by RC, or directly by the palindromic words in EP5
and the phase in EP4.

## 6. Middle spectrum and a uniform nonzero gap

Set $`A_0=I+c h_0`$. It is self-adjoint. Its spectrum is explicit.

If $`r`$ is odd, then $`\ell`$ is odd and at least one.
Its eigenvalues are
```math
1\pm p^{(1-\ell)/2}.
```
For $`\ell=1`$ they are $`0,2`$; for $`\ell\ge3`$ they are
at least $`1-p^{-1}`$.

If $`r`$ is even and $`\ell\ge2`$, then
$`c=\pm p^{1-\ell/2}`$ is real. EP4 gives the two possible
eigenvalues $`1+c`$ and $`1-c/p`$. They are nonnegative:
at $`\ell=2,c=-1`$ there can be a zero, and every positive
value is at least $`1-p^{-1}`$.

It remains to check $`\ell=0`$. Then the entire local lattice
has Gram matrix $`pU`$ with $`U`$ unimodular. The normalized
finite quadratic Gauss sum in even rank $`2d`$ is
$`\left(\frac{(-1)^d\det U}{p}\right)`$; its inverse is the
same sign. This is both $`\gamma`$ and $`\chi_V(p)`$, by the
dilation character $`\chi_V(a)=(((-1)^d\det V),a)_p`$.
The factor $`p^{2d}`$ is a square and contributes nothing.
Thus $`c=p`$, and the two middle eigenvalues are $`p+1,0`$.
The Gauss sign follows by diagonalizing $`U`$ modulo $`p`$
and multiplying the one-variable Gauss sums; the factors of
$`2`$ occur an even number of times and cancel as squares.

In all cases
```math
A_0\ge0,\qquad \sigma_{\min}^+(A_0)\ge1-p^{-1}.
 \tag{EP9}
```
A zero summand is permitted; the inequality concerns the positive
spectrum, and is vacuous if the whole space is zero.

The noncommuting factors in EP8 do not destroy a gap above the
kernel. For invertible $`L,R`$ and a finite-dimensional operator
$`A`$,
```math
\sigma_{\min}^+(LAR)
       \ge\sigma_{\min}(L)\sigma_{\min}^+(A)\sigma_{\min}(R).
```
This follows by applying $`RR^*\ge\sigma_{\min}(R)^2I`$ to
$`ARR^*A^*`$, and then the analogous left inequality.
Using EP6 and $`\|C_t\|\le1+|t|`$, we obtain
```math
\sigma_{\min}^+(\widehat T)
 \ge
 \frac{1-p^{-1}}{1+p^{-3}}
       \sqrt{\frac{1-p^{-1}}{1+p^{-1}}}
 \ge \frac{9\sqrt2}{28}>\tfrac13 .
 \tag{EP10}
```

Positivity is also retained. For $`0\le u\le1`$, replace
$`b,t`$ by $`ub,ut`$, keeping $`c=t/b`$ fixed, and use the
last expression in EP8. Write $`D_u=I+ub h_1`$. For $`u>0`$,
its nonidentity part is
```math
cD_u^{1/2}\sum_{j\ge0}(ut)^j
                 h_0(h_1h_0)^jD_u^{1/2}.
```
Every word $`h_0(h_1h_0)^j`$ is an odd palindrome. By EP4 its
adjoint is $`\epsilon(-1)`$ times itself, while
$`\overline c\,\epsilon(-1)=c`$. This proves self-adjointness
directly throughout the homotopy, without invoking RC for
fictitious lattices. The family is continuous with value $`A_0`$
at $`u=0`$. Its two outer factors remain
invertible, so its rank is constant. Equivalently EP10 is a
uniform gap away from zero for the nonzero singular spectrum.
No eigenvalue can cross from positive to negative. Thus
```math
\boxed{\quad \mathcal T_p\ge0,\qquad
      \mathcal T_p|_{(\ker\mathcal T_p)^\perp}\ge\tfrac13 I .\quad}
 \tag{EP11}
```
This statement is on the actual finite-dimensional global source.
Its constants are independent of its multiplicities and of local
unitary parameters. It is not an injectivity assertion.

## 7. Trace-lattice arithmetic and the unresolved depth

For the maximal trace lattice $`L=\mathcal O_E`$, its bilinear
form is $`\mathop{\mathrm{Tr}}(x\iota(y))`$, and its trace dual is
the inverse different. The integral involution preserves that ideal.
At a tame local field factor over $`p`$, the different exponent is $`e-1`$,
so multiplication by $`p`$, of local valuation $`e`$, carries
the inverse different into the integer ring. Hence
```math
pA_p=0\quad\text{at every tame prime}.
 \tag{EP12}
```
This includes products of local fields and split factors.

More generally, the different exponent $`\delta_{\mathfrak p}`$
satisfies
```math
e_{\mathfrak p}-1
 \le\delta_{\mathfrak p}
 \le e_{\mathfrak p}-1+e_{\mathfrak p}v_p(e_{\mathfrak p}).
```
The precise primary statements were actually read in Keith Conrad,
[*The Different Ideal*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf),
Theorem 4.13, printed p12, and (4.12), printed p18.
The upper bound can also be seen over the maximal unramified
subfield from an Eisenstein polynomial for a uniformizer: the
terms of its derivative have distinct valuations modulo $`e`$,
so there is no cancellation, and the leading term gives the bound.

Let $`a_p`$ be the largest elementary-divisor exponent of $`A_p`$.
The displayed bound gives
```math
a_p=\max_{\mathfrak p\mid p}
          \left\lceil\frac{\delta_{\mathfrak p}}{ e_{\mathfrak p}}\right\rceil
 \le1+\lfloor\log_p n\rfloor,\qquad p^{a_p}\le pn.
 \tag{EP13}
```
The equality uses the direct local inverse-different quotients.
Unramified factors contribute exponent zero.

If $`\mathcal B_{\mathrm{bad}}`$ is RC's rank-below-eight set,
$`R=\prod_{p\in\mathcal B_{\mathrm{bad}}}p`$, and its cardinality
is $`b_{\mathrm{bad}}`$, the [bad-prime radical bound RC15](rallis-good-rank-coercivity.md#6-exact-finite-test-and-arithmetic-size-of-the-remaining-support) implies
```math
\prod_{p\in\mathcal B_{\mathrm{bad}}}p^{a_p}
       \le R n^{b_{\mathrm{bad}}},\qquad
 R\le n^{10/3}M(P)^6 .
```
At a fixed Mahler ceiling this is $`\exp(O((\log n)^2))`$.
For the quadratic-module level the dyadic factor may require
one additional factor two; no analogous loss occurs at odd primes.
This is a bound on the remaining local coefficient depths, not on
a geometric quotient volume or the full curve-source norm.

## 8. Consequence for the remaining joint block

Partition RC's bad set into odd primes with $`pA_p=0`$, and the
remaining set $`\mathcal W`$. For a maximal trace lattice,
$`\mathcal W`$ consists only of the possibly dyadic prime and
wild primes with higher exponent. Those odd wild primes are at
most $`n`$, since $`p`$ divides a ramification index at most $`n`$.

All operators commute on the common source. On $`W=(\ker S)^\perp`$
every elementary-prime factor is invertible and EP11 applies.
The remaining joint block is positive on $`W`$, by the [RC global-positivity argument](rallis-good-rank-coercivity.md#5-exact-classical-operator-identity-and-the-bad-block-kernel). If
```math
\kappa_{\mathcal W}
 =\lambda_{\min}\left(
      \prod_{p\in\mathcal W}\mathcal T_p\bigg|_W\right)>0,
```
then
```math
\kappa_{\mathrm{bad}}
     \ge3^{-b_{\mathrm{elem}}}\kappa_{\mathcal W},\qquad
 3^{b_{\mathrm{elem}}}
     \le R^{\log_2 3}
     \le n^{(10/3)\log_2 3}M(P)^{6\log_2 3}.
 \tag{EP14}
```
The empty remaining product is $`I`$. Thus all odd tame factors,
including their exact kernels, have a polynomial total cost above
the kernel. The higher-exponent/dyadic positive gap and the actual
Salem curve restriction remain open. The determinant factor in
[RC16](rallis-good-rank-coercivity.md#7-exact-relevance-and-the-remaining-lower-bound-problem) is unchanged; a polynomial tame-prime cost does not by itself close the final Mahler exponent budget. The finite operator statement
itself has no real-signature restriction in the positive-weight
range of RC.

## Written-proof review

The author reread the exact MC compression and RC contraction and source-space statements, and the specified primary different-ideal passages. The coordinating and five-flow researchers independently read the complete actual EP1--EP14 proof and passed it. Their checks included the finite induced module, both normalized Hecke cells, exact evaluation Gram, odd-rank phases, noncommuting factorization, rank-deficient singular-value bound, homotopy and arithmetic depth conversion. The five-flow researcher also reopened Conrad's stated primary passages.

The explicit rank-below-eight dimension observation and palindrome self-adjointness argument record details checked in those reviews. Both reviewers then read the complete saved proof and both navigation changes; both final saved-file mathematical and navigation reviews passed. The full-basis tensor convention was also checked explicitly. The final change records these completed reviews only. No numerical tests or formal verification are claimed.
