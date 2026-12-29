# Relative projective conductor of the actual scalar source blocks

**Reviewed research, 2026-12-01.** This continues the
[TS1–TS12 scalar bound](quaternary-tempered-scalar-bound.md) for the
actual [maximal-auxiliary source](maximal-order-auxiliary-source.md)
$`\Psi_+`$. It bounds the conductor of
$`\mathop{\rm Ad}(\Pi)\otimes\chi_W`$ on every nonzero evaluated
block. It does not bound the chosen $`GL_2`$ central character, the
full cyclic Rallis operator, a standard value, or the specific
period-product norm. The [analytic comparison](adjoint-value-discriminant-damping.md)
uses the conductor proved here while retaining the absolute field
discriminant explicitly.

## 1. A principal subgroup fixing the actual relative Weil vector

Let $`k`$ have ring $`O`$, uniformizer $`\varpi`$, residue cardinality
$`q`$, and $`e=v(2)`$. Use an additive character of conductor $`O`$.
Let $`L`$ be an integral quadratic lattice, with polar dual $`L^\#`$
and largest polar elementary exponent $`A\ge0`$. Thus
$`L^\#\subseteq\varpi^{-A}L`$. Put

```math
                         n=2A+2e+1.
 \tag{PC1}
```

The finite coset space $`E_L`$ consists of functions supported on
$`L^\#`$, constant on $`L`$. It is stable under $`SL_2(O)`$:
upper unipotents preserve it because $`Q(L)`$ is integral and
$`B(L^\#,L)`$ is integral; Fourier transform preserves it by polar
duality. The usual diagonal formula also preserves it.

In fact $`K_{SL_2}(\varpi^n)`$ acts trivially on $`E_L`$. For upper
unipotents, $`Q(L^\#)\subseteq\varpi^{-2A}O`$, so
$`b\in\varpi^nO`$ gives $`\psi(bQ(x))=1`$ on its support.
Lower unipotents act trivially by Fourier conjugation. For
$`t\in1+\varpi^nO`$, multiplication by $`t`$ fixes each coset of
$`L`$ in $`L^\#`$, since $`n\ge A`$. Also $`t`$ is a square:
Hensel applied to $`X^2-t`$ at one works since $`n>2e`$. The
quadratic character in the even-rank diagonal Weil formula is
therefore one, and $`|t|=1`$. Finally, a matrix in
$`K_{SL_2}(\varpi^n)`$ has upper-left entry
$`a\in1+\varpi^nO`$ and a Gauss decomposition into these lower,
diagonal and upper elements, with both unipotent parameters in
$`\varpi^nO`$. Therefore

```math
             E_L\text{ is fixed pointwise by }K_{SL_2}(\varpi^n).
 \tag{PC2}
```

This conservative bound makes no assertion about the minimal fixer.
In the actual source, [TS8](quaternary-tempered-scalar-bound.md#4-the-actual-relative-lattice-after-trace-character-transport)
places the relative literal vector in $`E_L`$; no equality with
the modular cyclic coefficient module is required.

Let $`A_v`$ be the raw scalar operator with unit Weil vector $`e_0`$:

```math
 A_v=\int_{SL_2(k)}\langle\omega(g)e_0,e_0\rangle
                                \overline{\pi_v}(g)\,dg.
```

TS7 gives its convergent bounded-operator meaning. By PC2 its kernel
is bi-invariant under $`K_{SL_2}(\varpi^n)`$. Consequently its image
is fixed by that subgroup, and it kills the orthogonal complement
on input. In particular,

```math
         A_v\ne0\quad\Longrightarrow\quad
                 \pi_v^{K_{SL_2}(\varpi^n)}\ne0.
 \tag{PC3}
```

Complex conjugation does not change the invariant-vector assertion.
This is a statement about the scalar convolution image. It does not
assert that evaluation of an arbitrary finite intertwiner is
equivariant for a larger compact than its originally prescribed one.

## 2. A local determinant twist and the projective conductor

Let $`\Pi_v`$ be the actual TS2–TS4 lift containing $`\pi_v`$.
Transporting $`\pi_v`$ by the additive-character conjugation is
conjugation by an element of $`GL_2(k)`$, so it still occurs in
$`\Pi_v|_{SL_2(k)}`$. Choose a nonzero
$`K_{SL_2}(\varpi^n)`$-fixed vector in $`\Pi_v`$.

The group $`K_{GL_2}(\varpi^n)`$ normalizes
$`K_{SL_2}(\varpi^n)`$. The span of this vector's orbit under
$`K_{GL_2}(\varpi^n)`$ is finite dimensional by smoothness and
compactness, and its action factors through the determinant quotient
$`1+\varpi^nO`$. This compact abelian action has an eigenvector with
a smooth character $`\eta`$. Extend $`\eta`$ to $`k^*`$: first
extend the induced character of a subgroup of a finite quotient of
$`O^*`$, then choose any unit-modulus value on a uniformizer.
Twisting $`\Pi_v`$ by the inverse determinant character yields
$`\Pi'_v`$ with

```math
 (\Pi'_v)^{K_{GL_2}(\varpi^n)}\ne0,\qquad
 \mathop{\rm Ad}(\Pi'_v)=\mathop{\rm Ad}(\Pi_v).
 \tag{PC4}
```

No compatibility between these local twists at different places is
needed or claimed. They bound the conductor of a fixed global
projective parameter, not of a newly constructed global lift.

Miyauchi–Yamauchi, arXiv:2107.08130v2, Theorems 1.1–1.2 and their
proofs in Sections 2–3, imply for a generic $`GL_2`$ representation
that $`K_{GL_2}(\varpi^n)`$ invariants force
$`a(\Pi'_v)\le2n`$. Indeed, its essentially square-integrable
inducing factors have conductors at most $`n`$ times their
dimensions, and conductors add under this generic induction.
The chosen local lift is generic, as is its twist. Thus

```math
                         a(\Pi'_v)\le2n.
 \tag{PC5}
```

Here is the needed elementary Weil–Deligne conductor bound,
including monodromy. For a Weil–Deligne space $`V`$ with finite
inertia image,

```math
 a(V,N)=\mathop{\rm Swan}(V)+\dim V-\dim((\ker N)^I).
```

For two such spaces $`V,W`$, the tensor of their inertia-fixed
monodromy kernels lies in the corresponding kernel for
$`V\otimes W`$. Its codimension is at most $`\dim W`$ times the
first codimension plus $`\dim V`$ times the second. At every
positive ramification subgroup, the same inequality holds for
fixed spaces, and integration gives the analogous Swan bound.
Consequently,

```math
 a(V\otimes W)\le\dim(W)a(V)+\dim(V)a(W).
```

Duality preserves the conductor: on inertia invariants the rank of
the transpose monodromy equals the original rank, and Swan is
unchanged. For the two-dimensional parameter $`\rho`$ of $`\Pi'_v`$,
$`\rho\otimes\rho^\vee=1\oplus\mathop{\rm Ad}(\rho)`$.
Therefore PC5 gives

```math
                        a(\mathop{\rm Ad}\Pi_v)\le8n.
 \tag{PC6}
```

The same tensor argument for a character $`\xi`$ gives
$`a(\mathop{\rm Ad}\Pi_v\otimes\xi)
\le a(\mathop{\rm Ad}\Pi_v)+3a(\xi)`$.
For the actual quadratic character $`\chi_W=\eta_E\eta_A`$,
$`a(\chi_W)\le\delta_E+\delta_A`$ by the quadratic local
discriminant-conductor identity; split factors have exponent zero.
We conclude

```math
 a(\mathop{\rm Ad}\Pi_v\otimes\chi_W)
                     \le8n+3\delta_E+3\delta_A.
 \tag{PC7}
```

At a relative-good place outside $`S`$, the nonzero scalar operator
has image in the adapted maximal-compact spherical space by
[CW11](cyclic-riesz-energy-frame.md#4-the-relative-unimodular-common-different-local-factor).
Repeating PC4 with $`K_{GL_2}=GL_2(O)`$ and determinant quotient
$`O^*`$ gives a spherical determinant twist. Thus
$`\mathop{\rm Ad}\Pi_v`$ is unramified there, and $`\chi_W`$ is
unramified too. In particular, the actual standard conductor
exponent is zero outside $`S`$. This conclusion does not require
the originally chosen central character to be unramified.

## 3. Literal exponents and the global arithmetic conductor

At dyadic places $`A/F`$ is unramified or split. TS8–TS9 give
$`A\le6e+2`$, so $`n\le14e+5\le19e`$. Also
$`\delta_E\le2e+1`$ and $`\delta_A=0`$. Hence PC7 yields

```math
 a(\mathop{\rm Ad}\Pi_v\otimes\chi_W)\le161e
                         \qquad(v\mid2).
 \tag{PC8}
```

At odd places where $`E/F`$ ramifies, the binary polar exponents
are $`1,2`$. The auxiliary exponents are $`0,0`$ or $`0,1`$,
so $`A\le2`$ and $`n\le5`$. Both quadratic ramification
exponents are at most one. We may use

```math
 a(\mathop{\rm Ad}\Pi_v\otimes\chi_W)\le46
                       \qquad(v\text{ odd, }E\text{ ramified}).
```

At odd places where only $`A/F`$ ramifies, which lie above three,
$`A=1`$, $`n=3`$, $`\delta_A=1`$ and $`\delta_E=0`$ give
$`27`$. Consequently a convenient uniform global inequality is

```math
 N\mathfrak f(\mathop{\rm Ad}\Pi\otimes\chi_W)
                       \le2^{161d}3^{27d}R_E^{46}.
 \tag{PC9}
```

Indeed, $`\prod_{v\mid2}q_v^{e_v}=2^d`$, the product of $`q_v`$
over any set of primes above three is at most $`3^d`$, and the
product over odd $`E`$-ramified places is at most $`R_E`$.
Overlap is harmless: the above-three factor is needed only at
places not already charged to $`R_E`$.

The completed degree-three function has arithmetic conductor

```math
 C_{\mathrm{arith}}
 =D_F^3N\mathfrak f(\mathop{\rm Ad}\Pi\otimes\chi_W)
 \le D_F^3\,2^{161d}3^{27d}R_E^{46}.
 \tag{PC10}
```

At infinity $`\Pi`$ is fixed holomorphic weight two and
$`\chi_W`$ is quadratic. Thus the gamma shifts range over a fixed
finite set, independently of the field, its absolute different
and the particular source block. At any fixed real spectral
argument, the archimedean analytic-conductor factor is
$`\exp(O(d))`$. In bounded-Mahler families,
$`R_E=\exp(o_B(d))`$, so $`C_{\mathrm{arith}}\le D_F^3\exp(O(d))`$.

The exponent of the absolute trace different has disappeared from
the relative finite conductor because change of character is
$`GL_2`$ conjugation. The universal $`D_F^3`$ in the completed
function remains. Every nonzero evaluated block has been retained.

## 4. Scope of the next estimate

PC10 is a conductor bound, not an estimate at one. A convexity
comparison must use the actual completed functional equation and
gamma factors, including possible poles away from one. QA's GQT
input allows restriction to nonzero theta blocks, whose standard
function is holomorphic at one; it does not itself give a uniform
bound there. The [following comparison](adjoint-value-discriminant-damping.md)
supplies that analytic step.

Even a satisfactory scalar bound only combines with TS12 to bound
$`A=ER_CE^*`$. The actual
[one-period inverse energy](one-period-inverse-energy.md#3-scalar-evaluation-and-the-inverse-identity)
also requires a lower bound for its specific scalar vector $`z`$,
or a direct period-specific inverse estimate. No such lower bound
follows from PC1–PC10. The near-one Salem quantifier of AS remains
unchanged.

## Written-proof and source review

The author opened [Miyauchi–Yamauchi's actual v2 PDF](https://arxiv.org/pdf/2107.08130v2)
(arXiv header 19 February 2022), Theorems 1.1–1.2 and their complete
proofs in Sections 2–3 (printed 2–6). Only the upper-conductor
implication is used; no lower-bound corollary is needed. The TS
proof and saved CW relative scalar/spherical interface were also
reopened. The tensor-conductor and principal-fixer arguments are
supplied above in full.

The coordinating reviewer and an independent research reviewer
both read the complete PC1–PC10 draft and those actual primary
passages, and passed at SHA-256
`5be8391f8773b3701677438e13071e5218772be7cd84378fbfa4242e202c151b`.
The author, coordinating reviewer and three-flow reviewer then read
the complete saved proof and passed its final mathematical review.
Local links were checked. No numerical test or Lean
formalization is claimed.
