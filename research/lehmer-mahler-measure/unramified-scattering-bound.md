# The good-place scattering scalar of the Salem residual theta channel

**Partial research (2026-11-30).** For the Salem residual theta channel
in degree at least ten, this note bounds the scattering scalar at
unramified finite places independently of the degree. The residue
lower bound also records the number of omitted places. It does not
bound a global scattering operator, a ramified intertwiner, or a
torus period.

## 1. Representation and local measures

Use the [Salem residual construction](residual-slow-theta.md#1-conventions-and-the-smaller-positive-definite-space), RT1--RT8. Put
$`k=d-1\ge4`$, let $`V_0`$ be its positive quadratic space of dimension
$`2k`$, and let $`\sigma=\Theta_{V_0}(\pi)`$ be a nonzero irreducible
lower lift of a cuspidal automorphic representation of $`SL_2`$.
Write $`\chi=\chi_{V_0}`$. Choose a finite set $`S_f`$ containing every
place at which the group, representation, additive character or lattice
data below are ramified. No estimate for the size of this set is presumed.

At $`\ell\notin S_f`$, take hyperspecial compact groups and root measures
giving the integral unipotent subgroup volume one. The normalized
parabolic induction on $`O(V_0\oplus\mathbb H)`$ is
$`|\cdot|^s\boxtimes\sigma_\ell`$ from $`GL_1\times O(V_0)`$.
Let $`c_\ell(s)`$ be the scalar by which its unnormalized standard
intertwining integral sends the spherical section of value one to the
opposite spherical section of value one.

Kudla's unramified theta theorem gives the following standard
Satake multiset, with its quadratic twist retained:

```math
 \mathrm{Std}(\sigma_\ell)=
 \bigl(\chi_\ell\otimes\mathrm{Std}(\pi_\ell)\bigr)
 \ \sqcup
 \ \{|\cdot|^j:-(k-2)\le j\le k-2\}.
 \tag{SF1}
```

Here $`\mathrm{Std}(\pi_\ell)`$ has three eigenvalues
$`\{\alpha_\ell,1,\alpha_\ell^{-1}\}`$.
The source is Stephen Kudla, *Notes on the Local Theta Correspondence*
(1996), [VI.4, printed pages 104--105](https://www.math.utoronto.ca/skudla/castle.pdf).
Only this unramified parameter statement is used; no global Arthur
parameter or ramified local formula is being inferred.

## 2. Spherical scattering and its telescoping factor

The roots in the abelian radical of this maximal parabolic form the
standard representation of the dual orthogonal Levi. Casselman's
Gindikin--Karpelevich formula therefore gives

```math
 c_\ell(s)=
 \frac{L_\ell(s,\sigma_\ell,\mathrm{Std})}
      {L_\ell(s+1,\sigma_\ell,\mathrm{Std})}.
 \tag{SF2}
```

For clarity, in the split case the roots $`e_0\pm e_i`$ contribute
$`(1-\ell^{-1}z)/(1-z)`$ with
$`z=\ell^{-s}\beta_i^{\pm1}`$.
In the unramified nonsplit case the remaining relative short-root
factor is
$`(1-\ell^{-2(s+1)})/(1-\ell^{-2s})`$; it is exactly the product for
the two Frobenius eigenvalues $`1,-1`$ on the anisotropic plane.
There is no extra exterior-square factor for a one-dimensional general
linear Levi. These conventions are the normalized induction and integral
root measures of Casselman,
[*The unramified principal series of p-adic groups I: The spherical
function*, Compositio 40 (1980), Theorem 3.1 and Remark 3.3,
printed pages 397 and 400](https://www.numdam.org/item/CM_1980__40_3_387_0.pdf).

Multiplying SF2 outside $`S_f`$ and telescoping the consecutive
characters in SF1 gives

```math
 c^S(s)=
 \frac{L^S(s,\pi,\mathrm{Std}\otimes\chi)}
      {L^S(s+1,\pi,\mathrm{Std}\otimes\chi)}
 \frac{\zeta^S(s-k+2)}{\zeta^S(s+k-1)}.
 \tag{SF3}
```

The real place is not included in this formula. In particular, SF3 is
not a completed $`L`$-function or a global Maass--Selberg identity.

## 3. An elementary unitary Satake bound

One does not need temperedness to control the remaining high-argument
ratio. The unitary spherical coefficient of $`\pi_\ell`$ is bounded
in absolute value by one. For
$`a_j=\mathop{\mathrm{diag}}(\ell^j,\ell^{-j})`$ and a regular parameter
$`\alpha\notin\{1,-1\}`$, Casselman's Macdonald formula specializes to

```math
 \varphi_\alpha(a_j)=\frac{\ell^{-j}}{1+\ell^{-1}}
 \left[
   \alpha^j\frac{1-\ell^{-1}\alpha^{-1}}{1-\alpha^{-1}}
  +\alpha^{-j}\frac{1-\ell^{-1}\alpha}{1-\alpha}
 \right].
 \tag{SF4}
```

The formula is Theorem 4.2, printed page 403, in the same primary paper;
the compact subgroup has probability measure one. The parameter
$`\alpha`$ is the value on the coroot
$`\mathop{\mathrm{diag}}(\ell,\ell^{-1})`$, hence it is the nontrivial
standard eigenvalue for the dual $`PGL_2\simeq SO_3`$.

If $`|\alpha|>\ell`$, the first summand of SF4 has nonzero leading
coefficient and grows in modulus like $`(|\alpha|/\ell)^j`$; the
second tends to zero. This contradicts unitarity. Interchanging
$`\alpha`$ and $`\alpha^{-1}`$ proves

```math
 |\alpha_\ell|\le\ell,\qquad
 |\alpha_\ell^{-1}|\le\ell.
 \tag{SF5}
```

The exceptional parameters $`\alpha\in\{1,-1\}`$ already satisfy this bound.
Twisting by the unramified quadratic character preserves the bound.

## 4. Uniform scalar estimates

For real $`s\ge3`$, each twisted standard eigenvalue $`\beta`$
satisfies $`|\beta|\le\ell`$. Thus its local ratio obeys

```math
 \frac{1-\ell^{-s}}{1+\ell^{1-s}}
 \le
 \left|\frac{1-\beta\ell^{-s-1}}{1-\beta\ell^{-s}}\right|
 \le
 \frac{1+\ell^{-s}}{1-\ell^{1-s}}.
 \tag{SF6}
```

These products converge absolutely and are nonzero for
$`\Re s>2`$. The lower comparison factors increase with $`s`$ and
are less than one, while the upper factors decrease and exceed one.
Omitting primes improves both bounds. Consequently, uniformly in
$`k,\pi,\chi,S_f`$,

```math
 c_- \le
 \left|
 \frac{L^S(s,\pi,\mathrm{Std}\otimes\chi)}
      {L^S(s+1,\pi,\mathrm{Std}\otimes\chi)}
 \right|
 \le c_+,
 \qquad s\ge3,
 \tag{SF7}
```

where

```math
 c_-=\left(\frac{\zeta(4)}{\zeta(3)\zeta(2)}\right)^3,
 \qquad
 c_+=\left(\frac{\zeta(3)\zeta(2)}{\zeta(6)}\right)^3.
 \tag{SF8}
```

At the reviewed residual parameter $`s_0=k-1`$ the good-place scalar
has a simple pole and

```math
 \mathop{\mathrm{Res}}_{s=s_0}c^S(s)=
 \frac{L^S(k-1,\pi,\mathrm{Std}\otimes\chi)}
      {L^S(k,\pi,\mathrm{Std}\otimes\chi)\zeta^S(2k-2)}
 \prod_{\ell\in S_f}(1-\ell^{-1}).
 \tag{SF9}
```

If $`r=|S_f|`$, the $`i`$-th distinct prime is at least
$`i+1`$, so the final product is at least $`1/(r+1)`$.
Also $`1\le\zeta^S(2k-2)\le\zeta(6)`$. Therefore

```math
 \frac{c_-}{\zeta(6)(r+1)}
 \le
 \left|\mathop{\mathrm{Res}}_{s=s_0}c^S(s)\right|
 \le c_+.
 \tag{SF10}
```

The bound concerns absolute modulus and does not assert positivity
of the twisted standard ratio.

## 5. The omitted primes for the original Weil type

For the original trace lattice $`L=\mathcal O_E`$, one may take
$`S_f=\{\ell:\ell\mid2D_E\}`$ for the representation-theoretic
scalar above, with locally chosen hyperspecial data. Indeed, at
an odd prime not dividing $`D_E`$, the lattice is self-dual.
Its finite Weil type on $`SL_2(\mathbb Z_\ell)`$ is trivial,
so every source constituent $`\pi_\ell`$ has a spherical vector.

The nondegenerate reduction of $`L`$ has dimension $`n=2d\ge10`$,
and hence has a nonzero isotropic vector. Lift it by Hensel's lemma
and choose and scale a partner so that its bilinear pairing with
the first vector is one. Since two is a
unit, subtracting its quadratic norm times the first vector makes
the partner isotropic. This splits off an integral unimodular
hyperbolic plane. Its orthogonal complement is self-dual and,
by rational Witt cancellation, is isometric to $`V_0`$ at this
prime. Kudla's unramified theorem then makes $`\sigma_\ell`$
spherical for that local hyperspecial identification.

Thus, using the [discriminant bound V5](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness),
the number of omitted primes obeys

```math
 \begin{aligned}
 r+1&\le 1+\log_2(2D_E)
 \\ &\le 2+n\log_2n+(2n-2)\log_2M(P).
 \end{aligned}
 \tag{SF11}
```

In particular SF10 implies the explicit lower bound

```math
 \left|\mathop{\mathrm{Res}}_{s=k-1}c^S(s)\right|
 \ge
 \frac{c_-}
 {\zeta(6)\,[\,2+n\log_2n+(2n-2)\log_2M(P)\,]}.
 \tag{SF12}
```

This chooses local hyperspecial vectors and the local integral
root measures for the scalar calculation. It does not assert that
the inducing section obtained from a fixed rational Witt splitting
is hyperspecial outside $`2D_E`$, nor does it bound a comparison
with a separately fixed global intertwiner measure. Those issues
cannot be removed by changing local coordinates.

## 6. Remaining operator and period issues

The ramified standard intertwiners are still operators on nontrivial
finite-level spaces. SF10 neither bounds them nor controls their
small singular values. The real scalar and the product of local
measures also have to be retained in a global residue-norm identity.
Even a complete scattering-norm comparison would leave the
continued torus-period functional to be bounded in that norm.
No positive termwise continuation of the null-ray orbit sum is used.

## 7. Review

The author, coordinating researcher and an independent reviewer read
SF1--SF10. The source checks included the actual Kudla theorem on
printed pages 104--105 and Casselman's printed pages 397, 400 and 403.
Both independent actual-draft mathematical and source reviews passed.
The coordinating researcher and independent reviewer also passed
the saved SF1--SF12 proof, RT and campaign README links, and local
navigation, including the local good-prime refinement and its
section and measure limitations. No numerical tests were used;
this is a written-proof calculation of the good-place
scalar, with the remaining operator and period limits stated above.
