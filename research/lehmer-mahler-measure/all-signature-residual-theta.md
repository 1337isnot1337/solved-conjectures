# Residual realization of the exact theta channel in all signatures

**Partial research (2026-11-30).**
Let $`V=(E,Q)`$ be the reciprocal norm-trace space of signature
$`(p,q)`$, with
```math
 p+q=2d,\qquad q\ge1,\qquad k=(p-q)/2=d-q\ge4.
 \tag{AR1}
```
Use the [boost metric and theta kernel](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity)
of AS and the [Petersson and Haar-probability normalizations](all-signature-theta-norm.md#1-extending-the-adjoint-norm)
of AN and GN. The conclusion
concerns the exact eigenvalue $`q(p-2)`$ projection of the normalized
norm-$`d`$ shell. The [low-weight continuation](low-weight-residual-theta.md)
completes residual-spectrum membership in every reciprocal signature
of degree at least ten. It neither identifies a higher-rank leading mixing
channel nor bounds its Cartan period. The argument reuses the proved
[lower-lift calculation](residual-slow-theta.md#2-the-lower-theta-lift-is-nonzero), RT2--RT6.

## 1. The rational Witt tower reaches a positive-definite member

After removing $`j<q`$ rational hyperbolic planes, the remaining
quadratic space has signature $`(p-j,q-j)`$ and dimension
$`2k+2(q-j)\ge2k+2\ge10`$. It is indefinite. Meyer's theorem therefore
provides a rational isotropic vector, and a rational hyperbolic plane
splits off. Iterating gives
```math
 V=V_0\perp H^q,\qquad
 \dim V_0=2k,\qquad V_0(\mathbb R)>0,\qquad
 \mathop{\mathrm{Witt}}_{\mathbb Q}(V)=q.
 \tag{AR2}
```
The last equality also uses the real Witt index $`q`$ as an upper
bound. This is a rational decomposition, not an integral decomposition
of $`\mathcal O_E`$.

For the exact version of Meyer used here see Peters--Sterk,
*Symmetric and Quadratic Forms*, version June 2024,
[Corollary 3.3.4, printed page 77](https://cpeters1.win.tue.nl/Books/QuadraticForms/QuadForms.pdf).
It states the indefinite rational isotropy theorem in dimension at
least five. No stronger isotropy assertion in small dimension is used.

## 2. Reusing the nonzero compact lower lift

Let $`\pi`$ be any irreducible cuspidal $`SL_2(\mathbb A)`$
constituent of the weight-$`k`$ source, with the Hermitian
contragredient convention used in RT. The space $`V_0`$ in AR2 has
precisely the dimension and archimedean signature needed in RT2--RT6:
the doubled Siegel--Weil parameter is $`k-3/2`$, and
$`2k\ge8`$ lies beyond all finite-place reducibility dimensions
in the cited Gan--Qiu--Takeda Proposition 5.1. The local map is onto;
Yamana's finite-place open-cell lemma supplies nonzero data at the
finitely many bad places.

For clarity, the two nonzero estimates used in that proof depend on
$`k`$, not on the number $`q`$ of hyperbolic planes subsequently
added:
```math
 Z_\infty=\frac{2^{2-k}\pi}{k-1}>0,\qquad
 |Z_\ell-1|\le
 \frac{1+\ell^{-1}}{\ell^{k-2}-1}
 \le\frac1{\ell(\ell-1)}
 \quad\text{at every good finite prime }\ell .
 \tag{AR3}
```
The global doubled integral is in the absolute-convergence range,
since its orthogonal target is compact and its genus-two parameter
is $`k-3/2>3/2`$. Thus the same proof, with this particular
positive-definite $`V_0`$, gives
```math
 \sigma=\Theta_{V_0}(\pi)\ne0,\qquad
 \sigma\text{ irreducible cuspidal},\qquad
 \sigma_\infty=\mathbf1,\qquad
 \Theta_{SL_2}(\sigma)=\pi .
 \tag{AR4}
```
Here the real triviality follows from the nonzero lift with an
$`O(V_0(\mathbb R))`$-invariant Gaussian. This does not assert
that the prescribed original finite Schwartz vector has a nonzero
lower lift or furnish a norm-controlled inverse of that lift.

The precise primary references and convergence restrictions are
those in the [lower-lift proof](residual-slow-theta.md#2-the-lower-theta-lift-is-nonzero): Gan--Qiu--Takeda
[arXiv:1207.4709v3, Proposition 5.1 and Section 5.4, printed pages 24--25](https://arxiv.org/pdf/1207.4709v3);
Yamana, *L-functions and theta correspondence for classical groups*,
[Appendix A, Lemma A.2](https://link.springer.com/article/10.1007/s00222-013-0476-x);
and Mœglin's irreducibility/involutivity result cited below.
No dimension-restricted global theorem is extended beyond its range.

## 3. Applying the actual q-step residue theorem

Let $`P_q`$ stabilize the rational maximal isotropic $`q`$-plane
in AR2. Its Levi is $`GL_q\times O(V_0)`$. Use normalized induction
```math
 I_q(s,\sigma)=
 \mathop{\mathrm{Ind}}_{P_q(\mathbb A)}^{O(V)(\mathbb A)}
       (|\det|^s\boxtimes\sigma).
 \tag{AR5}
```
This means that the transformation law includes
$`\delta_{P_q}^{1/2}`$; the character written in AR5 is the
normalized Levi character. For $`q>1`$ the $`GL_q`$ datum is
one-dimensional, not a cuspidal $`GL_q`$ representation.

Apply Mœglin, *Quelques propriétés de base des séries théta*,
J. Lie Theory 7 (1997), 231--238,
[Section 1 theorem, printed page 232](https://www.heldermann-verlag.de/jlt/jlt07/MOEG2PL.PDF),
with her
$`X=V_0`$, $`Y`$ the symplectic plane,
$`d(X)=2k`$, $`d(Y)=3`$, and $`a=q`$.
Her hypothesis $`d(Y)\le d(X)`$ holds. Part (ii) consequently
allows every $`a\ge1`$, including the given $`q`$, rather than
only sufficiently large tower height. Her $`\chi_Y`$ is trivial
for this symplectic plane. Her exact definitions are
$`s_{X,Y}=(d(X)-d(Y)+1)/2`$ and
$`s_a=s_{X,Y}+(a-1)/2`$. Hence
```math
 \Theta_V(\pi)=
 \mathop{\mathrm{Res}}_{s=s_q} E_{P_q}(s,\sigma),\qquad
 s_q=k-1+\frac{q-1}{2}
       =d-\frac{q+3}{2}.
 \tag{AR6}
```
The equality is of generated automorphic spaces, with the residue
understood exactly as the theorem's at-most-simple pole expression.
In particular it is not a coefficient-one formula for a specified
original Schwartz vector. Mœglin's proof on printed pages 234--236
explicitly treats the noncuspidal $`GL_a`$ character by expressing
it through the $`GL_1^a`$ cuspidal-data parabolic. Thus applying
the theorem for $`q>1`$ does not insert an unstated cuspidality
assumption on the first Levi factor.

## 4. Matching the geometric eigenvalue and removing the cuspidal part

For $`SO(p,q)`$ in the AS boost metric the positive restricted
roots $`e_i\pm e_j`$ have multiplicity one, and $`e_i`$ has
multiplicity $`p-q=2k`$. Therefore
```math
 \rho_i=d-i\qquad(1\le i\le q).
 \tag{AR7}
```
The trivial representation of $`GL_q(\mathbb R)`$ has
infinitesimal parameters $`(q+1-2i)/2`$. With the normalized
induction in AR5 its split parameters at the residue are
```math
 \lambda_i=s_q+\frac{q+1-2i}{2}
           =d-1-i=\rho_i-1 .
 \tag{AR8}
```
The compact $`O(2k)`$ factor is trivial by AR4. In particular,
on the spherical vectors of the lift the positive Laplacian
eigenvalue is
```math
 \sum_{i=1}^{q}(\rho_i^2-\lambda_i^2)
 =\sum_{i=1}^{q}(2d-2i-1)
 =q(2d-q-2)=q(p-2).
 \tag{AR9}
```
This agrees with [the kernel identity AS3](all-signature-theta-channel.md#1-setup-and-the-geometric-kernel-identity)
in its stated metric normalization. The spherical vector is supplied by the
$`O(p)\times O(q)`$-invariant Gaussian in the original theta
construction. Formula AR9 also directly checks the $`q=1`$
specialization $`s_1=d-2`$ and eigenvalue $`2d-3`$.

The [already proved AN3](all-signature-theta-norm.md#2-the-coefficient-representative)
identifies the full eigenprojection of the
normalized physical shell as
```math
 \Pi_\theta F_d
   =\frac{\sqrt d\,\nu}{2\omega}
       \left(\frac{2\pi}{d}\right)^{q/2}
                 \mathcal B\mathcal Q_{d,k}.
 \tag{AR10}
```
Decompose this finite-level cuspidal source into its irreducible
constituents and apply AR6 to each. The resulting vector is already
square-integrable by AN1. Hence the actual shell projection belongs
to the residual spaces in AR6. Moreover Mœglin's
[Section 2 theorem (ii), printed page 237](https://www.heldermann-verlag.de/jlt/jlt07/MOEG2PL.PDF)
states orthogonality of every positive tower lift to every
cuspidal form on that higher group. It applies with $`a=q>0`$.
Consequently
```math
 \Pi_{\mathrm{cusp}}\Pi_\theta F_d=0.
 \tag{AR11}
```
This says that the cuspidal part of this particular shell projection
vanishes. It does not say that the entire geometric
$`q(p-2)`$ eigenspace has no cuspidal forms.

## 5. Scope and review status

This proves the displayed residual realization for every reciprocal
signature with $`k\ge4`$. The [low-weight continuation](low-weight-residual-theta.md)
uses a mixed-signature lower lift and first occurrence to cover
weights two and three. It proves abstract residual membership in
weight one as well, without specifying the inducing data in the
positive-definite binary first-occurrence case. The
[norm bounds](low-weight-theta-norm.md) remain unchanged. No
higher-rank mixing estimate or torus-period upper bound follows.
The [rank-one null-line torus unfolding](residual-slow-theta.md#4-torus-orbit-decomposition-in-the-convergence-half-plane), RT8--RT12,
is not reused for the $`q`$-plane parabolic in AR5.

The author, coordinating researcher and an independent reviewer
read AR1--AR11. The source checks included the actual Mœglin theorem
on printed page 232, its $`GL_a`$ reduction on pages 234--236,
the orthogonality statement on page 237 and the stated Meyer theorem.
The lower-lift proof and its primary-source checks are reused from
the reviewed RT note. The coordinating researcher and independent
reviewer also passed the final saved proof, the RT navigation link
and the campaign README. No numerical tests were used; this is a
written-proof result.
