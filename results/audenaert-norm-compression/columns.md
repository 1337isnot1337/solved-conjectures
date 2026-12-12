# Why two columns suffice below four thirds

[Application](interval.md) · [Sources and checks](interval-audit.md)

This is the reduction of [Yicen Ma, Sections 1–6](https://doi.org/10.5281/zenodo.24859135),
specialized to $`1<p<4/3`$. We give the argument for clarity.
An additive quadratic perturbation lets us use approximate axis
covers. The two-column principle and the signed pencil comparison
are due to Ma.

Let $`s=p/(2-p)`$, so $`1<s<2`$ and $`p=2s/(s+1)`$.
Suppose the lower comparison fails for a two-row table of blocks.
We will obtain a two-column failure.

## Covering matrices

For a positive semidefinite $R$ we use
```math
 (s+1)\mathrm{Tr}\,R^{p/2}
 =\inf_{Z\succ0}\left(s\,\mathrm{Tr}\, Z^{-1}R+\mathrm{Tr}\,Z^s\right).
 \tag{1}
```
Diagonalize $Z$, minimize each scalar term, and use concavity of
$`x^{p/2}`$ on the diagonal entries of $R$. Equality in the infimum
uses $`Z=R^{1/(s+1)}`$ with a limit on the kernel.

Fix the two row spaces. For $Z\succ0$ on their direct sum consider
all columns $`F=(F_1^t,F_2^t)^t`$ with
$`\mathrm{Tr}\,Z^{-1}FF^*=1`$. The real norm vectors
$`c=(\|F_1\|_p,\|F_2\|_p)^t`$ form a compact set. Indeed the Gram
$`FF^*`$ suffices, so the width may equal the total row dimension.
Call a real symmetric two-by-two $G$ a cover if $`G\succeq cc^t`$
for all these vectors. Covers exist, are uniformly positive
definite by testing each axis, and satisfy equivalently
$`c^tG^{-1}c\le1`$ for all these vectors with $G\succ0$.

For some $Z$ every cover satisfies
$`\mathrm{Tr}\,G^s>\mathrm{Tr}\, Z^s`$.
Indeed choose $Z$ using (1) so that the trial value for the
violating table $T$ with $`R=TT^*`$ is strictly below
$`(s+1)\|C_p(T)\|_p^p`$. For each block column with norm
vector $c$ the covering inequality, rescaled, gives
$`c^tG^{-1}c\le\mathrm{Tr}\,Z^{-1}FF^*`$. Sum and apply (1) to
the compressed table with test matrix $G$ to get the claim.

## A convex difference for fixed cover

Use $`D(u,v)=\mathrm{diag}(u,v)`$ on either pair of spaces,
with identity factors understood. For $H=G,Z$ put
```math
 \Gamma_H^\pm(u,v)=
 \mathrm{Tr}\big[(H^{1/2}D(u,v)H^{1/2})_\pm^s\big].
```
The positive and negative parts are both nonnegative matrices.
For $`uv\le0`$ the cover gives
```math
 \Gamma_G^\pm(u,v)\ge \Gamma_Z^\pm(u,v).                   \tag{2}
```
To see this for $`u\ge0\ge v`$ write
$`H_0=Z^{1/2}D(u,v)Z^{1/2}`$. If the positive part is nonzero take
$`F=Z^{1/2}(H_0)_+^{s/2}/(\mathrm{Tr}(H_0)_+^s)^{1/2}`$.
It has the required normalization, and
$`F^*D F=(H_0)_+^{s+1}/\mathrm{Tr}(H_0)_+^s\succeq0`$.
For positive matrices the Schatten $`p/2`$ quasi-norm is
superadditive, by applying trace concavity to a mixture of the
two normalized matrices. Apply this to
$`u F_1^*F_1=F^*DF+|v|F_2^*F_2`$ to get
```math
 (\Gamma_Z^+)^{1/s}=\|F^*DF\|_{p/2}
 \le u c_1^2+v c_2^2
 \le (\Gamma_G^+)^{1/s}.
```
The last bound uses $`\|G^{-1/2}c\|_2\le1`$ and the Rayleigh
quotient. Swapping axes and negating the coefficients gives (2).

For $`0<t<1`$ the function
```math
 f_G(t)=\Gamma_G^+(t,1-t)-\Gamma_Z^+(t,1-t)
```
is convex. Indeed, [Heinävaara's tracial joint spectral measure,
Theorem 1.4 and Lemma 1.6](https://arxiv.org/pdf/2310.03227v1#page=2),
applied to $`H^{1/2}D(1,0)H^{1/2}`$ and
$`H^{1/2}D(0,1)H^{1/2}`$, gives a finite positive measure
$\mu_H$ on $[0,1]$ with
```math
 \Gamma_H^\pm(u,v)=\int [uw+v(1-w)]_\pm^s\,d\mu_H(w).
```
For the two one-sided powers, the theorem's transform divides by
$`s(s+1)`$. Its planar measure is in the nonnegative quadrant.
Weight by $`s(s+1)(a+b)^s`$ and push forward under
$`w=a/(a+b)`$, ignoring the origin. The total mass is
$`\mathrm{Tr}\,H^s`$ by setting both coefficients to one.

For $`L(t)=tw+(1-t)(1-w)`$ we have
```math
 \int_{\mathbb R\setminus[0,1]}\frac{L(z)_-^s}{|z-t|^3}\,dz
 =\mathrm{B}(s+1,2-s)|L'|^2 L(t)^{s-2}.
```
This is zero for a constant function. Otherwise substitute
$`h=|z-t|\,|L'|/L(t)`$ on the negative half-line of $L$ and
integrate $`(h-1)^s/h^3`$ from one to infinity.
Differentiate twice under each finite measure in the interior,
where $L$ is locally bounded away from zero. The identity,
integrated separately for $G,Z$, and (2) for the negative parts
give $`f_G''(t)\ge0`$.

## At most two active directions are needed

Let $`f(t)=\min_G f_G(t)`$ over covers for $`0<t<1`$.
The minimum is attained, unique and continuous in the interior.
Indeed the objective uses the trace $s$-power of
$`D(t,1-t)^{1/2}G D(t,1-t)^{1/2}`$, strictly convex in $G$ with
locally uniformly bounded sublevel sets, and the feasible set
is closed and convex.

The limsup of $f$ at either endpoint is at most zero. For example
every norm vector satisfies $`c_2^2\le y=\|Z_{22}\|_s`$
by Schatten Hölder applied to the second block row of
$`Z^{1/2}`$ times $`Z^{-1/2}F`$, since $`1/p=1/(2s)+1/2`$.
Thus $`\mathrm{diag}(M,y+\delta)`$ is a cover for any
$`\delta>0`$ and sufficiently large $M$, by boundedness of $c_1$.
Its value at zero is $`(y+\delta)^s-y^s`$, giving the claim.
Interchange the roles for the other endpoint.

As $`f(1/2)>0`$, the function $`f(t)-\epsilon t(1-t)`$ has
a positive interior maximum at some $t_0$ for small
$`\epsilon>0`$. Let $G$ minimize there. The gradient of the
objective in $G$ belongs to the cone of
$`j j^t`$ with $`c^tG^{-1}c=1`$ and $`j=G^{-1}c`$.
Indeed this cone is closed by compactness and
$`\mathrm{Tr}(G j j^t)=1`$. Otherwise separation gives a direction
of strict decrease pairing nonnegatively with all these matrices.
Add a small multiple of the identity to make the pairings strict.
All active constraints then improve to first order, and compactness
gives feasibility for a small step by treating a neighborhood
of the active set and its complement separately.

Take a positive combination with linearly independent generators,
by removing linear dependencies. There can be at most three.
If three are needed the gradient is interior to their cone in
the three-dimensional space of symmetric matrices. Keeping $G$
fixed, gradients for nearby $t$ still belong to that cone. For
every cover $G'$ and each active vector,
$`j^t G' j\ge(j^t c)^2=1=j^t G j`$. Thus convexity in $G$
keeps this same $G$ optimal nearby. But
$`f_G(t)-\epsilon t(1-t)`$ is strictly convex there, impossible
at a local maximum. Hence at most two generators suffice.

## Reconstructing a violating table

Scale both $G,Z$ on the left and right by
$`D(t_0,1-t_0)^{1/2}`$. This gives a bijection of the covers
and normalized columns by the same row scaling on $F,c$. The
new objective is the unscaled trace difference, still positive.
Under the congruence the gradient and the active generators
transform by the inverse congruence. Reusing the letters, we have
```math
 \mathrm{Tr}\,G^s>\mathrm{Tr}\,Z^s,\qquad
 G^{s-1}=\sum_{i=1}^2 h_i j_i j_i^t,\qquad
 j_i=G^{-1}c_i,\quad j_i^t G j_i=1 .
```
Here the gradient factor $s$ is absorbed in $`h_i>0`$, and rank
forces two terms. Pick the realizing columns $F_i$. Assemble
$T$ with block columns $`\sqrt{h_i}F_i`$. Its norm table $C$ has
$`CC^t=G^{s+1}`$, so
```math
 \|C\|_p^p=\mathrm{Tr}\,G^s=\sum_i h_i
          =\mathrm{Tr}\,Z^{-1} TT^*.
```
Formula (1) gives $`\|T\|_p^p<\|C\|_p^p`$ as claimed.
