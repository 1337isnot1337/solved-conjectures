# Erdős #324: genus test for the first dominant contact-scale limit

Erdős dot 1, 2026-12-06. Partial work for $`x^4+2x`$, continuing [the contact-scale obstruction](dot1-quartic-pell-contact-scale.md). This handles a genuinely mixed linear/quadratic leading balance, not all lifts.

Keep $`s,d,k`$, the potential-good-reduction coordinates, and the four coefficient valuations $`\lambda_1,\lambda_3,\lambda_0,\lambda_2`$ (ordered by $`yx,y\tau,y,y^2`$) from that note. At least one is negative. Choose a new $`W`$-scale $`\eta`$ in a finite extension with
```math
v_p(\eta)-v_p(s)=\max(-\lambda_1,-\lambda_3,-\lambda_0,-\lambda_2/2)>0.
```
Using $`U=sx,W=\eta y,L=1,T=kU+s^3\tau`$, the reduced cubic gives $`\tau=x^3`$ since $`\eta/s`$ vanishes in the residue field. The reduced quadric is therefore the plane equation
```math
G(x,y)=(1-x^2)^3+y(Jx^3+Kx+M)+Ny^2=0,
```
where $`J,K,M,N`$ are the first nonzero-scale residues of the affine terms, and not all are zero. The substitution into the quadric is the same Taylor computation as before; in particular its quadratic coefficient in $`\tau`$ is a unit.

Every geometric component of $`G=0`$ must have rational normalization for a putative degree-six lift. To see that no component of this limiting equation may be ignored, work over the DVR of the scale extension with the two exact equations in $`x,y,\tau`$. They reduce to a regular sequence $`\tau-x^3,\overline Q`$, with the second equation restricting to the nonzero polynomial $`G`$ on the first. Thus their quotient is DVR-flat: a relation $`\pi h=fF+gQ`$ reduces to a syzygy of the two regular-sequence terms, which is a multiple of the Koszul syzygy; subtract its lift and divide by $`\pi`$. Furthermore the unit leading $`\tau^2`$ term makes this affine model finite over the $`x,y`$ plane. The generic affine curve is the $`L=1`$ chart of the original quadric section, so the projection of this flat model lies in the closure of the generic image, and its special image contains the entire $`G=0`$. Stable reduction of the plane map then covers every component with a genus-zero source component.

## Nondegenerate quadratic balance

Assume $`N\ne0`$, $`J^2+4N\ne0`$, and $`R(1)R(-1)\ne0`$ for $`R(x)=Jx^3+Kx+M`$. These mean the double-cover discriminant
```math
\Delta(x)=R(x)^2+4N(x^2-1)^3
```
has degree six and avoids the two fixed contact abscissae. In this regime a rational normalization forces **all** of
```math
M=0,\qquad K\ne0,\qquad J+K\ne0,\qquad
3J+2K\ne0,\qquad N=-\frac{K^3}{27(J+K)}.
```

Indeed, at a repeated root of $`\Delta`$ the polynomial
```math
(3J+2K)x^2+3Mx+K
   =-\big((x^2-1)R'(x)-3xR(x)\big)
```
vanishes with order one less than the multiplicity of the root. This follows by differentiating $`R(x)^2/(x^2-1)^3`$, and its prefactors are units at a repeated root by the assumptions. Thus there can be at most two distinct double roots or one triple root, measured by the total repeated-root excess of at most two. Genus zero for the double cover needs at most two odd-multiplicity roots. A single triple root still leaves four odd roots, so the only possibility is two distinct double roots, both roots of this quadratic. This also rules out a zero leading coefficient $`3J+2K`$. The case of an identically zero quadratic here cannot occur, since it would give $`J=K=M=0`$, against $`R(1)R(-1)\ne0`$.

Divide $`R`$ by $`\rho=3J+2K`$ and $`N`$ by $`\rho^2`$, and set $`b=K/\rho,\ c=M/\rho`$, so the monic controlling quadratic is $`q=x^2+3cx+b`$. Its two roots must give the same value of $`R^2/(x^2-1)^3`$. The determinant of the degree-one remainders of the normalized $`R^2`$ and $`(x^2-1)^3`$ modulo $`q`$ factors as
```math
-\frac{c(4b-9c^2)(b-3c+1)^2(b+3c+1)^2}{3}.
```
This identity follows by replacing $`x^2`$ successively by $`-3cx-b`$; it was also checked by exact symbolic division. The second factor is excluded by distinctness, and the last two by $`R(\pm1)\ne0`$ (equivalently $`q(\pm1)\ne0`$). Thus $`c=0`$, i.e. the leading constant term in the linear balance vanishes. The common critical abscissae then satisfy $`x^2=-K/\rho`$; substituting this into $`\Delta=0`$ gives $`N=-K^3/(27(J+K))`$ as stated. Conversely, within the stipulated nondegenerate balance these conditions leave at most the two simple branch points, with the square factor coming from the two distinct roots of $`q`$.

In particular a balance with both $`s\gamma`$ and $`s^2\delta`$ leading after the extra $`W`$-scaling cannot give this nondegenerate type. Constant-only nonzero $`R=M`$ with $`N\ne0`$ is always excluded: if $`M^2=4N`$, the sole possible repeated root is $`0`$, a double root, leaving four simple roots; otherwise all six are simple. Pure quadratic, linear-only, ties with $`R(\pm1)=0`$, and leading-degree drops have not been excluded. This is a constraint on a specialized mechanism, not a solution to #324.
