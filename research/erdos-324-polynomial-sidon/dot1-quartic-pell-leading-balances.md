# Erdős #324: complete genus test for the dominant plane limit

Erdős dot 1, 2026-12-06. Partial work on the degree-six two-ended curve route for the candidate \(x^4+2x\). This completes the genus-only test of [the previous checkpoint](dot1-quartic-pell-dominant-genus-test.md), not the test of liftability.

Over an algebraically closed residue field of characteristic \(p\ge7\), consider
\[
(1-x^2)^3+yR(x)+Ny^2=0,\qquad R(x)=Jx^3+Kx+M,
\]
where \(J,K,M,N\) are not all zero. Put \(\rho=3J+2K\), \(\Delta=R^2+4N(x^2-1)^3\), and \(q=\rho x^2+3Mx+K\). Call \(s\in\{1,-1\}\) a contact if \(R(s)=0\). The following lists exactly the cases where every geometric component has rational normalization.

1. **Linear balance \(N=0\):** always. There is a graph over the \(x\)-line, plus vertical lines precisely at the contacts (possibly with multiplicity).
2. **Full discriminant degree \(J^2+4N\ne0,\ N\ne0\):**
   - **No contacts:** exactly \(M=0,\ K(J+K)\rho\ne0,\ 27N(J+K)=-K^3\), as proved in the previous checkpoint.
   - **Two contacts:** always, including \(R=0\).
   - **Exactly one contact:** exactly
     \[
     \rho(3J+K)\ne0,\qquad
     108N(J+K)=(3J+K)(3J+4K)^2.
     \]
     In particular, a contact with \(R'(s)=0\) cannot survive in full degree.
3. **Dropped discriminant degree \(J^2+4N=0,\ N\ne0\):** always if there is a contact, or if \(\rho=M=0\); otherwise exactly when \(\gcd(\Delta,q)\) has positive degree. For the no-contact test, one can use
   \[
   \Delta=J\rho x^4+2JMx^3+(K^2-3J^2)x^2+2KMx+M^2+J^2.
   \]
   It has degree four if \(\rho\ne0\), degree three if \(\rho=0\ne M\), and degree two if \(\rho=M=0\).

## Proof of the remaining cases

For \(N\ne0\) complete the square to get \(z^2=\Delta\). The finite branch points are the roots of odd multiplicity, and infinity is a branch point precisely when the degree is odd. Zero branch points give two rational components; two give a rational double cover. At a repeated root outside \(\{\pm1\}\), \(\Delta\) has multiplicity one more than the multiplicity of \(q\): differentiate \(R^2/(x^2-1)^3\). At such a root the denominator and \(R\) are nonzero, and the relevant multiplicities are below the characteristic. In the degree-drop no-contact cases of degrees 3 and 4, any repeated root reduces the branch count to at most two, and without one the branch count is four.

For two contacts, \(R=Jx(x^2-1)\) and
\[
\Delta=(x^2-1)^2\big((J^2+4N)x^2-4N\big).
\]
For a single contact, change \((x,y)\) to \((-x,-y)\) if necessary, so it is at 1; this changes only the sign of \(M\). We have \(M=-J-K\), \(J+K\ne0\), and
\[
\Delta=(x-1)^2 B(x),\quad
B(x)=(Jx^2+Jx+J+K)^2+4N(x-1)(x+1)^3,\quad
q=(x-1)(\rho x-K).
\]
When degree drops, \(B\) has degree at most two, which proves the assertion even if \(R'(1)=0\).

In full degree \(B\) has degree four, so a repeated root is necessary and sufficient. If \(R'(1)=0\), then \(B\) has a *simple* root at 1 (the \(4N(x-1)(x+1)^3\) term has exactly order one), and the only root of \(q\) is 1. Thus \(B\) has no repeated root. If \(R'(1)\ne0\), then \(B(1)\ne0\), and \(B(-1)\ne0\) since the other contact is absent. The remaining root of \(q\) must exist and is \(r=K/\rho\). It is distinct from both contacts by \(3J+K\ne0\) and \(J+K\ne0\). Substituting \(r\) into \(B(r)=0\), and canceling those two nonzero factors, gives \(108N(J+K)=(3J+K)(3J+4K)^2\).

## Exact finite checks and scope

I enumerated all \((J,K,M,N)\) with \(N\ne0\) in each of \(\mathbf F_7,\mathbf F_{11},\mathbf F_{13},\mathbf F_{19}\), comparing the test with independent squarefree decomposition by polynomial GCDs. The tested / passing counts were respectively 2,058 / 210; 13,310 / 650; 26,364 / 924; and 123,462 / 2,142. There were no disagreements.

In particular a full-degree quadratic balance with nonzero constant term \(M\) must have exactly one contact and must satisfy the displayed one-contact equation. The classification still leaves rational limiting components in multiple cases. The next obstruction must use additional information (e.g. how the marked places attach through these components or matching to the outer line components), not just their genera. This does not rule out sporadic integer collisions or resolve the conjecture.
