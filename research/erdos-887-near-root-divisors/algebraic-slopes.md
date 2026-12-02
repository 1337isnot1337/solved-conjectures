# Exclusion near fixed algebraic slopes

**Unconditional.** Let $H$ be a set of six positive integer offsets. Fix a real algebraic number $\lambda\in[-1,0]$, a constant $D>0$, and an exponent $\theta\lt 3/4$. Among the integer solutions of $z_h^2=h^2+Ah+B$ with $A>0$ and positive reconstructed $n$, only finitely many satisfy $|B-\lambda A|\le D A^\theta$. If all six $h+\lambda$ are positive, the same holds for $\theta\lt 4/5$.

In particular, fix $C>0$ and $0\lt\epsilon\lt3/16$. All sufficiently large integers with six divisors in the Erdős–Rosenfeld window have each of the six corresponding factor differences larger than $n^{3/16-\epsilon}$. The smallest of the six upper divisors is therefore farther than $\tfrac12 n^{3/16-\epsilon}$ from $\sqrt n$.

## Taylor approximation and the Subspace Theorem

Work with the subset of $m$ offsets such that $u_h=h+\lambda>0$. There are at least five, since the only possible exception is $h=1$ and $\lambda=-1$. Set $r=m-1$ and suppose $\theta\lt 1-1/r$. Let $s$ be a real number satisfying
```math
1/r\lt s\lt\min(1/(r-1),1-\theta).
```
The variable $\delta=(B-\lambda A)/A$ is $O(A^{-s})$. Use the nonnegative square roots throughout. For all sufficiently large $A$, the $m$ chosen coordinates satisfy
```math
z_h=\sqrt A\sqrt{u_h+\delta+h^2/A}
=\sqrt A\sum_{j=0}^{r-1}\binom{1/2}{j}u_h^{1/2-j}\delta^j
+O(A^{-1/2}).
```
Indeed replacing $h^2/A$ by zero costs $O(A^{-1/2})$ after multiplication by $\sqrt A$, since the square-root arguments stay uniformly positive. The Taylor remainder from $\delta$ is $O(A^{1/2-rs})=O(A^{-1/2})$. Constants can depend on the fixed offsets and on $\lambda,D,\theta$.

For $j=0,\ldots,r$ let $v_j=(u_h^{1/2-j})_h$. These vectors form a basis: dividing each row by $u_h^{1/2}$ gives a Vandermonde matrix in the distinct numbers $1/u_h$. Let $L_0,\ldots,L_r$ be the dual linear forms. Their coefficients are real algebraic. For $j\lt r$, the estimate above yields $L_j(z)=O(A^{1/2-js})$ because $js\lt1$. The remaining form $L_r$ annihilates the displayed Taylor terms, so $L_r(z)=O(A^{-1/2})$. Consequently
```math
\prod_{j=0}^r |L_j(z)|
=O\bigl(A^{(r-1)(1-rs)/2}\bigr).
```
The exponent is strictly negative and the integer vector $z$ has height comparable to $\sqrt A$. The [Schmidt Subspace Theorem](https://annals.math.princeton.edu/1972/96-3/p06) puts all such vectors, aside from finitely many at bounded height, in finitely many proper rational linear subspaces. Changing finitely many signs of the roots does not affect the desired finiteness.

Each of these linear subspaces is contained in a hyperplane cut out by a nonzero rational linear form in the chosen $z_h$. Such a linear form cannot vanish identically on the six-offset surface. Its coordinate sign changes are automorphisms and each coordinate is a nonzero function, so any proposed identity would force all coefficients to vanish. Each hyperplane section is thus a finite union of algebraic curves and points. The [curve obstruction](six-offset-curves.md) proves finiteness of the integral points with positive reconstructed $n$ on this union. A bounded choice of $z$ also gives bounded $A,B$ by the difference of the equations for any two distinct active offsets.

## The smallest factor difference

In the [divisor reduction](README.md) we have $B\ge-A$ and $A\asymp\sqrt n$. A factor difference smaller than $n^{3/16-\epsilon}$ can occur only at $h=1$ for large $n$, because any $h\ge2$ gives $z_h^2\ge A+h^2$. At $h=1$ such a small difference implies $B+A=z_1^2-1=O(A^{3/4-4\epsilon})$. This is excluded by the theorem for $\lambda=-1$, after allowing the finite number of six-element offset sets for fixed $C$. The upper divisor satisfies $d-\sqrt n\ge (d-e)/2$, as its complementary divisor is closer to $\sqrt n$.

This leaves sequences whose slopes vary outside the permitted shrinking neighborhoods of every fixed algebraic slope. The approximation argument provides only finitely many exceptional hyperplanes for each *fixed* slope. Compactness of the slope interval alone does not give a fixed algebraic center with the required approximation rate.
