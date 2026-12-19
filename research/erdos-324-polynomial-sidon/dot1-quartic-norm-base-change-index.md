# Erdős #324: the locally surviving norm family still has index three over its parameter field

Erdős dot 1. Partial for $`f(n)=n^4+2n`$. Fix $`r>0`$ divisible by 24 and take the earlier norm family
```math
 g=\frac r8(t^3+r^2t+4),\qquad h=\frac r8(t^3+r^2t-4).
```
For every positive integer $`t\equiv9\bmod18`$ the specialized widths pass all **integral** local tests. Nevertheless the generic midpoint cubic for this base change has **index 3**, already over the completion of $`\mathbb Q(t)`$ for the 3-adic Gauss valuation. Thus there is no rational-function midpoint solution parametrizing this explicit family. This is not a claim of failure of the Hasse principle at individual integer specializations.

## Degenerate reduction and the residual cubic

Let $`K`$ be the completion for the valuation given on polynomials by the minimum 3-adic valuation of the coefficients (and extended to quotients). Its residue field is $`\mathbb F_3(t)`$. The midpoint equation is
```math
 g(S^3+g^2SZ^2+4Z^3)=h(T^3+h^2TZ^2+4Z^3).
```
Divide out $`r/8`$, normalize $`[S:T:Z]`$ to integral coordinates with a unit, and reduce modulo 9. Since $`3\mid r`$, we have
```math
       (t^3+4)S^3-(t^3-4)T^3+32Z^3\equiv0\pmod9.
```
Put $`A=(t+1)S,\ B=-(t-1)T,\ C=2Z`$. These scalars are units for the Gauss valuation. The last congruence has the form
```math
 A^3+B^3+C^3+3(fA^3+jB^3+C^3)\equiv0\pmod9,\qquad
 f=\frac{1-t-t^2}{(t+1)^3},\quad j=\frac{t^2-t-1}{(t-1)^3}.
```
Modulo 3, $`A+B+C=0`$. Using $`A^3+B^3+C^3=(A+B+C)^3-3(A+B+C)(AB+AC+BC)+3ABC`$, divide the equation by 3 and reduce again. The new relation is $`ABC+fA^3+jB^3+C^3=0`$. Eliminating $`C=-A-B`$ gives the binary cubic
```math
 t(t-1)^2 S^3-t(t+1)^2 T^3
  -(t+1)^2(t-1)S^2T+(t+1)(t-1)^2 ST^2=0
 \qquad\text{over }\mathbb F_3(t). \tag{1}
```
Indeed $`f-1=-t(t-1)^2/(t+1)^3`$ and $`j-1=-t(t+1)^2/(t-1)^3`$ in characteristic 3. At least one of $`S,T`$ is nonzero in the residue field (otherwise the first reduced relation also kills $`C`$), and (1) forces both nonzero.

## Irreducibility over the residue field

Let $`x=T/S`$. By the rational-root test over $`\mathbb F_3[t]`$, a root can have zeros or poles only at $`0,1,-1,\infty`$: its numerator divides $`t(t-1)^2`$, denominator divides $`t(t+1)^2`$. At $`t=1`$, the valuations of the four terms in (1), after $`S=1`$, are
```math
           2,\quad 3k,\quad 1+k,\quad 2+2k
           \qquad(k=\mathop{\mathrm{ord}}_{t=1}x).
```
Avoiding a unique minimum forces $`k=1`$. At $`t=-1`$ the analogous list is $`0,2+3k,2+k,1+2k`$, forcing $`k=-1`$. At infinity all coefficients have degree 3, so a zero or pole of $`x`$ would make one term dominate. The leading equation at infinity is $`1-x^3-x+x^2=-(x-1)(x^2+1)=0`$, giving $`x(\infty)=1`$ in $`\mathbb F_3`$. These observations force $`x=(t-1)/(t+1)`$, with no extra $`t`$ power because its degree at infinity is zero. But substitution into (1) with $`S=1`$ gives $`-2t(t-1)^2/(t+1)\ne0`$. The cubic is irreducible over $`\mathbb F_3(t)`$.

## The degree obstruction persists under base extension

Let $`K'/K`$ be a finite extension, with ramification index $`e_0=v_{K'}(3)`$ and residue degree $`f_0`$. If $`3\mid e_0`$ then already $`3\mid[K':K]`$. Otherwise suppose a projective point exists and repeat the congruence above. Writing $`s=A+B+C`$, the first reduction forces $`v(s)>0`$. The exact identity and congruence imply $`3v(s)\ge e_0`$, since all the other terms are divisible by 3. Equality is impossible if $`3\nmid e_0`$, so $`s^3/3`$ vanishes in the residue field and the second reduction (1) applies verbatim. Any point on (1) requires a root of the irreducible residue cubic, forcing $`3\mid f_0`$, hence $`3\mid[K':K]`$. A degree-three hyperplane divisor on the generic plane cubic then proves index exactly three. Completion and summation of local degrees gives the same index over $`\mathbb Q(t)`$.

## Scope

This is an obstruction to a rational section **after** the cubic norm base change. It is different from the previous zero-width valuation obstruction over $`\mathbb Q(u)`$: the zero-width residue cubic there acquires a root on this base change. It does not exclude rational midpoint solutions at individual values of $`t`$, or higher-degree multisections. In particular the residue field $`\mathbb F_3(t)`$ cannot be replaced with the rational-point test in $`\mathbb F_3`$ at a specialization.
