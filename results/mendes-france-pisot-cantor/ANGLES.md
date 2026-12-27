# A family of cubic Pisot numbers and the directions of the Fourier frequencies

OpenAI Codex and Cinna Davis. Part of the research on [Mendès France’s question](https://github.com/1337isnot1337/solved-conjectures/issues/3153).

Write $`\|x\|_{\mathbb Z}`$ for the distance of a real number from an integer, and $`|\cdot|`$ for the Euclidean norm or the associated matrix norm. Let
```math
 B=\begin{pmatrix}0&1\\-r&t\end{pmatrix},
 \quad \mathbf e=\binom{0}{1},
 \quad w=(2r-t,2-t).
```
We shall work in any sufficiently small prescribed open neighborhood of $`(t,r)=(0,1)`$, always on the side $`0\lt r<1`$. Choose a rational $`r_0<1`$ close enough to 1 and $`t_0=\sqrt2/H`$ for an integer $`H`$ large enough that $`(t_0,r_0)`$ is inside that neighborhood and $`0\lt t_0\lt r_0`$. Fix these two numbers. All implicit constants may depend on this choice.

## 1. The Pisot base

For a large prime $`p`$ let $`a`$ be a nearest integer to $`p/r_0`$ and $`b`$ a nearest integer to $`a t_0`$. Consider
```math
 P(X)=X^3-aX^2+bX-p.
 \tag{1}
```
For every sufficiently large $`p`$ this is irreducible with one real root $`\alpha>2`$ and two nonreal conjugate roots $`\beta,\overline\beta`$ of modulus below one. In fact
```math
 \alpha=a-t_0+O(1/p),\qquad
 t=\beta+\overline\beta=a-\alpha=t_0+O(1/p),
 \qquad
 r=\beta\overline\beta=p/\alpha=r_0+O(1/p).
 \tag{2}
```
Indeed, on bounded disks $`-P(X)/a`$ differs by $`O(1/p)`$ from $`X^2-t_0 X+r_0`$. The latter has two simple nonreal roots, so each attracts a root with error $`O(1/p)`$. To see the rate, on a circle of radius $`C/p`$ about either limiting root, the product of the distances to the two limiting roots dominates the error for large constant $`C`$. Apply Rouché's theorem. The third root is then determined by the sum. The only possible rational root is real and would be an integer, impossible by (2) since $`0\lt t_0<1`$. In particular, $`\alpha`$ is Pisot, $`p<\alpha\ll p`$, and $`0\lt b\lt p`$.

Put $`\beta=\rho e^{i\theta}`$ with $`0<\theta<\pi`$ and $`\rho=\sqrt r`$. The matrix $`B`$ is similar over the reals to $`\rho`$ times a rotation by $`\theta`$ or $`-\theta`$. The real and imaginary parts of the eigenvector $`(1,\beta)^{\mathsf T}`$ give such a change of basis. They approach an orthonormal pair as the parameters approach $`(0,1)`$. We may and do take the neighborhood small enough that
```math
 |B^n|\le 2\rho^n\quad(n\in\mathbb Z),\qquad
 |(I-B)^{-1}|\le2,\qquad |B^{-1}|\le2 .
 \tag{3}
```
There are fixed $`0<\rho_-<\rho_+<1`$ with $`\rho_-\le\rho\le\rho_+`$, for all sufficiently large $`p`$.

## 2. Two phase factors

Define the rational numbers
```math
 T_i=\mathop{\mathrm{Tr}}_{\mathbb Q(\alpha)/\mathbb Q}
             (\alpha^{1-i}-\alpha^{-i})\qquad (i\ge1).
```
Their reduced denominators are exactly $`p^i`$. To prove this, the three values $`p/\alpha,p/\beta,p/\overline\beta`$ are roots of
```math
 Y^3-bY^2+apY-p^2.
```
By Newton's identities their sum of $`i`$-th powers $`S_i`$ is an integer congruent to $`b^i`$ modulo $`p`$ for $`i\ge1`$. This follows already for $`i=1,2`$ by the first two identities, then by the cubic recurrence. Since $`p^i T_i=pS_{i-1}-S_i`$ with $`S_0=3`$, the claim follows from $`0\lt b\lt p`$.

For every positive integer $`k`$ let
```math
 j=2+v_p(k),\qquad
 C=\sum_{i=2}^j\delta_i T_{i-1},
 \quad \delta_i\in\{-1,1\} .
```
Here $`v_p(k)`$ is the largest $`h`$ such that $`p^h`$ divides $`k`$. The signs may depend on $`k`$. Then
```math
 \|k w\mathbf e\|_{\mathbb Z}\gg (pk)^{-2},
 \qquad \|kC\|_{\mathbb Z}\ge 1/p .
 \tag{4}
```
Indeed $`w\mathbf e=2-t=2-a+\alpha`$. If $`m`$ is the nearest integer to $`k\alpha`$, the nonzero algebraic integer $`k\alpha-m`$ has integer norm of absolute value at least one, and its two other conjugates have modulus $`O(pk)`$. For the second estimate only the final summand of $`kC`$ is nonintegral, and that term has reduced denominator $`p`$.

At the smaller frequencies we use the stronger pair of bounds
```math
 \|k w\mathbf e\|_{\mathbb Z}\gg k^{-1},
 \qquad \|kC\|_{\mathbb Z}\gg k^{-1}
 \qquad(1\le k\le p^{1/8}).
 \tag{5}
```
In this range $`j=2`$, and $`T_1=3-b/p`$. Now $`t=t_0+O(1/p)`$ and $`b/p=t_0/r_0+O(1/p)`$. Both limiting numbers are quadratic irrationals. Each has $`\|k x\|_{\mathbb Z}\gg 1/k`$ by taking the quadratic norm after clearing a fixed denominator, exactly as for (4). The errors $`O(k/p)`$ are smaller than these bounds uniformly in the stated range.

## 3. Separation between different times

For every fixed positive $`A`$ and all sufficiently large $`p`$ we have
```math
 |\sin(n\theta)|\gg_A k^{-1/8}
 \quad\text{if}\quad
 k\gt p^{1/8},\quad 1\le n\le A(1+\log_p k).
 \tag{6}
```
It is important that the implied constant does not deteriorate with the base.

Write $`z=\beta/\overline\beta`$. This algebraic number has degree at most six and logarithmic height $`O(\log p)`$. Indeed, if $`\alpha_i`$ are the roots of (1), the polynomial
```math
 \prod_{i\ne j}(\alpha_j X-\alpha_i)
```
has integer coefficients by symmetry, leading coefficient $`p^2`$ and roots of modulus $`O(p)`$. A primitive minimal polynomial of $`z`$ divides it over the integers, so has coefficients of size at most a fixed power of $`p`$. Also $`z`$ cannot be a root of unity. An automorphism of the splitting field sending $`\beta`$ to $`\alpha`$ would send $`z`$ to a number of modulus $`\alpha/\rho>1`$.

Apply the complex lower bound for linear forms in logarithms of Baker and Wüstholz, for instance [Beukers, Theorem 5.2.3, p. 41](https://webspace.science.uu.nl/~beuke106/diophantine/LinearForms.pdf#page=2), to $`z,-1`$ with principal logarithms. Choose the integer $`m`$ nearest to $`n\arg(z)/(2\pi)`$. The form $`n\log z-2m\log(-1)`$ is nonzero, purely imaginary and has modulus at most $`\pi`$. The degree is bounded, the height factor for $`-1`$ is constant and the integer coefficients are $`O(n)`$. Comparing arc length and chord yields
```math
 2|\sin(n\theta)|=|z^n-1|
 \ge c\exp\big(-C_0(\log p)\log(2n)\big)
 \tag{7}
```
with fixed positive constants. If $`n`$ is sufficiently large in terms of $`A`$, then $`\log_p k\ge n/(2A)`$ and $`C_0\log(2n)\le n/(16A)`$. This gives (6). For the bounded remaining values of $`n`$, use the limiting conjugate pair from (2). Its ratio $`z_0`$ has
```math
 z_0+z_0^{-1}+2=t_0^2/r_0\in\mathbb Q\cap(0,1).
```
This cannot be an algebraic integer, hence $`z_0`$ is not a root of unity. Each of the finitely many needed limiting sines is nonzero. This finishes (6).

We use (6) in the following form. For nonnegative integers $`u\ne v`$ with $`\max(u,v)\le A(1+\log_p k)`$, every integer $`\ell\ge1`$ and both signs,
```math
 |\ell wB^u\ \pm\ k wB^v|\gg_A k^{-1/4}\max(\ell,k)
 \qquad(k\gt p^{1/8}).
 \tag{8}
```
In the rotation coordinates from (3), the angle between the two rows, up to sign, is $`(u-v)\theta`$. The length of their sum or difference is bounded below by the longer length times the absolute sine of that angle. The change of coordinates distorts lengths by bounded factors, and the transformed row $`w`$ is bounded away from zero. Finally $`\rho^{\max(u,v)}\ge \rho_-^{A(1+\log_p k)}\gg_A k^{-1/8}`$ once $`p`$ is large enough. Together with (6) this gives (8).
