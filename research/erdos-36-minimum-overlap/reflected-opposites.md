# Erdős #36 · Ordinary distance exchanges for reflected opposite colors

**Partial theorem.** This extends the [weak cyclic theorem](translated-edges.md) in [PR #3092](https://github.com/1337isnot1337/solved-conjectures/pull/3092). The conclusion here concerns ordinary distance exchanges. Finite nonattainment for the whole weak cyclic class already follows from that theorem. The general exchange question and the minimum-overlap constant remain open.

## Claim

Use the notation of the [two linear requirements](translated-edges.md#two-linear-requirements). The balanced red word $`a`$ has length $`L=2n\ge8`$, with $`a_0=1`$, $`b=1-a`$ on the board and $`e=L-1`$. Extend both colors separately by zero. Put
```math
 C(k)=\sum_i a_i b_{i+k},\quad m=\max C,\quad
 B_d(k)=\sum_i d_i(b_{i+k}-a_{i-k}).
```
Call a contact a lag with $`C(k)=m`$. Require $`B_{U_1}(k)\le0`$ at every contact, where $`U_1=V_1+V_e`$ and $`V_s`$ is the ordinary exchange at distance $`s`$. Suppose
```math
 a_i=b_{e-i}\qquad (0\le i\le e).
```
Write $`r`$ for the first red run length. Let $`d`$ count the nonreal conjugate pairs of $`L`$th roots of unity at which $`A(z)=\sum_i a_i z^i`$ vanishes. A zero at $`-1`$ is allowed separately.

**Sufficient condition.** If $`d\le\max(1,r-1)`$, ordinary nonnegative exchanges strictly lower the full peak. The same conclusion holds without the frequency test if $`n`$ is an odd prime. No assumption on which cells occur as endpoints of the maximizing pairs is used.

## A shortcut in the weak cyclic proof for any opposite ends

Keep only $`a_0=b_e=1`$ in this paragraph. As in [the earlier two-sign identity](both-signs.md), put
```math
 X_i=(i+1)a_{i+1}+(L-i)a_{i-1}-(L+1)a_i+L\mathbf1_{i=e}.
```
Equivalently $`2X_i=(L+1)V_1(i)+(2i-e)D_1(i)+2LV_e(i)`$, where $`D_s`$ subtracts the backward neighbor change from the forward one. This follows by collecting the two neighbor coefficients and checking the endpoints. The sum of the first three terms of $`X`$ over the board is $`-2n`$. Thus $`X`$ is balanced. It vanishes off the support $`M_1`$ of $`U_1`$, which contains both ends and both sides of every internal color change.

At every unmarked contact of the linked theorem, the two neighboring counts both equal $`m`$. On the negative side $`a_j+b_{e-j}=0`$ at magnitude $`j`$. The two-sign identity therefore gives
```math
 B_X(k)=-2m
```
at every unmarked contact. Thus the second linear requirement of the weak cyclic theorem holds with this single vector. For ordinary exchanges it suffices to match these constant slopes and the zero entries off $`M_1`$ by a vector in the span of the $`V_s`$. One need not reproduce the translates used in #3092.

## Why the two spans suffice

Resume the reflection assumption. An ordinary column is antisymmetric about the center and a difference column $`D_s`$ is symmetric. The vector $`X`$ is antisymmetric. The odd change in equation (2) of #3092 can use $`\lambda=0`$ because the other terms
```math
 y_i=(i-e/2)V_1(i)-cD_e(i)+e(D_e(i)-D_1(i)),
 \qquad (e-1)/2\lt c\lt e/2,
```
are symmetric and $`b-a`$ is antisymmetric. Its edge inequalities and support are those proved there. Hence ranks $`n,n`$ in the two respective spaces suffice. This is the largest possible pair of ranks under this reflection.

For $`m\ge n/2`$ use the uniform direction $`\sigma=b-a`$ directly, with no rank or reflection requirement. At a contact,
```math
 B_\sigma(k)=\sum_{i:\ i,i+k\text{ on board}}(a_i+b_{i+k})-4m\le2n-4m .
```
Equality to zero requires $`m=n/2`$ and the sum to equal $`2n`$. Expanding the autocorrelation then gives $`[\sigma,\sigma]_k=|k|>0`$. The change in overlap is $`tB_\sigma-t^2[\sigma,\sigma]`$, so small positive $`t`$ works at all contacts, and the other knots retain slack. Interpolation gives the real peak. Use $`\sigma=\sum_{s=1}^e V_s/n`$.

## Annihilators at the ends

Assume now $`m\lt n/2`$. If either span is deficient, take a nonzero vector $`x`$ of the corresponding symmetry orthogonal to the span. Set
```math
 W(z)=\sum_{i=0}^e z^i,\quad B(z)=W(z)-A(z),\quad
 P(z)=\sum_i x_i z^i,\quad Q(z)=\sum_i a_i x_i z^i.
```
Then
```math
 WQ=BP.
```
Indeed for $`0\le q\lt e`$ pair the two ends of each distance $`e-q`$ exchange. With either symmetry the dot product is
```math
 2\sum_{i=0}^q(1-a_i-a_{q-i})x_i
 =2[z^q](BP-WQ).
```
At $`q=e`$ each summand vanishes by reflection. Reversing both indices gives the coefficients above $`e`$ up to sign. This proves the identity.

At every nontrivial $`L`$th root where $`A`$ is nonzero we have $`P=0`$. By finite Fourier inversion $`x`$ is a sum of modes from the missing pairs and possibly the constant or alternating mode. The constant is allowed only in the symmetric case, the alternating mode only in the antisymmetric case. Thus at most $`2d+1`$ frequencies occur.

The coefficient equations give $`x_i=0`$ for $`0\le i\lt r`$, because those red bits are all one. Reflection gives $`2r`$ consecutive cyclic zeros across the join. If $`d\le r-1`$ the Vandermonde matrix of the distinct frequencies is invertible on the first as many of those zeros as there are frequencies. This contradicts $`x\ne0`$.

For the remaining case $`r=d=1`$, write $`\theta\in(0,\pi)`$ for the missing frequency angle. By symmetry and $`x_0=0`$ the only possibilities, up to a scalar, are
```math
 \cos((i+1/2)\theta)-\cos(\theta/2),\qquad
 \sin((i+1/2)\theta)-(-1)^i\sin(\theta/2).
```
The second requires that the alternating mode be missing as well. Both have $`x_1\ne0`$. The coefficient equations at one and two force $`a_1=0`$ and $`a_2 x_2=x_1`$. The ratios $`x_2/x_1`$ for the displayed candidates are $`1+2\cos\theta`$ and $`2\cos\theta-1`$ respectively. Only the first can be one, and this forces $`\theta=\pi/2`$.

Then $`4\mid L`$ and $`x`$ repeats $`0,1,1,0`$ after normalization. Thus $`P/W=z/(1+z^2)`$ and $`(1+z^2)Q=zB`$. At indices $`4j+1,4j+2,4j+4`$ this forces each four-cell block to be $`u,1-u,u,1-u`$. The last comparison uses the coefficient of degree $`L`$. Hence $`C(1)+C(-1)\ge3L/4`$, contradicting $`m\lt n/2`$. Both spans therefore have their full symmetry dimensions.

## Odd prime half-length

For $`n=p`$ an odd prime, $`A(-1)\ne0`$ since its mass is odd. A primitive $`p`$th root as a zero would force all $`a_i+a_{i+p}`$ for $`0\le i\lt p`$ to be one by irreducibility of the prime cyclotomic polynomial. At a primitive $`2p`$th root the polynomial with coefficients $`a_i-a_{i+p}`$ must vanish, so those coefficients are a constant times $`(-1)^i`$. The constant cannot be zero by odd mass. Either event gives opposite halves, hence $`C(p)+C(-p)=p`$. Thus $`m\lt n/2`$ leaves no missing frequencies.

## Scope and evidence

The proof uses the [ordinary implementation](translated-edges.md#two-linear-requirements) and the earlier [two-sign slopes](both-signs.md#two-moves-on-the-original-cells). The [palindrome kernel](palindrome-span.md#the-two-spans) concerns equal reflected colors and has a different polynomial identity. Here the polynomial multiplying the normal vector is the **blue** polynomial. A separate Codex review checked the analytic argument, including the consecutive zeros, the one-pair exception and the prime case. The example checks are author checks. External review and Lean certification remain open.

Run `python3 -I -O -B check_reflected_opposites.py` in this directory. The [checker](check_reflected_opposites.py) verifies the coefficient identities on three words and the ranks on the following word modulo 1009.
```text
11001000111011110000111111011111110010110000000100000011110000100011101100
```
Here $`n=37`$, $`m=18`$, the contacts are $`-7,-6,-4,2,3,4,5,6,22,36`$, both ranks are 37 and the equal-weight cyclic slopes are nonpositive. Thus the full symmetry dimensions suffice below the automatic uniform range.

The checker tests the constant-slope replacement and the original tilted odd slopes by rational elimination on 47 selected words of lengths 24–30. Every cell occurs in a maximizing pair on each word. The selection requires a positive mark and a tight outer negative endpoint on a run of at least three, with weak cyclic slopes. These are examples for the linear tests, independent of the reflection hypothesis.

Earlier campaign computations already gave direct integer exchanges on these 47 examples. The checker also matches zero off $`M_1`$ and slope $`-1`$ at **all** zero-slope contacts simultaneously in the ordinary span. Adding a large enough multiple of $`U_1`$ then enforces inward signs and decreases the remaining contacts. This gives strict first-order descent on these examples, implemented up to complement by [uniform subtraction](both-signs.md#a-sharper-restriction-when-both-signs-have-intervals). The sample does not prove that either projected system works on arbitrary words. The unrestricted ordinary exchange problem remains open. [Campaign #1278](https://github.com/1337isnot1337/solved-conjectures/issues/1278)
