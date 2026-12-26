# Binary growth for curve hits in a rational strip of exponents

Fix $`C,\kappa>0`$, a nonzero integer Laurent polynomial $`F(U,V)`$, a primitive integer pair $`(r,s)`$ and a constant $`L\ge0`$. Let $`n=\lceil C\ln p\rceil`$ and let $`x\in\mathbb F_p^\times`$ have order at least $`\kappa n`$. Write $`E`$ for minus the logarithm of the largest atom of $`\sum_{i=0}^{n-1}\xi_i x^i`$ with independent fair bits. Suppose positive exponents $`a,b`$ give a genuine hit, meaning
```math
 F(x^a,x^b)=0\bmod p,\qquad F(T^a,T^b)\not\equiv0\quad\text{over }\mathbb Q.
```
Put $`h=\gcd(a,b)`$ and $`K=\max(a,b)`$. If $`|ra-sb|\le Lh`$, then at every sufficiently large prime
```math
                   E\gg_{C,\kappa,F,r,s,L} n\min\{1,n/K\}.             \tag{1}
```
In particular every such hit with $`K=O(n)`$ gives exponentially many ordinary binary sums, since their number is at least $`e^E`$. The curve may be reducible or reciprocal. For example, take $`V=(2U+1)/(U+2)`$ and $`(a,b)=(hj,h(j+1))`$. The specialization of $`(U+2)V-(2U+1)`$ is a nonzero four-term polynomial for every $`h,j\ge1`$. When $`j=1`$ it has the nontorsion factor $`T^{2h}+3T^h+1`$. The condition on the formal specialization matters: $`F=V-U`$ at $`a=b`$ vanishes for every multiplier.

## From the strip to a fixed curve section

Choose integers $`c,d`$ making the matrix $`M`$ with rows $`(r,-s)`$ and $`(c,d)`$ unimodular. Write
```math
    (\ell,m)^{\mathsf T}=M(a/h,b/h)^{\mathsf T},\qquad
                |\ell|\le L,\qquad \gcd(\ell,m)=1 .
```
The matrix inverse makes the original coordinates integer combinations of $`\ell,m`$. If $`m\ne0`$, let $`\epsilon=\mathrm{sign}(m)`$ and define a Laurent polynomial $`G_{\ell,\epsilon}(X,Y)`$ by substituting $`X^{\ell u}Y^{\epsilon v}`$ into $`F`$ for the variable corresponding to each row $`(u,v)`$ of $`M^{-1}`$. Then
```math
                F(T^a,T^b)=G_{\ell,\epsilon}(T^h,T^{h|m|}).
```
Only finitely many $`G_{\ell,\epsilon}`$ occur. Genuineness ensures that both the chosen polynomial and its indicated section are nonzero, including when $`\ell=0`$. If $`m=0`$, then $`|\ell|=1`$. Make the same substitution with $`Y=1`$ to obtain a univariate Laurent polynomial evaluated at $`T^h`$. Regard it as independent of the second variable. A monomial section has no nonzero roots in characteristic zero.

The fixed-curve section theorem gives a constant $`\eta>0`$ such that every nonzero nontorsion root of every genuine section in this finite list has logarithmic Mahler measure at least $`\eta`$. Its uniformity over the outer power $`h`$ is essential here. [Factor gap for fixed-curve sections, including arbitrary power substitutions](a-factorwise-mahler-gap-for-every-fixed-curve-section.md).

Set $`u=E/n`$. If $`u`$ is sufficiently small, the observed-atom lift supplies a nontorsion algebraic unit $`\alpha`$ marked by $`x`$, of degree $`d_\alpha\ll_C un/\ln(2+1/u)`$ and logarithmic Mahler measure $`H\ll_C u`$. The torsion branch already gives $`E\gg_{C,\kappa}n`$. Choose the smallness threshold so $`H<\eta`$. The algebraic value $`F(\alpha^a,\alpha^b)`$ is nonzero by the fixed-curve theorem. Shift the Laurent specialization by a monomial to make an ordinary polynomial. Its degree is at most $`A_F K`$ for a constant $`A_F`$, and its coefficient one-norm is at most $`\|F\|_1`$. The absolute norm of its value at $`\alpha`$ is a nonzero multiple of $`p`$, hence
```math
                    \ln p\le d_\alpha\ln\max(2,\|F\|_1)+A_F KH .
```
The first term is at most $`(\ln p)/2`$ after lowering the fixed threshold for $`u`$. Substituting the upper bound for $`H`$ proves (1). [Observed-atom lift and norm bound](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom).

## Exponents up to a power of the prime

Fix $`0<\tau<1/2`$. On every dyad $`X<p\le2X`$, all eligible genuine strip hits with $`K\le X^\tau`$ satisfy $`E>\delta n`$ outside at most
```math
    X^{2\tau+\gamma_C(\delta)+o(1)}\quad\text{primes},\qquad
             \gamma_C(\delta)\ll_C\delta^2/\ln(2+1/\delta),             \tag{2}
```
for every sufficiently small fixed $`\delta>0`$. It can be chosen to make the displayed exponent strictly below one. The prime set works simultaneously for every mark and exponent pair in the stated range, and for any fixed finite list of curves and strips.

Indeed, at $`E\le\delta n`$ the dyadic catalogue for the observed-atom lift contains at most $`X^{\gamma_C(\delta)+o(1)}`$ candidate minimal polynomials. Fix a root of each. It suffices to charge one nonzero norm per candidate and genuine exponent pair, since the measure gap excludes native zeros. With $`T=\lfloor X^\tau\rfloor`$, one has $`h\le T`$ and $`|m|\ll_M T/h`$. For each $`h,\ell,m`$ the exponents are determined. Thus there are only $`O_{M,L}(T\ln(2T))`$ pairs, including the central line. Each log norm is $`O_{C,F}(\ln X+T)`$ and each prime divisor on the dyad costs at least $`\ln X`$. Summing proves (2). For unrestricted pairs the same count has $`O(T^2)`$ exponent choices and gives the shorter horizon $`\tau<1/3`$ when the native zero can be excluded. [The catalogue estimate and the unrestricted plane-curve sieve](binary-growth-when-two-powers-hit-a-plane-curve.md#a-polynomial-horizon-outside-a-power-saving-set-of-primes).
