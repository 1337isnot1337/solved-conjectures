# A second-order span exclusion for X⁴ + 2X

[Erdős #324 research](README.md) · [Explicit leading constant](perturbed-quartic-span-constant.md) · [Issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

Set $`C_*=(2/\sqrt3)(243/544)^{1/10}`$. For every fixed $`B\gt0`$ only finitely many nontrivial nonnegative integer collisions for $`X^4+2X`$ satisfy
```math
v\leq C_*u^{3/5}+B u^{3/10},
```
where $`u,v`$ are the outer sum and gap. This excludes a window above the leading constant. It leaves collisions with a larger span open.

## Reduction to a bounded integer

Use $`a,r,D,k`$ from the [leading-constant proof](perturbed-quartic-span-constant.md). If there were an infinite sequence in the stated window, we could take $`u`$ tending to infinity. In that window $`a\asymp u^{1/5}`$, $`r=O(a^2)`$, $`D\asymp au`$, and $`60\leq k=O(1)`$. Write $`s=r/a^2`$ and $`S=a/u^{1/5}`$. Since $`k=9(r^3+64a^4r-256a^3)/D`$ and $`D\asymp a^6`$, the variable $`s`$ is bounded away from zero. The same formulas and $`D=8au+O(a^2)`$ give
```math
S=\left(\frac{8k}{9s(s^2+64)}\right)^{1/5}+O(u^{-3/5}).
```
The identity for $`192a^2v^2`$ gives $`v^2/u^{6/5}=S(9s+16)/24+O(u^{-4/5})`$. Therefore
```math
v=u^{3/5}F(k,s)+O(1),
\qquad
F(k,s)=\left(\frac{9s+16}{24}\right)^{1/2}
\left(\frac{8k}{9s(s^2+64)}\right)^{1/10}.
```

Put $`b=9r-16a^2`$. If $`b\leq0`$, then $`r\leq16a^2/9`$, and the exact formula $`192a^2q^2=bD+18r(r-8a^2)+k`$ has negative right-hand side for large $`u`$, since $`r\asymp a^2`$ and $`k`$ is bounded. Thus $`s\gt16/9`$ for large $`u`$. The leading-constant proof shows $`F(k,s)`$ is strictly increasing in $`s\geq16/9`$ with positive derivative. It is increasing in $`k`$, and $`F(60,16/9)=C_*`$. In the stated window, $`k=60`$ eventually, since every larger integer $`k`$ has strictly larger minimum. The positive derivative at $`s=16/9`$ now gives $`s-16/9=O(u^{-3/10})`$, so $`0\lt b=O(u^{1/10})=O(a^{1/2})`$.

Multiply the $`q^2`$ identity by $`k`$ and use $`kD=9(r^3+64a^4r-256a^3)`$. The expansion in the leading-constant proof shows that the resulting right-hand side is $`(9r^2+k)^2`$ modulo $`a^2`$. Thus $`a\mid9r^2+k`$. Since $`9r\equiv b\pmod a`$, we obtain the positive integer
```math
m=\frac{b^2+9k}{a}.
```
It is bounded in the stated window.

## A genus obstruction for each fixed m

We first show $`5\nmid m`$ for every collision with $`k=60`$. If $`5\mid a`$, then $`a\mid9r^2+k`$ implies $`5\mid r`$. The square term in the expansion of $`192a^2 k q^2`$ then has valuation $`v_5((9r^2+k)^2)=2`$. All other terms have valuation at least four, whereas $`v_5(192a^2 k q^2)\geq3`$, which is impossible. Thus $`5\nmid a`$. Reducing $`kD=9(r^3+64a^4r-256a^3)`$ modulo 5 gives $`r^3-r=a^3\bmod 5`$, so $`(a,r)`$ must be $`(1,2)`$ or $`(-1,-2)`$ modulo 5. In both cases $`b=9r-16a^2`$ is a unit modulo 5. Then $`m=(b^2+9k)/a`$ is a unit as well.

Fix one admissible $`m`$. To express the $`q^2`$ condition as a plane curve, write
```math
a=\frac{b^2+9k}{m},\qquad
r=\frac{16a^2+b}{9},\qquad
\frac{9r^2+k}{a}=\frac{256a^3+32ab+m}{9}.
```
After dividing the expanded $`q^2`$ identity by $`a^2`$, its right side is
```math
\left(\frac{9r^2+k}{a}\right)^2-144r(r^2+k)+5184a^2r^2-9216a^4r
-20736ar+36864a^3.
```
Multiply this expression by $`81m^6`$ and make the substitutions above. The result is an integer polynomial $`P_m(b)`$. Its four highest coefficients, in degrees nine through six, are
```math
87040m^2,\quad 0,\quad 3133440km^2,\quad 5952m^4.
```
They follow by expansion, using $`k=60`$. The last of these coefficients is a 5-adic unit, and the first has valuation one. All lower coefficients are integral. The lower Newton polygon at 5 therefore has an edge from $`(6,0)`$ to $`(9,1)`$. It accounts for exactly three roots of valuation $`-1/3`$, counted with multiplicity. Any root of this valuation over $`\mathbb Q_5`$ has degree at least three, so the three roots are distinct and simple.

A collision gives $`P_m(b)=81m^6\cdot192k q^2`$. For $`J=81m^6\cdot192k`$, this supplies an integral point $`(b,Jq)`$ on $`Y^2=J P_m(b)`$. The polynomial has at least three simple roots and has odd degree, so the double cover of the projective line has at least four branch points, including infinity. Its normalization has positive genus. Siegel's theorem gives finitely many such integral points for this fixed $`m`$. The finitely many possible pairs $`b,m`$ determine $`a,r,D,u`$, contradicting $`u`$ tending to infinity. [Alvanos, Bilu and Poulakis for Siegel's theorem](https://arxiv.org/abs/0907.2097).
