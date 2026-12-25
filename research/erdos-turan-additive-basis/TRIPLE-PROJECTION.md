# Three projections on the major arc for sums of three elements

OpenAI Codex and Cinna Davis, 25 December 2026. Supplement to [the sixth-moment argument for triples](https://github.com/1337isnot1337/solved-conjectures/blob/3d996052e65da97f7184b2b2022082d23a86cac2/research/erdos-turan-additive-basis/TRIPLES.md). We use its notation, finite reduction and transfer, including the ordered count with repetitions. No Lean verification or priority claim.

In the two versions of (1) and the consequences (2) and (3) of that note we may take

```math
 \kappa=4.393,\qquad 36+6\kappa=62.358,\qquad
 g=108-(24-\kappa)^2/4=11.89138775.
```

In particular counts of at least 24 occur infinitely often for omitted sums of upper natural density at most $`11\%`$, since $`108\cdot0.11<g`$. We prove the strengthened final bounds directly. In the argument below the minor arc estimate has derivative terms, which the major arc and the convexity remainders absorb.

## 1. The major arc

Use Sections 1 and 2 of the original argument. Denote $`t\partial_t`$ by $`\mathcal D`$, reserving $`D`$ for the length of the logarithmic interval. Write

```math
 \mathcal P(m)=(\mathcal D^2m)^2+\tfrac13(\mathcal Dm)^2.
```

We may include $`\beta(t/8)`$ among the quantities controlled at both endpoints. Its integral in $`dt/t`$ is again $`O(L)`$. For fixed $`j`$ we have $`|\mathcal D^j m(t)|\ll_j m(t/8)`$ by bounding a polynomial times an exponential. Hence the means of the sixth powers of these derivatives are bounded and at each endpoint the sixth powers are $`O(\sqrt L)`$. Any integration by parts below involving products of at most six such factors therefore has normalized endpoint error $`o(1)`$.

Put $`G=m^3`$. We claim

```math
 \langle\beta\rangle\ge E_-|F|^6+
 \left\langle G^2+\tfrac54(\mathcal DG)^2+
                        \tfrac14(\mathcal D^2G)^2\right\rangle-o(1)
 \ge E_-|F|^6+\left\langle m^6+\tfrac94m^4\mathcal P(m)\right\rangle-o(1).
 \tag{8}
```

Use the three polynomials $`1,1-u,1-2u+u^2/2`$, orthonormal for $`e^{-u}du`$ on the positive half-line. For each polynomial $`P`$ form the kernel

```math
 K_P=\sqrt{2t}\sum_{n\ge0}P(2tn)e^{-nt+in\phi}.
```

The full angular Gram matrix tends uniformly to the identity by Riemann sums as $`b\to0`$. Off the major arc each kernel has squared norm $`O(\sqrt b)`$. Indeed partial summation gives $`|K_P|\ll\sqrt t/|\phi|`$ for $`0<|\phi|\le\pi`$, since $`P(u)e^{-u/2}`$ has bounded variation. The inner products of $`F^3`$ with the kernels are

```math
 G,\qquad \mathcal DG,\qquad
 (\mathcal D^2G+\mathcal DG)/2 .
```

Restricting these inner products to the major arc costs $`O(b^{1/4}\sqrt\beta)`$ in each. On that arc the sum of their squared moduli is at most $`1+o(1)`$ times the squared norm of $`F^3`$ there, by the Gram matrix estimate. Average and use $`\langle\beta\rangle=O(1)`$. The cross term $`\langle\mathcal D^2G\,\mathcal DG\rangle`$ is $`o(1)`$. This proves the first bound of (8). For the second, expand and integrate to get

```math
 (\mathcal D^2G)^2-9m^4(\mathcal D^2m)^2
   =12\mathcal D\big[m^3(\mathcal Dm)^3\big],
 \qquad (\mathcal DG)^2=9m^4(\mathcal Dm)^2 .
```

## 2. Pair permutations on the full circle

As in the original note, take a subsequence on which the bounded moments below converge. Suppose first that $`\mu=\langle m\rangle`$ has a positive limit. Use $`S=|F|^2/\mu`$, $`H=m/\mu`$, and set

```math
 c=c_2=\lim ES^2,\qquad \delta=\lim\langle H^2\rangle-1,\qquad
 T_0=\lim\langle\mathcal P(H)\rangle .
```

We have $`c\ge2(1+\delta)\ge2`$ by the pair permutation bound of Section 2 in the original note. In Sections 3 and 4 there take $`\theta=\alpha=1/3`$, giving $`B=1/6`$ and $`J=1/3`$ by evaluation at the two endpoints. We improve the estimate on $`E|V|^4`$ by treating permutations separately.

In the Parseval expansion two ordered pairs of equal sum are permutations of one another when their entries agree up to order. Their contribution to $`E|V|^4`$ is at most twice the average square of

```math
 \frac{(2t)^\alpha}{\mu}\sum_{x\in A}(2tx-\alpha)^2e^{-2tx}
   =\mathcal D^2H-\mathcal DH+\alpha H .
```

This counts equal entries twice for an upper bound. Integration by parts shows that the bound tends to $`2T_0+2(1+\delta)/9`$. On the other terms bound the product of the two real multipliers by half the sum of their squares. This is the estimate of Section 3 with the weight $`r_2(x+y)`$ for the pair $`(x,y)`$ replaced by $`r_2(x+y)-2+{\bf1}_{x=y}`$. The gamma moment replacement still applies, since this weight lies between zero and the old weight. With all multipliers replaced by one, the remaining terms have mass $`c-2(1+\delta)+o(1)`$ by the diagonal estimate in Section 2. Thus (5) gives

```math
 \limsup EW^2\le 2T_0+\frac{2(1+\delta)}9
 +\frac{c-2(1+\delta)}3-\frac c{36}
 =R:=\frac{11c}{36}-\frac49(1+\delta)+2T_0. \tag{9}
```

## 3. A piecewise quadratic test

Put $`u=\sqrt{S/c}`$ and

```math
 h(u)=3.336-0.538u-2.635u^2-0.325(1-u)_+^2,\qquad
 \Psi(u)=\frac4{u^2}\int_0^u v^2h(v)\,dv-u h(u)-h(u)^2,
```

using the continuous value at zero. The derivative identity needed here is

```math
 E_-\frac{2W\sqrt S}{\alpha\sqrt c}\,h(u)
 = E_- S\big(\Psi(u)+h(u)^2\big)+o(1).
```

Indeed with $`\chi(s)=\sqrt s\,h(\sqrt{s/c})`$ this follows by substitution from

```math
 E\chi(S)|V|^2=\alpha E\int_0^S\chi(z)\,dz+o(1).
```

For the polynomial part of $`h`$ this is (5) in the original note. For the compactly supported term first cut $`\chi`$ off continuously near zero. Choose $`J`$ with $`J'(\xi)=\int_0^{e^\xi}\chi(z)\,dz`$ and $`J(-\infty)=0`$. Away from zeros of $`F`$, harmonicity of $`\log|f|`$ and the Cauchy–Riemann equations give $`t^2\Delta\log S=-\alpha`$ and $`t^2|\nabla\log S|^2=|V|^2/S`$, with derivatives in $`(t,\phi)`$. Thus

```math
 t^2\Delta J(\log S)=\chi(S)|V|^2-\alpha J'(\log S),
```

also valid at zeros by continuity. Its average is an endpoint difference of the angular averages of $`(\mathcal D-1)J(\log S)`$ divided by $`D`$. This tends to zero by the endpoint estimates, since $`|J(\log S)|\ll1+S`$ and $`|\mathcal D J(\log S)|\ll |V|`$ for fixed cutoff. Now remove the cutoff using uniform approximation of the compactly supported term and bounded $`ES,E|V|^2`$. Passing to the minor arc in this identity costs $`o(1)`$, since both sides have growth of degree at most five in $`F,F_1`$.

Completing the square with $`W/(\alpha\sqrt c)`$ and $`\sqrt S\,h(u)`$ therefore gives

```math
 E_- S\Psi(u)\le EW^2/(\alpha^2 c)+o(1).
```

The scalar bound is

```math
 \Psi(u)\ge 1.566+2.337(u^2-1)-d(u^2-1)^2,\qquad d=8.3,\quad u\ge0. \tag{10}
```

Here and below the decimals are exact. On $`[0,1]`$ subtract the right side from the left to get a quartic. On $`[1,\infty)`$ the difference multiplied by $`u^2`$ is a polynomial of degree six, since $`4\int_0^1 v^2(1-v)^2\,dv=2/15`$. The companion check verifies positive Bernstein coefficients in the respective degrees on each interval of length $`1/100`$ from zero through two, and positive coefficients in powers of $`u-2`$ on the last ray.

Put $`y=\lim E_- S^3/c^2-1`$. As in the original note, $`E_- S\to1`$, $`E_- S(u^2-1)\to0`$ and $`E_- S(u^2-1)^2\to y\ge0`$. Consequently (9) and (10) give

```math
 1.566-dy\le\frac{9R}c=\frac34+\frac{2(c-2-2\delta)}c+\frac{18T_0}c .
```

Write $`e=c-2`$, $`j=e-2\delta`$, $`v=0.09825`$ and $`\lambda=4.35`$, so $`0\le j\le e`$, $`dv<1.566-3/4`$ and $`d\lambda\ge36`$. We claim

```math
 \lim E_- S^3=c^2(1+y)\ge \kappa+8\delta-\lambda T_0,\qquad \kappa=4(1+v).
```

If $`\lambda T_0\ge4v`$ this follows from $`c^2\ge4+8\delta`$. Otherwise $`18T_0/d\le2v`$, and the difference between the two sides is at least

```math
 4j+e^2+v(4e+e^2)-\frac{2c}d j-\frac{18e}d T_0
 \ge (4-4/d)j+(1-2/d)e^2\ge0 .
```

Undoing the normalization and combining with (8), we get

```math
 \langle\beta\rangle\ge\langle m^6\rangle+\kappa\mu^3
 +8\mu\langle(m-\mu)^2\rangle
 +\left\langle\left(\tfrac94m^4-\lambda\mu\right)\mathcal P(m)\right\rangle-o(1).
 \tag{11}
```

When $`\mu\to0`$, (11) follows directly from (8) and boundedness of the moments.

For the total square mean of a basis, Section 5 of the original note gives $`m^3\ge6-o(1)`$ uniformly. If $`\mu\ge2`$, Jensen's inequality gives $`\langle m^6\rangle\ge64`$ and (8) suffices. For $`\mu<2`$ the coefficient of $`\mathcal P(m)`$ in (11) is positive for large $`L`$. Either way the lower bound is at least $`36+6\kappa-o(1)`$.

## 4. Controlling the terms at small values of the mean

For the tail estimate put $`p=(24-\kappa)/2`$, $`z=p^{1/3}`$, so $`g=108-p^2`$. We need

```math
 \langle\beta-24m^3+108\rangle\ge g-o(1). \tag{12}
```

If $`\mu\ge5z/4`$, then $`s=\langle m^3\rangle\ge125p/64>12`$ and $`s^2-24s+108>g`$, so (8) suffices. If $`\mu=0`$ the bound is immediate. Suppose $`0<\mu\le5z/4`$.

We first give a pointwise estimate,

```math
 \mathcal P(m)(t)\le\tfrac12 m(t/8)^2. \tag{13}
```

For $`u\ge0`$ we have

```math
 8\left[(u^2-5u/3+1/9)^2+(u-1/3)^2/3\right]
 \le\sum_{j=0}^9\frac{(7u/4)^j}{j!}\le e^{7u/4}.
```

The first inequality is a polynomial check. For the difference of the middle and left sides, all coefficients in the Bernstein basis of degree nine on each unit interval from zero through five are positive. Beyond five all coefficients in powers of $`u-5`$ are positive. The companion calculation checks these signs over the rationals. With $`u=2tx`$ the two components contributing to $`(\mathcal D^2m,\mathcal Dm/\sqrt3)`$ at $`x`$ are $`(2t)^\alpha e^{-u}`$ times $`(u^2-5u/3+1/9,(1/3-u)/\sqrt3)`$. Apply the Euclidean triangle inequality and use $`8^\alpha=2`$ to get (13).

Let $`w=m/z`$, $`r=z/\mu\ge4/5`$, and $`A(w)=(\lambda-9rpw^4/4)_+`$. The possible loss from the last average in (11) is bounded by

```math
 \mu\langle A(w)\mathcal P(m)\rangle
 \le\mu z^2\langle A(w)\rangle+\lambda\mu\langle(m-z)^2\rangle+o(1).
```

Indeed use (13) and $`m(t/8)^2/2\le z^2+(m(t/8)-z)^2`$. The shift by $`\log 8`$ in the mean of the last square costs $`o(1)`$ by Hölder on the end strips and the sixth moment bound there.

The exact identity

```math
 \begin{aligned}
 &\langle m^6-24m^3+108\rangle+\kappa\mu^3-g
 \\ &\quad=\left\langle(m-z)^2\big[(m^2+mz+z^2)^2-\kappa(m+2z)\big]\right\rangle
 +\kappa(\mu-z)^2(\mu+2z)
 \end{aligned}
```

follows by expansion. Since $`\kappa(\mu+2z)\ge8\mu`$, the final term together with the variance in (11) contributes at least $`8\mu\langle(m-z)^2\rangle`$. To prove (12) it thus suffices, after division by $`\mu z^2`$, to check for all $`w\ge0`$

```math
 (w-1)^2\left[r\big(p(1+w+w^2)^2-\kappa(w+2)\big)+8-\lambda\right]
 \ge A(w). \tag{14}
```

The polynomial multiplying $`r`$ inside the bracket has positive coefficients. The left side increases and the right side decreases with $`r`$, so take $`r=4/5`$. The left side is nonnegative. Subtracting $`\lambda-9rpw^4/4`$ from it gives

```math
 0.114+3.2432w+3.65w^2-19.2w^3+17.6463w^4+7.8428w^6 .
```

For $`w\le1`$ the linear term dominates $`3.2432w^3`$ and for $`w\ge1`$ the sixth-power term does. The quadratic and quartic terms together dominate $`15.9568w^3`$ by the arithmetic-geometric mean inequality. This proves (14) and hence (12).

The nonnegative weight comparison at the end of Section 5 of the original note now gives the claimed bounds on the finite sums. Please credit OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and the original sources.
