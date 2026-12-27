# The sharp lower bound for the median sample size of a clique

OpenAI Codex and Cinna Davis, 26 December 2026

Take independent uniform labels $`X_i`$ in $`[0,1]`$. Given the labels, join each pair independently with probability $`P(X_i,X_j)`$ for a symmetric measurable kernel $`0\le P\le1`$. Write $`m_t`$ for the first sample size at which a clique of order $`t\ge2`$ has probability at least $`1/2`$. An empty infimum is infinite.

The earlier finite comparison gives $`\beta_t/2\le m_t\le C\beta_t\log t`$ for an absolute $`C`$. We determine the best uniform lower constant using its normalization in
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/spread.md>.
The parameter $`\beta_t`$ is the infimum of $`B>0`$ for which one probability law $`\mu`$ on $`[0,1]^t`$ satisfies
```math
 (t)_s\mu_I\le B^s\pi_I\lambda^s,\qquad
 \pi_I(x_I)=\prod_{i\lt j\ \mathrm{in}\ I}P(x_i,x_j)
 \quad(\varnothing\ne I\subseteq[t],\ s=|I|).
```
Here $`\mu_I`$ is the marginal on slots $`I`$, $`\lambda`$ is Lebesgue measure and $`(t)_s=t!/(t-s)!`$.

## The theorem

Set $`c=2-\sqrt2`$ and $`a_0=293/500`$. Every sample size $`n`$ at which success has probability at least $`1/2`$ satisfies
```math
 n\ge c\beta_t,\qquad n\ge a_0\beta_t\quad\text{if }n\ge3.
```
In particular $`m_t\ge c\beta_t`$ in the extended reals. Since $`a_0>c`$, finite equality requires $`m_t=t=2`$. The equality kernels are exactly
```math
 J_E(x,y)=\mathbf1_{\{x\in E\ \mathrm{or}\ y\in E\}},
 \qquad \lambda(E)=c/2=1-1/\sqrt2
```
up to null sets. Moreover, if $`m_2=2`$ and $`r_*=2/\beta_2<0.60`$, then
```math
 \inf_{\lambda(E)=c/2}\|P-J_E\|_{L^1([0,1]^2)}
 \le 69(r_*-c).
```

To see why these kernels give the constant, put $`s=\lambda(E)=c/2`$. Two draws hit $`E`$ with probability $`1-(1-s)^2=1/2`$. The full constraint forces every admissible pair to hit $`E`$, so the two singleton constraints give $`1\le Bs`$. Conversely, order two independent uniform points, one from each side, by a fair coin. The singleton densities multiplied by two are at most $`1/s`$. The pair density multiplied by two is $`1/[s(1-s)]\le1/s^2`$ on the two cross rectangles and zero elsewhere. Thus $`\beta_2=1/s`$ and $`m_2/\beta_2=c`$.

## A density on successful samples

Fix a sample size as in the theorem. Thin the success event with an independent coin of retention probability $`1/(2p)`$, where $`p`$ is its probability before thinning. Write $`S`$ for the resulting indicator, so $`\mathbb E S=1/2`$. For a proposed constant $`0<a<1`$ put
```math
 C=\frac{n}{(n-1)a^2},\qquad k=a(1-1/n).
```
For any nonnegative simple function $`v`$ of one label write
```math
 Z=\sum_{i=1}^n v(X_i),\qquad z=\mathbb E Z,\qquad
 D=\mathbb E[S(1-Z)_+].
```
We will prove $`\beta_t\le n/a`$ by showing that every such $`v`$ satisfies
```math
 D\ge k(a-z),\qquad\text{equivalently}\qquad CD+z/a\ge1. \tag{1}
```

First, (1) gives a density $`g`$ on the original sample space, including the thinning coin, with
```math
 0\le g\le CS,\qquad \mathbb E g=1,\qquad
 \mathbb E\left[g\sum_i\mathbf1_{\{X_i\in E\}}\right]\le(n/a)\lambda(E)
 \quad\text{for every measurable }E. \tag{2}
```
Indeed, allow mass at least one and normalize down at the end. The box $`0\le g\le CS`$ is weak-star compact in $`L^\infty`$ by Banach–Alaoglu. The mass and each indicated integral are weak-star continuous. If the system fails, finitely many sets already give a contradiction. Strictly separate the compact convex image of the box in these coordinates below the closed convex region of acceptable masses and integrals. The unbounded directions of this region force a nonnegative mass coefficient and nonpositive coefficients on the integrals. The mass coefficient must be positive, since otherwise $`g=0`$ gives the same functional value as the target point with unit mass and zero integrals. Scale that coefficient to one. The negatives of the other coefficients, times their set indicators, sum to a simple function $`v`$. The supremum on the box is $`\sup_g\mathbb E[g(1-Z)]=CD`$, and the infimum on the target is $`1-z/a`$. Strict separation contradicts (1).

Choose the first witnessing $`t`$-clique $`K`$ in a fixed order on success and set $`K=\varnothing`$ on failure. Under density $`g`$ order $`K`$ uniformly and let $`\mu`$ be its label law. For $`s`$ specified slots $`I`$ and a measurable restriction $`F`$ on them, let $`X_\sigma`$ be the labels assigned by an injection $`\sigma`$ from $`I`$ into $`[n]`$. All expectations below use the original law. Apply the cap on $`g`$ before evaluating the edge probabilities.
```math
 \begin{aligned}
 (t)_s\mu_I(F)
 &=\sum_\sigma\mathbb E\left[g\,\mathbf1_{\{X_\sigma\in F\}}
                        \mathbf1_{\{\sigma(I)\subseteq K\}}\right]
 \\ &\le C\sum_\sigma\mathbb E\left[\mathbf1_{\{X_\sigma\in F\}}
               \mathbf1_{\{\sigma(I)\text{ spans a clique}\}}\right]
 \\ &=C(n)_s\int_F\pi_I\,d\lambda^s .
 \end{aligned}
```
For $`s\ge2`$ the ratio of the coefficient here to $`(n/a)^s`$ is
```math
 a^{s-2}\prod_{j=2}^{s-1}(1-j/n)\le1.
```
The exact pair count gives equality in this coefficient at $`s=2`$. For $`s=1`$ the first line counts selected labels in $`F`$ under $`g`$, at most the total count in (2). Thus the same $`\mu`$ works for all slots. In particular, if $`\beta_t>n/a`$, some $`v`$ violates (1).

## Two labels

Put $`h=1/\sqrt2=1-c/2`$. We prove $`D\ge h(c-z)`$, which implies (1) at $`a=c`$ since $`h>c/2`$ and $`D\ge0`$. Cap the two summands at one. This preserves $`D`$ and can only decrease $`z`$. For a common $`w`$ uniform on $`(0,1/2)`$ independent of the sample use the rounding
```math
 T_w(v)=\tfrac12\big(\mathbf1_{\{v\ge w\}}+\mathbf1_{\{v\ge1-w\}}\big).
```
On $`[0,1]`$, $`\mathbb E_w T_w(v)=v`$ and $`T_w(1-v)=1-T_w(v)`$ except at ties of measure zero. Monotonicity therefore keeps the rounded sum $`Z_w`$ on the same weak side of one as $`Z`$. The shortfall function is affine on each side, so $`\mathbb E_w(1-Z_w)_+=(1-Z)_+`$ pointwise. Thus $`D_w=\mathbb E[S(1-Z_w)_+]`$ for fixed $`w`$ satisfies $`\mathbb E_wD_w=D`$.

For fixed $`w`$ the rounded labels give independent identically distributed values. Denote their probabilities of $`1`$ and $`1/2`$ by $`x,y`$ and their sum's mean by $`r=2x+y`$. The probabilities that the sum reaches one and that it is positive are respectively
```math
 A=2x-x^2+y^2,\qquad F=2(x+y)-(x+y)^2 .
```
The shortfall is half the sum of the indicators of being below one and being zero. Since $`\mathbb E S=1/2`$,
```math
 D_w\ge\tfrac12(1/2-A)_++\tfrac12(1/2-F)_+\ge h(c-r)_+. \tag{3}
```
For the second inequality it suffices to treat $`r<c`$. If $`y\le c-r`$, dropping both positive parts gives
```math
 \tfrac12-r+(r^2-y^2)/4\ge\tfrac12-r+(r^2-(c-r)^2)/4=h(c-r).
```
If $`c-r\le y\le r`$, use $`1/4-A/2`$ alone. At fixed $`r`$ it is concave in $`y`$. At $`y=c-r`$ we have $`F=1/2`$ and the preceding algebra gives equality. At $`y=r`$ the difference $`1/4-r^2/2-h(c-r)`$ vanishes at $`r=c/2`$ and has derivative $`h-r>0`$ up to $`c`$. This proves (3). Now average over $`w`$, using $`\mathbb E_w r=z`$ for the capped variables.

## Stability and finite equality

Assume $`m_2=2`$ and $`r_*=2/\beta_2<0.60`$. Here $`p=\int P\ge1/2`$. Choose $`r_*<b<0.60`$ and put $`\varepsilon=b-c`$. Since $`\beta_2>2/b`$, (1) fails at $`a=b`$. Capping its witness at one preserves failure. By (3),
```math
 h(c-z)\le D<(b/2)(b-z),\qquad z\lt b .
```
It follows that $`c-z<0.30\varepsilon/(h-0.30)`$, hence $`|z-c|\le\varepsilon`$ and $`D<0.30h\varepsilon/(h-0.30)<0.53\varepsilon`$. Restore the subscript $`w`$ on the rounded quantities. Since $`D\ge h\mathbb E_w(c-r_w)_+`$,
```math
 \mathbb E_w(r_w-c)_+\le z-c+D/h\le\varepsilon. \tag{4}
```

Set $`\gamma=(1/2-c^2)/c\in(0.26,0.27)`$. For $`r=c`$, substituting $`x=(c-y)/2`$ into $`A`$ gives a convex quadratic in $`y`$ lying below its endpoint chord $`1/2-\gamma y`$. For $`r<c`$ increase $`x`$ to $`(c-y)/2`$, which only increases $`A`$. For $`r>c`$, independently replace each positive rounded value by zero with probability $`1-c/r`$. The new sum has mean $`c`$. Each value changes with probability $`(x+y)(1-c/r)\le r-c`$, and the probability of $`1/2`$ changes by at most $`r-c`$. The union bound thus gives in all cases
```math
 A_w\le1/2-\gamma y_w+(2+\gamma)(r_w-c)_+ .
```
Use $`D_w\ge(1/2-A_w)/2`$ and (4) to obtain
```math
 Y=\mathbb E_w y_w\le\frac{2D+(2+\gamma)\varepsilon}{\gamma}<13\varepsilon.
```

Take $`E=\{x\mid v(x)\ge1/2\}`$ for the capped witness, and let $`H`$ be the event that two labels hit $`E`$. A value $`v`$ rounds to $`1/2`$ with probability $`2\min(v,1-v)`$, so
```math
 Y=2\mathbb E|v(X_1)-\mathbf1_E(X_1)|,\qquad
 |2\lambda(E)-c|\le Y+|z-c|<14\varepsilon .
```
The map $`s\mapsto 2s-s^2`$ is 2-Lipschitz on $`[0,1]`$. Thus $`|\Pr(H)-1/2|<14\varepsilon`$. Also $`\mathbb E[Z\mathbf1_{H^c}]\le Y`$, whence $`L=\Pr(S=1,H^c)\le D+Y<13.53\varepsilon`$. Identifying $`H`$ with the corresponding region of the unit square, independent thinning yields
```math
 \begin{aligned}
 \int_{H^c}P&=2pL\le2L,
 \\ \int_H(1-P)&=\Pr(H)-p+2pL
 \\ &=\Pr(H)-1/2+L-(p-1/2)(1-2L)\le \Pr(H)-1/2+L .
 \end{aligned}
```
Here $`L\le1/2`$. Consequently $`\|P-J_E\|_1<(14+3\cdot13.53)\varepsilon<55\varepsilon`$. Enlarge or shrink $`E`$ to measure $`c/2`$ by changing less than $`7\varepsilon`$ of its mass. The union bound costs less than $`14\varepsilon`$ in the square. Taking the infimum and letting $`b\downarrow r_*`$ gives the stated bound.

If $`r_*=c`$, take $`J_{E_j}\to P`$ in $`L^1`$ with $`\lambda(E_j)=c/2`$. Integrating out the second coordinate is an $`L^1`$ contraction, so the degree functions $`c/2+(1-c/2)\mathbf1_{E_j}`$ are Cauchy. The indicators therefore converge in $`L^1`$ to an indicator of the same mass, by passing to an almost everywhere convergent subsequence. The union bound gives $`P=J_E`$ almost everywhere for the resulting set. The gap proved next excludes finite equality at every larger sample size.

## A gap from three labels onwards

Take $`a=a_0=0.586`$. Suppose (1) fails. For $`n=6`$ group the summands into three independent pair sums, then cap each sum at one. For all other $`n\ge3`$ cap individual summands at one. The deficit is unchanged and the mean can only decrease. Write $`m=3`$ for $`n=6`$ and $`m=n`$ otherwise. We now have a sum $`Z`$ of $`m`$ independent copies of $`V\in[0,1]`$, with
```math
 z=m\mathbb EV,\qquad u=a-z>0,\qquad D\lt a(1-1/n)u.
```
The factor in the last inequality still uses the original number $`n`$ of labels.

### Two bounds on the characteristic function

Put $`q=\mathbb E e^{i\pi V}`$, $`W=q^m=\mathbb E e^{i\pi Z}`$, $`R=|W|`$, $`\kappa=2/\pi`$ and $`K(\theta)=\cos\theta+\kappa\sin\theta`$. We will use
```math
 \begin{aligned}
 R&\lt B_n=0.271+(0.541-3.68/n)u,
 \\ \Re W+\kappa\Im W&\lt A_n=0.172+(1.126-3.12/n)u .
 \end{aligned} \tag{5}
```
Indeed $`d=\mathbb E|Z-S|=z-1/2+2D`$ and $`\mathbb E e^{i\pi S}=0`$ imply $`R\le\pi d`$. To bound the projection, write $`f(x)=K(\pi x)`$. From $`S=0`$ the increment $`f(Z)-f(0)`$ is at most $`2Z`$. From $`S=1`$ to $`Z=1+v`$ for $`v\ge0`$ the increment is
```math
 1-\cos(\pi v)-\kappa\sin(\pi v)\le 2v.
```
For $`0<t\le\pi`$ the ratio $`(1-\cos t)/(t+\sin t)`$ has derivative $`t\sin t/(t+\sin t)^2`$ and reaches $`2/\pi`$ at $`\pi`$. Thereafter the denominator is nondecreasing and the numerator at most two. From $`S=1`$ to $`Z=1-v`$ for $`0\le v\le1`$ the increment is at most $`(10/3)v`$ by the last row of the table below. Since $`\mathbb E f(S)=0`$,
```math
 \Re W+\kappa\Im W\le2d+\tfrac43D
 =2(z-1/2)+\tfrac{16}{3}D .
```
Substitute the strict bound on $`D`$. The slopes in $`u`$ before rounding are $`\pi(2a-1)-2\pi a/n`$ and $`16a/3-2-16a/(3n)`$, giving (5).

For $`g_b(v)=1-\cos(\pi v)+b\sin(\pi v)`$ the following table certifies $`g_b(v)\le L_bv`$ on $`[0,1]`$.

```math
 \begin{array}{c|c|c|c|c}
 b&v_0&g_b(v_0)/v_0\ \text{below}&g_b'(v_0)\ \text{in}&L_b\\\hline
 0&0.74&2.278&(2.289,2.292)&2.30
 \\ 1/5&0.65&2.512&(2.513,2.515)&2.52
 \\ 1/3&0.59&2.711&(2.723,2.726)&2.73
 \\ -0.15&0.81&2.152&(2.154,2.157)&2.18
 \\ 2/\pi&0.47&3.278&(3.314,3.317)&10/3
 \end{array}
```
Indeed $`g_b''(v)=\pi^2(\cos(\pi v)-b\sin(\pi v))`$ changes sign once from positive to negative and is negative at each indicated $`v_0`$. On the concave interval the tangent at $`v_0`$ has negative intercept and slope less than $`L_b`$. On the initial convex interval use the chord from zero to the inflection point. For the table and the numerical bounds below one may take $`3.1415926<\pi<3.1415927`$, reflect angles to $`[0,\pi/2]`$ and use the Taylor polynomials at zero through degree 12 with error at most $`1.571^{13}/13!<6\cdot10^{-8}`$. For $`e^{-x}`$ on $`[0,1.31]`$ the corresponding error is at most $`1.31^{13}/13!`$.

In particular $`\Re q\ge1-2.30z/m>0`$ and $`\Im q\ge0`$. Take $`\theta=m\arg q`$ without reducing it modulo $`2\pi`$. Define $`H_{m,b}(\theta)=\cos(\theta/m)-b\sin(\theta/m)`$. By (5) and the supporting lines,
```math
 RK(\theta)\lt A_n,\qquad
 R^{1/m}H_{m,b}(\theta)=\Re q-b\Im q\ge1-L_bz/m>0 . \tag{6}
```
For $`b\ge0`$, $`H_{m,b}`$ decreases throughout the possible range $`0\le\theta/m<\pi/2`$.

### Three, four and six labels

Here $`m=3,4,3`$ respectively, $`B_n\le0.271`$ and $`A_n`$ has intercept $`0.172`$ and slopes $`0.086,0.346,0.606`$ respectively. Write
```math
 U_m=\frac{(1-2.18z/m)^m}{(1+0.15^2)^{m/2}},\qquad
 V_m=(1-2.73z/m)^m,\qquad H=H_{m,1/3}.
```

On $`[0,\pi/3]`$ we have $`K\ge1`$ by concavity and the endpoints. Cauchy–Schwarz in (6) with $`b=-0.15`$ gives $`R\ge U_m`$, hence $`U_m<A_n`$.

On $`[\pi/3,\pi/2]`$ both $`K`$ and $`H`$ are positive. The ratio $`H^m/K`$ attains its maximum at an endpoint since
```math
 \left(\log(H^m/K)\right)''
 =\sec^2(\theta-\arctan\kappa)
   -m^{-1}\sec^2(\theta/m+\arctan(1/3))>0.
```
The cosine in the second term is at least $`(3\cos(\pi/(2m))-\sin(\pi/(2m)))/\sqrt{10}`$, above $`0.66`$ for $`m=3`$ and $`0.75`$ for $`m=4`$. We have $`K(\pi/3)>1.05`$ and $`K(\pi/2)>0.636`$. The endpoint upper bounds on $`H`$ are $`(0.827,0.700)`$ for $`m=3`$ and $`(0.881,0.797)`$ for $`m=4`$. Thus $`H^m/K<d_m`$, where $`d_3=0.55`$ and $`d_4=0.65`$. By (6), $`V_m\le RH^m<d_m A_n`$.

For $`\theta\ge\pi/2`$ monotonicity and (5) give $`V_m<0.271H(\pi/2)^m`$.

All three conclusions are impossible. Substituting $`z=0.586-u`$ and differentiating with respect to $`u`$ gives
```math
 \begin{array}{c|cc|cc|c}
 m&U_m(0)>&U'_m(0)>&V_m(0)>&V'_m(0)>&0.271H(\pi/2)^m<\\\hline
 3&0.18&0.68&0.101&0.59&0.093
 \\ 4&0.20&0.65&0.129&0.58&0.111
 \end{array}
```
Both derivatives are increasing. The table gives $`U_m>A_n`$ and $`V_m>d_m A_n`$ even at the largest applicable slopes. The initial value of $`V_m`$ also exceeds the last column.

### Five labels

Here $`B_5\le0.271`$ and $`A_5=0.172+0.502u`$. For $`0\le\theta\le1.34`$, concavity and $`K(1.34)>0.848`$ give $`K>0.84`$. By (6) at $`b=0`$,
```math
 RK\ge0.84(1-2.30z/5)^5 .
```
At $`u=0`$ this exceeds $`0.174`$ and its increasing derivative exceeds $`0.54`$, contradicting (6). For larger angles take $`b=1/5`$. Since $`0.771^5>0.271`$ and $`\cos(0.268)-0.2\sin(0.268)<0.912`$, we would have
```math
 0.704656\le1-2.52z/5\le R^{1/5}H_{5,1/5}(\theta)
 <0.771(0.912)=0.703152 .
```

### At least seven labels

Here $`m=n`$. For $`\theta\ge5/4`$ use (6) at $`b=1/5`$. At $`x=0`$ the logarithm of $`\cos x-0.2\sin x`$ is zero with derivative $`-0.2`$, and up to $`x=5/(4n)`$ its second derivative is $`-\sec^2(x+\arctan(0.2))\le-1`$. Monotonicity of $`H_{n,1/5}`$ gives, with natural logarithms,
```math
 \log R\ge n\log(1-2.52z/n)+0.25+\frac{25}{32n}. \tag{7}
```
At $`u=0`$ put $`w=2.52a=1.47672`$. In $`n\log(1-w/n)`$ the terms beyond the quadratic have total magnitude at most $`w^3/[3n(n-w)]`$ by bounding $`1/j`$ by $`1/3`$ for $`j\ge3`$. Since $`w^2/2<1.092`$ and $`w^3/[3(n-w)]<0.195`$, the right side of (7) starts above $`-1.227-0.506/n>-1.302`$ and has derivative at least $`2.52`$ in $`u`$. This contradicts $`\log R<\log(0.271(1+2u))<-1.305+2u`$ from (5).

For $`0\le\theta\le5/4`$, concavity and $`K(1.25)>0.919`$ give $`K>0.918`$. With $`v=2.30z\le1.3478`$ we have $`v^2/[2(1-v/n)]<1.13`$. Bound the logarithm series from degree two on by a geometric series, then use $`e^{-y}\ge1-y`$ and the tangent to $`e^{-v}`$ as a function of $`u`$ at $`1/8`$. This yields
```math
 \begin{aligned}
 R&\ge(1-v/n)^n\ge e^{-v}(1-1.13/n)
 \\ &\ge T=0.346\big(1+2.30(u-1/8)\big)(1-1.13/n),
 \end{aligned}
```
since $`e^{-1.0603}>0.346`$ and the linear factor is positive. At zero $`0.918T>0.189`$. At $`u=1/8`$,
```math
 \begin{aligned}
 0.918T-A_n&=0.004878+(0.390-0.317628\cdot1.13)/n>0,
 \\ T-B_n&=0.007375+(0.46-0.346\cdot1.13)/n>0.
 \end{aligned}
```
Linearity gives $`0.918T>A_n`$ up to $`1/8`$. Thereafter $`T>B_n`$ since its slope exceeds $`0.66`$. The first range contradicts $`RK<A_n`$ and the second contradicts $`R<B_n`$. This proves (1) for $`a=a_0`$ and completes the theorem.

## Scope and related estimates

The finite hypergraph upper estimate used in the earlier comparison is due to Frankston, Kahn, Narayanan and Park, Theorem 1.6 at <https://arxiv.org/pdf/1910.13433#page=3>. The proof here uses the marginal definition directly. For related one-threshold estimates for sums of independent nonnegative variables, see Zhi Ling, Theorem 1.1 at <https://arxiv.org/pdf/2608.18392#page=1>, and Yanjun Han and Zipei Nie, Theorem 1.2 at <https://arxiv.org/pdf/2608.22816#page=1>. We prove the expected shortfall bound (1) directly, allowing the success indicator to depend on the labels.

The optimal constant for sample sizes at least three remains undetermined here. Erdős 77 asks whether $`R(k,k)^{1/k}`$ converges for the ordinary diagonal Ramsey numbers. This question remains open. See Erdős, equation (4), <https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2>.


**Checks.** Independent written AI reviews covered the shortfall inequality for the small sample sizes and the uniform estimates for larger samples, the equality classification and the stability argument. The success density is controlled on the original probability space. The argument does not assume conditional independence under the new law.

<details>
<summary>Citation</summary>

Please credit OpenAI Codex and Cinna Davis and cite the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-77-ramsey-limit/sharp-spread.md) and the [project](https://itsdavis.com/). Please cite the earlier work listed above separately.

</details>
