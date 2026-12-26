# Sharp bounds for the normalized central value

OpenAI Codex and Cinna Davis

Erdős asked for a bound of one half when the root density exceeds the Chebyshev density. How small can one force the value by increasing the range of scales? At exactly the Chebyshev density, integer rounding alone forces decay. Above that density the same power of the radius multiplies an exponential.

## The extremum

Fix $`t_1>0`$ and $`d>0`$. For a real $`R>t_1`$ and an integer $`n\ge 1`$, take the supremum $`B_n(d,t_1,R)`$ of

```math
\frac{|P(\cos\theta_0)|}{\|P\|},
\qquad \|P\|=\max_{-1\le x\le 1}|P(x)|,
```

over $`0\lt\theta_0\lt\pi`$ and nonzero complex polynomials of degree at most $`n`$ satisfying the following condition. Put $`\kappa=2d/\pi`$. For **every** real $`t_1\lt t\lt R`$ the closed interval between $`\cos(\theta_0-t/n)`$ and $`\cos(\theta_0+t/n)`$ contains strictly more than $`\kappa t`$ real roots, with multiplicity. Set the supremum to zero for an empty class.

**Theorem.** For all sufficiently large $`R`$ and every integer $`n\ge R^{3/2}`$,

```math
B_n(d,t_1,R)\asymp_{d,t_1}
\begin{cases}
1 & 0\lt d\lt 1,
\\ R^{-1/2} & d=1,
\\ R^{-1/2}\exp(-K(d)R) & d>1,
\end{cases}
```

where for $`d\ge 1`$ we use

```math
K(d)=\kappa\,\mathop{\mathrm{arcosh}}\!\left(\csc\frac{\pi}{2d}\right)
=\kappa\log\cot\frac{\pi}{4d}.
```

The comparison is by positive constants depending only on $`d,t_1`$. We give no limiting constant. The upper bounds hold for all $`n\ge 1`$ and $`R>t_1`$. For the lower bounds we take $`x_0=\cos\theta_0=0`$ and real polynomials of exact degree $`n`$, with simple roots in $`(-1,1)`$. They can be made monic. We claim no lower bound at every prescribed center and no optimal degree threshold.

The same orders hold if all angular windows must fit in $`[0,\pi]`$, or if each is clipped to this interval while retaining the full threshold. The examples fit and meet the count with strictly interior roots. The upper proof works in all three conventions. Skipping scales changes the question. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-symmetric-root-counts/PROOF.md> for the short answer to Erdős and a counterexample under omission.

## Upper bound for every degree

When $`0\lt d\lt 1`$, the supremum is at most one by definition. For $`d\ge 1`$ we prove the explicit estimate

```math
B_n(d,t_1,R)\le
\sqrt{\frac{t_1+1/\kappa}{R}}\,
\exp\!\left(d t_1-K(d)R\right).
```

Normalize $`F(z)=P(\cos(\theta_0+z/n))/\|P\|`$. The polynomial $`w^nP((w+w^{-1})/2)/\|P\|`$ has modulus at most one in the unit disk by the maximum principle. Substitution of $`w=\exp(\pm i(\theta_0+z/n))`$ with $`|w|\le 1`$ gives $`|F(z)|\le e^{|\mathop{\mathrm{Im}} z|}`$. By continuity of the cosine, each counted root supplies a real zero in $`[-t,t]`$ with at least its multiplicity. Distinct roots give distinct zeros. Let $`C(t)`$ count these and all other real zeros of $`F`$ in $`[-t,t]`$, with multiplicity. We may suppose $`F(0)\ne 0`$.

### Weighting the real zeros

Put $`\alpha=1/\kappa`$, $`T=R\csc\alpha`$. For $`|w|\lt 1`$ set

```math
z(w)=\frac{2Tw}{1+w^2},\qquad
H(w)=T\frac{1-w^2}{1+w^2}.
```

Both $`H(w)\pm iz(w)=T(1\pm iw)/(1\mp iw)`$ have positive real part. Hence $`G(w)=e^{-H(w)}F(z(w))`$ has modulus at most one. Each real zero $`s`$ with $`0\lt |s|\lt R`$ supplies a zero at

```math
w_s=\frac{s}{T+\sqrt{T^2-s^2}},\qquad
-\log|w_s|=A(|s|),\qquad
A(t)=\mathop{\mathrm{arcosh}}(T/t).
```

Divide $`G`$ by the finite product of $`(w-w_s)/(1-w_sw)`$, repeating zeros according to multiplicity. The quotient has modulus at most one by the maximum principle on circles tending to the unit circle, where the product tends uniformly to one in modulus. Evaluation at zero gives

```math
\begin{aligned}
T-\log|F(0)|
&\ge \sum_{0\lt |s|\lt R} A(|s|)
\\ &=C(R^-)\,A(R)+\int_0^R C(t)\frac{T\,dt}{t\sqrt{T^2-t^2}}.
\end{aligned}
```

The sum is over real zeros. The identity follows by integrating $`-A'`$ from each $`|s|`$ to $`R`$. The boundary term uses $`C(R^-)\ge\kappa R`$ by passage from below. When $`d=1`$ we have $`T=R`$, the boundary term vanishes, and the weight is integrable near $`R`$.

### The rounding term

The linear lower bound $`C(t)\ge\kappa t`$ on $`(t_1,R)`$, together with the boundary term, contributes at least

```math
\kappa\bigl(RA(R)+T\arcsin(R/T)-T\arcsin(t_1/T)\bigr).
```

The middle term after multiplication is $`T`$. The first gives $`K(d)R`$, and $`\kappa T\arcsin(t_1/T)\le d t_1`$ since $`\arcsin u\le\pi u/2`$ on $`[0,1]`$.

Strict inequality and integrality give an additional $`1-\{\kappa t\}`$ in the count, where braces denote fractional part. The weight dominates $`1/t`$, so the extra contribution is at least

```math
\int_{t_1}^R(1-\{\kappa t\})\,\frac{dt}{t}
\ge \frac12\log\frac{R}{t_1+1/\kappa}.
```

Indeed start at $`\lceil\kappa t_1\rceil/\kappa`$, discarding the initial nonnegative integral. On each following period and on any initial part of the last period, the decreasing function $`1-\{\kappa t\}`$ has mean at least $`1/2`$. Its mean with the decreasing weight $`1/t`$ is at least as large, by pairing points on opposite sides of the midpoint. If the start already exceeds $`R`$, the displayed right side is negative. Combining these estimates gives the asserted upper bound.

## Below the Chebyshev density

Let $`0\lt d\lt 1`$. First take $`n`$ even. At $`x_0=0`$ the roots of $`T_n(\cos\theta)=\cos(n\theta)`$ have scaled angular distances $`(j-1/2)\pi`$ in pairs, $`1\le j\le n/2`$. While the windows fit, even the open count is at least $`2t/\pi-1`$. Thus for $`t_1\ge\pi/(2(1-d))`$ the original polynomial already qualifies, with ratio one.

For general $`t_1>0`$, fix an integer $`b`$ with $`(1-d)(2b-1)>1`$. Move the first $`b`$ pairs to the points $`\pm\sin(h_j/n)`$ for fixed distinct $`h_j`$ in $`(0,\min(t_1,1)/2)`$. Up to and including $`t=(b-1/2)\pi`$ the $`2b`$ moved roots suffice at every tested scale. Beyond that distance the old lower bound already exceeds $`\kappa t`$. We have room for the pairs and all windows for large $`R`$ in the asserted degree range.

Each replacement $`u\mapsto v`$ in the current polynomial $`Q`$ gives $`Q(x)+(u-v)Q(x)/(x-u)`$, with $`|u-v|=O_b(1/n)`$. The growth bound for the normalized angular function and Cauchy's estimate on unit circles centered on the real axis give $`|F'|\le e`$ on that axis. By the chain rule $`|Q'(x)|\le 2en\|Q\|`$ on $`[-1/2,1/2]`$. This controls the quotient there by integration from $`u`$. Outside, $`|x-u|\ge 1/4`$ for large $`n`$. Thus the norm increases by at most a fixed factor per step, and the center value in modulus is multiplied by $`|v/u|`$, bounded below by a positive constant. There are only $`2b`$ steps.

For odd $`n`$ apply the even construction in degree $`n-1`$ with $`d'=(1+d)/2`$ and start $`t_1/2`$. It only requires sufficiently many roots and windows that fit. For large $`n`$, $`t'=t(n-1)/n`$ satisfies $`t_1/2\lt t'\lt R`$ and $`d't'>dt`$. Use one extra factor $`1-x/y`$ with $`1/2\lt y\lt 1`$ avoiding all earlier roots. Its norm is at most three and its value at zero is one.

These examples rule out arbitrarily small prescribed ratios for each fixed $`t_1>0`$. Failure of the half bound depends on $`t_1`$. Indeed the first tested scales force a real zero of $`F`$ within distance $`t_1`$ of zero by compactness. Hence $`|F(0)|\le e t_1`$, already less than one half for $`t_1\lt 1/(2e)`$.

## At the Chebyshev density

The construction uses positive roots from one Chebyshev polynomial and negative roots from the next. This places successive roots on alternate sides of the center. We then move them slightly inward to meet strict inequalities at the jump radii.

For $`n\ge 10R+2`$, choose the largest odd integer $`J\le n/(10R+2)`$, then the largest odd integer $`m\le n/J`$. Thus

```math
10R\lt m\lt 3(10R+2),\qquad 1\le \frac{n}{mJ}\lt 1+\frac2m .
```

Write $`m=2h+1`$ and for $`1\le j\le h`$ put

```math
a_j=\sin\frac{(j-1/2)\pi}{m-1},\qquad
b_j=\sin\frac{j\pi}{m},\qquad
\varepsilon=\frac{\min(t_1,1)}{4m}.
```

The two lists give the positive roots of $`T_{m-1}`$ and $`T_m`$, respectively, with $`a_1\lt b_1\lt a_2\lt\cdots\lt a_h\lt b_h`$ by comparing the angles. Consider

```math
Q(x)=2^{m-1}(x+\varepsilon)\prod_{j=1}^h(x-a_j)(x+b_j).
```

For $`x\lt 0`$, comparison with $`T_m`$ uses $`|x-a_j|\le |x-b_j|`$ and $`|T_m(x)|\le m|x|`$ from the multiple-angle sine formula. Thus $`|Q(x)|\le 1+m\varepsilon`$. For $`x\ge 0`$ comparison with $`T_{m-1}`$ and interlacing give

```math
|Q(x)|\le 2(x+\varepsilon)\prod_{j=1}^h\frac{x+b_j}{x+a_j}
\le 2(x+\varepsilon)\frac{x+b_h}{x+a_1}\le 4,
```

since $`a_1\ge 1/(m-1)>\varepsilon`$. At zero, the identities $`2^{m-2}\prod a_j^2=|T_{m-1}(0)|=1`$ and $`2^{m-1}\prod b_j^2=|T_m'(0)|=m`$ yield $`|Q(0)|=\varepsilon\sqrt{2m}`$.

Replace every root $`u`$ by $`g(u)=u-(8/m)u(1-u^2)`$, retaining the leading coefficient. For large $`m`$ this is an increasing bijection of $`[-1,1]`$ with derivative between $`1-8/m`$ and $`1+16/m`$. Comparing each factor at $`g(x)`$ with its old value at $`x`$ bounds the new norm by $`(1+16/m)^m\|Q\|`$. The value at zero retains at least a fraction $`(1-8/m)^m`$ of its modulus. Both comparisons cost only absolute constants.

For each integer $`k\ge 1`$ with $`v=k\pi/2\le R`$, use $`u=a_j`$ if $`k=2j-1`$ and $`u=-b_j`$ if $`k=2j`$. We have $`\arcsin|u|\le v/(m-1)`$ and $`1-u^2>1/2`$. Convexity of arcsine on $`[0,1]`$ gives

```math
m\arcsin |g(u)|\le \frac{m-4}{m-1}\,v .
```

The central root satisfies $`m\arcsin |g(-\varepsilon)|\lt t_1/2`$.

Compose the shifted polynomial with $`T_J`$. Since $`J`$ is odd, $`T_J(\sin u)=\pm\sin(Ju)`$. Each root has a preimage with the same scaled angular distance at degree $`mJ`$. All $`J`$ preimages of each interior root are simple and interior. Composition preserves the norm and the center value. Using the target degree $`n`$ multiplies the distances by less than $`1+2/m`$, and

```math
(1+2/m)\frac{m-4}{m-1}\lt 1.
```

The central distance stays below $`t_1`$. Hence at least $`1+\lfloor 2t/\pi\rfloor`$ roots lie strictly inside every required window. To reach degree $`n`$ insert distinct factors $`1-x^2/y^2`$ with $`1/\sqrt 2\lt y\lt 1`$, avoiding all existing roots of either sign. Each has norm one and value one at zero. If one degree remains, use the linear factor from the previous case. The resulting ratio is bounded below by a positive constant depending on $`t_1`$ times $`m^{-1/2}`$, as required since $`m\asymp R`$.

## Above the Chebyshev density

Fix $`d>1`$. We first specify a continuous distribution of roots whose logarithmic potential is constant on the two outer intervals. The middle roots must obey the count at every radius. Alternating their signs as in the critical case gives the factor $`R^{-1/2}`$ at the center. For the outer roots, taking means of intervals of equal mass keeps the error in the logarithm of the norm bounded.

### Parameters and a probability measure

Let $`N`$ be the largest odd integer at most $`n`$ and set

```math
S=\frac{RN}{n},\qquad
M=\left\lceil\frac{dR}{\pi}\right\rceil,\qquad
L=M+\frac12,\qquad
D=\frac{\pi L}{S},\qquad
\delta=\frac{R}{nL}.
```

Then $`ND\delta=\pi`$, $`n\delta\lt\pi/d`$, $`S=R+O(R/n)`$ and $`D=d+O_d(1/R)`$ in our range $`n\ge R^{3/2}`$. Write

```math
\gamma=\frac{\pi}{2D},\qquad p=\sin\gamma,\qquad q=\cos\gamma,\qquad
A=\sin(S/N),\qquad B=A/p,\qquad a=A^2,\qquad b=B^2.
```

For large $`R`$ we have $`0\lt a\lt b\lt 1/2`$, and $`p,q`$ are bounded away from zero for fixed $`d`$. In the squared coordinate $`y`$ use measures

```math
d\nu(y)=\frac{D\,dy}{\pi\sqrt{y(1-y)}}\quad(0\lt y\lt a),
\qquad
d\omega(y)=\frac{dy}{\pi\sqrt{(y-b)(1-y)}}\quad(b\lt y\lt 1),
```

zero elsewhere. For $`s\lt b`$ put $`h(s)=\sqrt{(b-s)(1-s)}`$, and define

```math
d\mu(y)=d\nu(y)+
\left(1-\int_0^a\frac{h(s)}{y-s}\,d\nu(s)\right)d\omega(y),
```

where the parenthesis is evaluated only on the outer interval. The integral in parentheses decreases from $`(2D/\pi)\arcsin\sqrt{a/b}=1`$ at $`b`$. Thus $`\mu`$ is positive.

The Cauchy transform of $`\omega`$ is

```math
W(z)=\int\frac{d\omega(y)}{z-y}
=\frac{1}{\sqrt{(z-b)(z-1)}},
```

with the branch asymptotic to $`1/z`$ at infinity. Putting $`y=(1+b)/2+((1-b)/2)\cos u`$ and $`v=\tan(u/2)`$ gives $`(2/\pi)\int_0^\infty dv/((z-1)+(z-b)v^2)`$ for $`z>1`$. Analytic continuation gives the formula elsewhere. In particular $`W(s)=-1/h(s)`$ for $`s\lt b`$. The mass removed from the probability measure $`\omega`$ therefore equals the mass of $`\nu`$, so $`\mu`$ has mass one.

Subtracting the value at $`b`$ in the multiplier of $`\omega`$ gives the outer density

```math
f(y)=\frac{\sqrt{y-b}}{\pi\sqrt{1-y}}
\int_0^a\frac{D\,ds}{\pi(y-s)\sqrt{s(b-s)}}
\asymp_d \frac{\sqrt{y-b}}{y\sqrt{1-y}} .
```

Indeed the inner integral without $`1/(y-s)`$ is one, and $`q^2y\le y-s\le y`$.

### The maximum and the central deficit

Define

```math
U(x)=\int\log|x-y|\,d\mu(y),\qquad
V(x)=\frac N2 U(x^2),\qquad V_*=\frac N2 U(b).
```

We will show that $`V_*`$ is the maximum of $`V`$ on $`[-1,1]`$ and that

```math
\begin{aligned}
V_*-V(0)&=K(d)R+O_d(1),
\\ V_*-V(x)&\ge c_d R \qquad (|x|\le (A+B)/2)
\end{aligned}
```

for some $`c_d>0`$. The second estimate allows a larger discretization error near the middle roots.

For $`z`$ off the support, partial fractions give

```math
\begin{aligned}
\int\frac{d\mu(y)}{z-y}
&=W(z)\left(1-\int_0^a\frac{h(s)}{z-s}\,d\nu(s)\right)
\\ &=(z-b)W(z)\int_0^a\frac{D\,ds}{\pi(z-s)\sqrt{s(b-s)}} .
\end{aligned}
```

For the first equality use $`1/((y-s)(z-y))=(1/(y-s)+1/(z-y))/(z-s)`$ and $`W(s)=-1/h(s)`$. For the second, again subtract the value at $`b`$.

On the open intervals cut out by $`0,a,b,1`$, the real boundary value of this transform is $`U'(x)`$. To justify the assertion, replace $`x`$ by $`x+i\epsilon`$ in the logarithm. The derivative of the resulting potential is the real part of the transform. On compact subintervals inside the support subtract the density at $`x`$ in a small symmetric neighborhood. The constant part integrates to zero in the derivative, and the remaining integrand is bounded by a local Lipschitz constant. Thus the derivatives converge locally uniformly to the principal value, by taking that neighborhood small and using uniform convergence away from it. In the gap one can differentiate directly. The potential is continuous even at the endpoints, since $`\mu\le\nu+\omega`$ gives mass $`O_d(\sqrt r)`$ to any interval of length $`r`$. In particular truncating the logarithm below $`\log r`$ costs at most $`O_d(\int_0^r u^{-1/2}\,du)`$ uniformly. This also gives convergence of the regularized potentials.

On $`(b,1)`$ the boundary value of $`W`$ is purely imaginary and the last integral is real. Hence $`U'=0`$. For $`0\lt x\lt b`$, $`x\ne a`$, we have $`(x-b)W(x)=\sqrt{(b-x)/(1-x)}`$. Substitution $`s=bv^2/(1+v^2)`$ reduces the last integral, apart from $`D/\pi`$, to

```math
2\int_0^{\tan\gamma}\frac{dv}{x-(b-x)v^2}
=\frac{1}{\sqrt{x(b-x)}}
\log\frac{\sqrt x+\tan\gamma\sqrt{b-x}}
{|\sqrt x-\tan\gamma\sqrt{b-x}|}.
```

At an interior pole the integral is a principal value. The smooth change of variable has nonzero derivative there, so the two excluded lengths have ratio tending to one. It follows that

```math
U'(x)=\frac{D\,H(\sqrt{x/b})}{\pi\sqrt{x(1-x)}},\qquad
H(y)=\log\frac{qy+p\sqrt{1-y^2}}{|qy-p\sqrt{1-y^2}|}.
```

Here $`H`$ is positive for $`0\lt y\lt 1`$, with an integrable logarithmic singularity at $`p`$. This proves that $`U`$ increases up to $`b`$ and is constant from there to one. Substituting $`x=by^2`$ in the integral of $`U'`$ gives, for $`0\le r\le B`$,

```math
V_*-V(r)=\frac{NDB}{\pi}\int_{r/B}^1
\frac{H(y)}{\sqrt{1-by^2}}\,dy .
```

At $`r=(A+B)/2`$ the lower endpoint is $`(1+p)/2`$. Choose a fixed closed interval of positive length strictly between $`(1+\sin(\pi/(2d)))/2`$ and one. For large $`R`$ it lies in the integration range and $`H`$ is bounded below there by a positive constant depending only on $`d`$. Since $`NB\asymp_d R`$, this proves the second estimate.

For the central value we need the integral of $`H`$. Substitution $`y=\sin u`$ writes it as

```math
\int_0^{\pi/2}\cos u\,
\bigl(\log\sin(u+\gamma)-\log|\sin(u-\gamma)|\bigr)\,du.
```

Shift the two terms by $`v=u+\gamma`$ and $`v=u-\gamma`$, respectively. The terms with $`q\cos v`$ give $`2pq(1-\log p)`$ by the primitive $`\sin v\,(\log|\sin v|-1)`$. The terms with $`p\sin v`$ add to $`p\int_0^q\log(1-s^2)\,ds`$ by $`s=\cos v`$. This equals $`2p(q\log p-q+\mathop{\mathrm{artanh}}q)`$. Thus the integral of $`H`$ is $`2p\mathop{\mathrm{artanh}}q=2p\mathop{\mathrm{arcosh}}(1/p)`$.

Since $`H\ge 0`$, replacing the weight $`(1-by^2)^{-1/2}`$ by one gives relative error $`O(b)`$. Using $`Bp=\sin(S/N)`$ yields

```math
\begin{aligned}
V_*-V(0)
&=K(D)N\sin(S/N)(1+O(b))
\\ &=K(D)S+O_d(S^3/N^2)=K(d)R+O_d(1).
\end{aligned}
```

Here $`K`$ has bounded derivative near fixed $`d>1`$, and $`n\ge R^{3/2}`$ makes $`S^3/N^2`$ bounded.

### The middle roots

The inner mass of $`(N/2)\mu`$ is $`ND\arcsin(A)/\pi=L`$. The outer mass $`J=N/2-L`$ is a positive integer for large $`R`$. Substitution $`y=\sin^2(\delta u)`$ in the inner part, pairing the two signs, gives

```math
\begin{aligned}
V(x)&=V_i(x)+V_o(x),
\\ V_i(x)&=\int_{-L}^L\log|x-\sin(\delta u)|\,du,
\\ V_o(x)&=\int_b^1\log|x^2-y|\,d\sigma(y),\qquad
d\sigma(y)=\frac N2 f(y)\,dy.
\end{aligned}
```

Choose $`\lambda=\min(1/4,dt_1/(2\pi))`$. Let $`P_i`$ be the monic polynomial with the $`2M+1`$ simple roots $`\sin(\delta u)`$ indexed by

```math
u=-\lambda,\qquad
u=j-\tfrac12,\ -j\quad(1\le j\le M).
```

They all lie in $`(-A,A)`$. At center zero their scaled angular distances are $`n\delta\lambda\lt t_1`$ and $`n\delta k/2\lt k/\kappa`$ for $`1\le k\le 2M`$. Thus every tested window contains at least $`1+\lfloor\kappa t\rfloor`$ roots strictly inside, including at integral thresholds.

The number of parameters in any initial subinterval of $`[-L,L]`$ differs from its length by at most an absolute constant, since each half uses a unit mesh and there is one extra point. The total masses agree. Integration by parts therefore bounds the error in summing any continuous function of bounded variation by a constant times its variation.

For $`|x|\ge(A+B)/2`$, the logarithm in $`V_i`$ has variation at most $`\log((B+3A)/(B-A))=O_d(1)`$. Hence $`\log|P_i(x)|-V_i(x)=O_d(1)`$ there. For $`|x|\le(A+B)/2`$, truncate the logarithm below $`\log\delta`$. The truncated function has at most two monotone pieces and variation $`O_d(\log R)`$ since $`B/\delta=O_d(R)`$. The continuous integral increases by at most $`\int_0^\delta (4r/\delta)\,dr/r=4`$, since the derivative of $`\sin(\delta u)`$ is at least $`\delta/2`$. Truncation only increases the discrete sum. Thus on this middle interval

```math
\log|P_i(x)|-V_i(x)\le O_d(\log R).
```

At zero we need the error in the other direction. Split $`\log|\sin(\delta u)|`$ into $`\log\delta+\log|u|`$ and $`\log(\sin(\delta u)/(\delta u))`$. The constant cancels, and the last term extends continuously with bounded variation uniformly in $`n,R`$. The absolute values of the noncentral parameters are $`k/2`$, $`1\le k\le 2M`$. Hence Stirling's formula gives

```math
\begin{aligned}
\log|P_i(0)|-V_i(0)
&=\log\lambda+\log((2M)!)-2M\log 2
\\ &\quad -2L(\log L-1)+O(1)
\\ &=-\tfrac12\log R+O_{d,t_1}(1).
\end{aligned}
```

In fact the factorial terms give $`(2M+1/2)\log M-2M+O(1)`$, while $`2L(\log L-1)=(2M+1)\log M-2M+O(1)`$.

### The outer roots

Partition $`[b,1]`$ into $`J`$ consecutive cells $`I`$ of $`\sigma`$-mass one. Take their means $`z_I=\int_I y\,d\sigma(y)`$ and let

```math
P_o(x)=\prod_I (x^2-z_I).
```

The means are interior to distinct cells. At zero, concavity of $`\log y`$ on each cell gives $`\log|P_o(0)|\ge V_o(0)`$. We prove the uniform upper bound

```math
\log|P_o(x)|-V_o(x)\le C_d\qquad(-1\le x\le 1).
```

First, for any interval $`I=[l,r]\subseteq [b,1]`$ of positive length $`h=r-l`$, the density estimate gives

```math
\sigma(I)\asymp_d Nh\sqrt{\frac{1-b/r}{r(1-l)}} .
```

For the lower bound use the right half, where $`1-b/y\ge(1-b/r)/2`$. For the upper bound factor out $`\sqrt{1-b/r}`$, put $`y=l+hu`$, and use $`y\ge ru`$ and $`1-y\ge(1-l)(1-u)`$. The remaining integral of $`1/\sqrt{u(1-u)}`$ is finite.

For nested intervals $`I\subseteq I'=[l',r']\subseteq[b,1]`$, with $`\rho=h/|I'|`$, this yields

```math
c_d\,\rho^{3/2}\le\frac{\sigma(I)}{\sigma(I')}\le C_d\,\rho^{1/2}.
```

Indeed $`(1-b/r)/(1-b/r')`$ lies between $`\rho`$ and one, since $`r-b\ge\rho(r'-b)`$. Both $`r'/r`$ and $`(1-l')/(1-l)`$ lie between one and $`1/\rho`$, and at least one is at most two since $`\max(r,1-l)\ge 1/2`$.

Now fix $`s=x^2`$ and a unit-mass cell $`I`$ of length $`h`$. Write $`a_I=\min_{y\in I}|s-y|`$. If $`a_I\ge h`$, Taylor expansion about $`z_I`$ gives

```math
\log|s-z_I|-\int_I\log|s-y|\,d\sigma(y)
\le \frac{h^2}{2a_I^2}.
```

The linear term integrates to zero by the choice of mean. If $`a_I\lt h`$, the discrete term is at most $`\log(2h)`$. The integral is at least $`\log h-O_d(1)`$, because the mass in $`I\cap(s-uh,s+uh)`$ is $`O_d(\sqrt u)`$ by the upper interval ratio, integrable against $`du/u`$ for $`0\lt u\lt 1`$.

On each side of $`s`$ order the whole cells outwards, treating a cell containing $`s`$ in its interior separately. Up to and including the $`k`$th cell $`I`$, these cells span an interval of mass $`k`$ and length at most $`a_I+h`$. Applying the lower interval ratio to $`I`$ inside that span gives $`h/(a_I+h)\le C_d k^{-2/3}`$. For all sufficiently large $`k`$, this implies $`a_I\ge h`$ and an error at most $`O_d(k^{-4/3})`$. The remaining bounded number of errors cost $`O_d(1)`$ in total. Summing proves the uniform upper bound, including when $`s`$ is outside the outer interval.

### The resulting polynomial

The product $`P_iP_o`$ has degree $`2M+1+2J=N`$. The inner roots have modulus below $`A`$, the outer roots have modulus above $`B`$, and all are simple in $`(-1,1)`$. Where $`|x|\le(A+B)/2`$, the potential deficit of at least $`c_dR`$ absorbs the $`O_d(\log R)`$ upper error of the middle roots. Elsewhere the errors are bounded above by constants. Thus

```math
\begin{aligned}
\log\|P_iP_o\|&\le V_*+O_d(1),
\\ \log|P_i(0)P_o(0)|&\ge V(0)-\tfrac12\log R-O_{d,t_1}(1).
\end{aligned}
```

Since $`V_*-V(0)=K(d)R+O_d(1)`$, the ratio is at least $`c_{d,t_1}R^{-1/2}e^{-K(d)R}`$. For $`n=N+1`$ add a factor $`1-x/y`$ as before. The count was checked at the target degree $`n`$ throughout, and this last factor costs at most three in the norm. This proves the lower bound.

## Source and related work

P. Erdős posed the question for $`d>1`$ on p. 142 of *On the boundedness and unboundedness of polynomials* (1967), <https://static.renyi.hu/~p_erdos/1967-16.pdf#page=8>. The density threshold and two-sided estimates here extend that question. The cotangent factor also occurs in D. Slepian’s prolate matrix asymptotics, <https://doi.org/10.1002/j.1538-7305.1978.tb02104.x>, equations (13) and (58). The argument here treats arbitrary placements meeting the count and matches the factor $`R^{-1/2}`$. For the comparison and the scope of the literature check see <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-symmetric-root-counts/REVIEW.md>.
