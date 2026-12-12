# Moving the two moment densities near the equal-step point

This note supplies the density estimates for [the low coefficients](LOW.md). Use [the angular variables of the interior proof](BULK.md#the-integral). For $`r\ge0`$ small the law of $X_r$ on $[0,1]$ has density $w_r$. Write $`s=\sqrt{1+r}`$, $`b=1/2`$ or 1 for little Domb or Domb, respectively. Define

```math
 p=\begin{cases}1/9&(L),\\1/4&(D),\end{cases}\qquad
 d(u)=\begin{cases}|u-p|&(L),\\ \min(|u-p|,\sqrt u)&(D).\end{cases}
```

We prove two facts.

* Uniformly for small positive $r$, the density is bounded below by a positive constant on $[0,3/4]$. The mass of an interval of length $l$ is $`O(l\log(e/l))`$.
* Put $`y=r e^z`$, with $z$ in a small fixed neighborhood of the imaginary segment $`[-i\pi,i\pi]`$, and $`C(y)=(\sqrt{1+y}+b)^2`$. There are maps $T_z(u)$ and weights $W_z(u)$ holomorphic in $z$ almost everywhere in $u$ such that for all integers $`n\ge0`$

```math
 4^{-n}H_n(1+y)= C(y)^n\int_0^1 T_z(u)^n W_z(u) w_r(u)\,du . \tag{1}
```

Here $T_0(u)=u$, $W_0(u)=1$. For fixed sufficiently large $K$ and $`a(u)=\min(1,Kr/d(u))`$ we have

```math
 |W_z(u)-1|\le C_0 a(u).
 \tag{2}
```

The displacement $`T_z(u)-u`$ is supported on $`|u-p|\le Kr`$ and, only for Domb, $`\sqrt u\le Kr`$. It has bounded derivative in $u$, and magnitude at most $C_0r$ near $p$ and $C_0 u$ near zero. All constants are uniform as $`r\downarrow0`$. Only $z$ close to the indicated segment is used. There is no need for the changes of variables themselves to be periodic in its imaginary part.

## Regular levels and the positive critical values

The nonzero critical points and their nondegeneracy are described in [the interior proof](BULK.md#critical-values). Near $s=1$, in addition to the maximum 1 there is a pair of positive critical values near $p$,

```math
 p_1(y)=\frac{b^2}{(\sqrt{1+y}+b)^2},\qquad
 p_2(y)=\begin{cases}
 (\sqrt{1+y}-b)^2/(\sqrt{1+y}+b)^2 &(L),
 \\ (1+y)/(\sqrt{1+y}+b)^2 &(D).
 \end{cases}
```

Their difference has a simple zero at $y=0$. Domb also has a critical value approaching zero, treated below. On compact subsets of the regular positive levels the density is real analytic in $r,u$ near $r=0$. At the maximum it is $`(1-u)^{j/2-1}`$ times a positive analytic factor, with $j=2$ for $L$ and $j=3$ for $D$.

Near $p$ the density is a sum of an analytic function and contributions with analytic coefficients multiplying

```math
 \log|u-p_i(r)|\quad(L),\qquad
 \sqrt{(\pm(u-p_i(r)))_+}\quad(D),\qquad i=1,2.
 \tag{3}
```

Here $`t_+=\max(t,0)`$. For $L$ each log coefficient is strictly negative in a sufficiently small neighborhood. There are regular points at each interior level near $p$. For example vary the relative angle with two positive summand lengths strictly below their available maxima in the Domb case. In the little Domb case keep the second length fixed and choose the first strictly between zero and one at $s=1$. At length $b$ the triangle inequalities can be made strict in each case. The same argument at any target length in $`(0,s+b)`$ gives strict positivity at regular interior levels.

Here are details of these analytic assertions. Use the parameter-dependent quadratic coordinates from [the angle construction](BULK.md#lifting-to-the-angles), with a fixed linear normalization making the diagonal entries signs. Remove small disjoint coordinate balls around the critical points at the level in question. In the remaining region the level is regular and transverse to the boundaries. Its density is analytic in the level and parameter. For an explicit justification, extend the reference level a short distance into the removed balls and solve for each nearby level along the original normal direction. The implicit function theorem gives analytic dependence and a nonvanishing level derivative, uniformly by compactness. These coordinates cover the nearby region by compactness and local uniqueness. Where a moving boundary is present, use the signed difference of squared radius from the prescribed radius as a collar coordinate on the reference level. It has nonzero differential there. Local analytic coordinates along this collar can be obtained by following its normalized gradient, so the derivative of the collar coordinate is one. On the displaced level the new boundary is an analytic graph in the collar by transversality. Translate the old collar coordinate by the graph displacement times a smooth cutoff of the **old** coordinate, one near the boundary and zero off the collar. The new integral is over a fixed compact region, with density and Jacobian analytic in the parameters on a common neighborhood. Any smooth partition used for integration is on this fixed region. This proves the asserted analytic dependence and also applies with no boundary.

For a maximum use polar coordinates and average the analytic volume element over the sphere. Odd powers vanish, giving the stated factor. At the intermediate positive levels near $p$ there is one step pointing against all the others when the resultant is chosen positive. The quadratic form in the interior proof has one positive and $j-1$ negative directions on the quotient. Indeed on the hyperplane where the signed weighted sum of angle increments vanishes it is minus a positive multiple of the signed diagonal form, and the removed common direction has positive signed norm. In squared radii $R,S$ on these two spaces the density integral uses

```math
 R^{-1/2} S^{(j-3)/2} B(R,S,r)\,dR\,dS,
 \qquad R+S\le h,\qquad u-p_i(r)=R-S.
```

The analytic factor $B$ is positive near the origin by spherical averaging. For $j=3$ integrate in $R$ from $`\max(0,u-p_i)`$ to $`(h+u-p_i)/2`$, yielding (3). For $j=2$ the variable $`v=R+S`$ instead gives a positive analytic numerator over $`\sqrt{v^2-(u-p_i)^2}`$ integrated from $`|u-p_i|`$ to $h$.

We will repeatedly use that integration from $|q|$ to $l$ of an analytic numerator in $v$ over $`\sqrt{v^2-q^2}`$ gives an analytic function plus an analytic multiple of $`\log|q|`$. Here the numerator extends to a disk of radius larger than $l$, and $l$ may vary analytically near a positive value. Indeed for numerator $v^n$ the integrals satisfy

```math
 I_0=\log(l+\sqrt{l^2-q^2})-\log|q|,
 \qquad I_1=\sqrt{l^2-q^2},\qquad
 nI_n=l^{n-1}\sqrt{l^2-q^2}+(n-1)q^2 I_{n-2}\quad(n\ge2).
```

The recurrence bounds both analytic parts by $O(L^n)$ for any $L$ strictly between the upper limit and the radius after shrinking the parameter neighborhood. Hence power series integration is valid and the log coefficient at zero is minus the numerator there. This proves (3).

For little Domb the zero level is handled by the two Cartesian components of the sum. Their differential has rank two at zero since $`|\cos\beta|=b/s\in(0,1)`$ there. Inverse coordinates and circular averaging give a positive analytic density in $u$ near zero.

## Domb near zero

We give details because an additional critical value approaches this endpoint. Put $`D=(1+s)\sqrt u`$ in this section, and $`\lambda=s-1`$. The two independent planar summands before normalization have area densities $`1/(\pi^2 R\sqrt{a^2-R^2})`$ at radius $R\lt a$, for $a=s,1$, by the cosine law of their radii. Convolve at distance $D$ using elliptic coordinates with foci zero and $D$. In complex notation the integration variable is $`(D/2)(1+\cosh(\xi+i\theta))`$, $`\xi\gt0`$, $`0\le\theta\lt2\pi`$. This covers the plane once off a null set by the exterior inverse of the Joukowski map. With $`R=D\cosh\xi`$ and $`v=\cos\theta`$ the radii are $`(R+Dv)/2`$ and $`(R-Dv)/2`$, and the Jacobian in $`\xi,\theta`$ is their product. Thus for $D$ small and positive,

```math
 w_r(u)=\frac{8(1+s)^2}{\pi^3}
 \int_{-1}^1\frac{dv}{\sqrt{1-v^2}}
 \int_D^{s+1-|\lambda-Dv|}
 \frac{dR}{\sqrt{R^2-D^2}\sqrt{4s^2-(R+Dv)^2}\sqrt{4-(R-Dv)^2}} .
 \tag{4}
```

The prefactor includes the conversion from area density to density of normalized squared radius. Split at $R=1$. The first part has the log representation above with $q=D$. For the second set $`t=s+1-R`$. The two factors vanishing at the upper end give $`\sqrt{t^2-(\lambda-Dv)^2}`$ and the remaining factors are regular. The upper limit in $t$ is $s$. At $s=1,D=0$ the other factors are analytic for $`|t|\lt2`$, so the required disk exists uniformly. The same is true for the first part in $R$.

Consequently $w_r$ is an arcsine average in $v$ of

```math
 B_0(s,D,v)+B_1(s,D,v)\log D
       +B_2(s,D,v)\log|\lambda-Dv|, \tag{5}
```

where the coefficients are analytic for $s$ near one, $D$ small and $v$ in a fixed complex neighborhood of $[-1,1]$. Both log coefficients are strictly negative there on the real slice, by (4) and the log calculation at $s=1,D=0$. In particular the density is bounded below near zero. Its upper bound is $`O(1+|\log D|)`$ since $`\int |\log|\lambda/D-v||\,d\alpha_*(v)`$ is bounded for $`0\le\lambda/D\le2`$ with $`d\alpha_*=dv/(\pi\sqrt{1-v^2})`$, and for $`\lambda/D\gt2`$ the absolute value of the last log in (5) is at most $`|\log D|+O(1)`$. The bounded integral follows by the cosine substitution or by the $`O(\sqrt l)`$ mass of intervals of length $l$. Together with (3) this proves the two real density bounds stated at the start.

We also need a continuation rule in the region $`0\le\lambda/D\le1`$. The arcsine average of $`B_2\log|\lambda-Dv|`$ equals the average of $`B_2\log D`$ plus an analytic function of $`s,D,\lambda/D`$ on a neighborhood of this region. To see this, put $`v=\cos\theta`$ and expand $B_2$ in its cosine series. The coefficients decay uniformly exponentially by contour shift in a fixed strip. The arcsine averages of $`\log|x-v|`$ against $`\cos(n\theta)`$ for $`x\in[-1,1]`$ are $`-\log2`$ for $n=0$ and $`-T_n(x)/n`$ for $`n\ge1`$, with $T_n$ the Chebyshev polynomial. This follows by factoring the cosine difference and expanding $`\log|1-\rho e^{it}|`$ before $`\rho\uparrow1`$. The logarithmic singularities are integrable and $`|1-\rho e^{it}|^2\ge\rho|1-e^{it}|^2`$ gives domination. On a small complex ellipse around the interval the Chebyshev growth is slower than the coefficient decay. This proves the continuation rule.

## The changes of variables

Write $`z=i\theta`$ with a small complex neighborhood allowed. At the interior pair put

```math
 L(z)=\log\frac{p_2(y)-p_1(y)}{p_2(r)-p_1(r)},\qquad
 b_z=p_1(y)-p-e^{L(z)}(p_1(r)-p).
```

The branch starting at zero has $`L(z)=z+O(r)`$ and $`b_z=O(r^2)`$ by the simple zero. Let $\chi$ be a fixed smooth function of $`(u-p)/(Kr)`$, one on $[-1/2,1/2]$ in that argument and zero off $[-1,1]$. Use the map

```math
 T_z(u)=p+(u-p)e^{\chi L(z)}+\chi b_z .
 \tag{6}
```

On the inner interval the two differences from the corresponding critical values are multiplied exactly by $`e^{L(z)}`$. On the transition region $`|u-p|\ge Kr/2`$ the other terms in $`T_z(u)-p_i(y)`$ are uniformly small relative to $`(u-p)e^{\chi L(z)}`$ for large fixed $K$. The ratios of differences from the critical values therefore have bounded logarithms continued from $z=0$, for instance by factoring out $`e^{\chi L(z)}`$ before taking logs. Off this neighborhood the map is the identity.

For Domb only, also put $`p_0(y)=((\sqrt{1+y}-1)/(\sqrt{1+y}+1))^2`$. In the disjoint region $`\sqrt u\le Kr`$ replace the identity by

```math
 T_z(u)=u\exp\left(\chi_0\log\frac{p_0(y)}{p_0(r)}\right), \tag{7}
```

where $\chi_0$ is one for $`\sqrt u/(Kr)\le1/2`$ and zero from one onwards, with a fixed smooth transition as a function of that ratio. This log equals $`2z+O(r)`$. The stated derivative and displacement bounds follow from (6) and (7). For small real $z$ these are increasing maps fixing the two endpoints, since the derivatives are $`1+O(|z|)`$.

For those real $z$, (1) holds with

```math
 W_z(u)=T'_z(u)\,w_y(T_z(u))/w_r(u)
```

where the prime is the spatial derivative. Continue this expression using the local formulas above. Near $p$ use (3), with the branch prescribed at the old point. A logarithm changes by the continued log of the difference ratio, and an active square root is multiplied by the square root of that ratio. The change in analytic coefficients is $O(r)$. Near a logarithmic singularity the denominator dominates one plus the absolute logs by negativity of their coefficients and the positive lower bound. Thus the weight stays bounded on the moved region. Outside it the difference ratios are $`1+O(r/|u-p|)`$ and (2) follows there as well.

In (7) where $`\chi_0=1`$, the new $D$ and $\lambda$ are multiplied by the same factor $`(\sqrt{1+y}-1)/(s-1)`$ with bounded logarithm. Continue (5) by adding this logarithm to both logs inside the integral. The possible zero for one $v$ does not affect the integral. The denominator controls the absolute log integrals by the strict negative signs of the two coefficients for small $D$. On the transition and farther out where $D$ is still small, $`\lambda/D`$ stays uniformly small in modulus throughout continuation by the choice of $K$. Use the analytic rule following (5). The log of $D$ changes by a bounded amount, and the weight stays bounded. Outside the support of (7) the change in the ratio $`\lambda/D`$ is $`O(r/\sqrt u)`$ and the change in $`\log D`$ is $O(r)$. These give (2).

At regular levels and the maximum (2) follows directly from analytic dependence, cancelling the fixed power of $1-u$ at the maximum. All choices hold in a common neighborhood of the segment, uniformly for small $r$. On overlaps we use continuation of the same germ, or simply choose one applicable formula for each original $u$. Boundedness allows integration of the holomorphic functions in (1). Identity from real small $z$ proves the formula on the whole segment.
