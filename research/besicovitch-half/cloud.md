# Stability near the one-stable trapezoid

Consider the model problem on [page 4 of De Lellis, Glaudo, Massaccesi and Vittone](https://arxiv.org/pdf/2404.17536v2#page=4). We use their [trapezoid](https://arxiv.org/pdf/2404.17536v2#page=30) and the notation and winning criterion of the [four-point note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/besicovitch-half/cycle.md). This is a local result. No bound for configurations outside this neighbourhood is asserted.

Let $`c_0`$ be the real zero of $`4t^3-8t^2+6t-3`$, and put

```math
k=2c_0-1,\qquad b_0=2-c_0,\qquad u_0=c_0^2-1,\qquad a_0=u_0/b_0 .
```

The trapezoid has vertices

```math
A_0=O,\quad B_0=(b_0,0),\quad C_0=(b_0+r,t),\quad D_0=(-r,t),
\qquad r=(a_0-b_0)/2,\quad t=\sqrt{1-r^2}.
```

The legs have length one, and $`|C_0|=|B_0-D_0|=c_0`$. In particular $`C_0/c_0`$ is a unit vector. Write $`n=C_0/c_0`$ and $`e_1=(1,0)`$, so that $`D_0=c_0 n-a_0e_1`$.

**Claim.** There is a fixed $`\varepsilon>0`$ with the following property for all $`c>c_0`$. Suppose $`P`$ contains a compact set $`\mathcal A`$ lying within $`\varepsilon`$ of $`O`$, with $`O\in\mathcal A`$. For each $`A\in\mathcal A`$ there are $`D,B,C\in P`$, within $`\varepsilon`$ of $`D_0,B_0,C_0`$ respectively, and $`A'\in\mathcal A`$, such that

```math
|A-D|\le1,\quad |D-B|\ge c,\quad |B-C|\le1,\quad |C-A'|\ge c.
\tag{1}
```

Then $`P`$ has a winning packing for $`c`$ with origin $`O`$.

In particular this applies to any compact one-stable set contained in the four small closed disks and containing the origin. Indeed a witness pair in the unit disk about $`A`$ with separation at least $`c`$ must come from the disks about $`D_0,B_0`$ since the other choices are excluded with positive margins at the trapezoid. Apply the same observation at $`B`$ to get $`C,A'`$. The witnesses need not be consistent with a single choice of four representatives.

## Two packing inequalities

Assume there is no winning packing and write

```math
a=|C-D|,\quad b=|A-B|,\quad d=|B-D|,\quad e=|C-A|.
```

For any further $`A^*\in\mathcal A`$ set $`b^*=|A^*-B|`$. Then

```math
k(a+b)<d+e,\qquad
k(a+b^*)+b^*<1+|C|+|D| .
\tag{2}
```

These are local forms of the two four-point tests. For the first, take the sums of radii at $`A,B`$ and $`C,D`$ equal to $`b,a`$ respectively. Also take the sums at $`A,C`$ and $`A,D`$ equal to $`(a+b+d-e)/2`$ and $`(a+b)/2`$ respectively. At the trapezoid the radii are $`b_0/2,b_0/2,a_0/2,a_0/2`$. The two prescribed edge sums are exact and every other disjointness constraint and every unit cap is strict. The largest diameter terms occur only at the two diagonals, strictly above the others. The same facts persist in a neighbourhood because we keep the equality constraints exact. Both diagonal terms equal $`(a+b+d+e)/2`$. Absence of a win, and $`c>c_0`$, give the first strict inequality.

For the second use $`A^*,B,C,D`$. Take radii $`b^*/2,b^*/2,(a+|D|-|C|)/2,(a+|C|-|D|)/2`$. At the trapezoid the last two radii lie respectively in $`(0.31,0.33)`$ and $`(0.60,0.61)`$. The unused disjointness constraints and the caps are again strict. The two largest radial terms are those at $`C,D`$, both $`(a+|C|+|D|)/2`$. They strictly exceed the other two at the trapezoid and still do so in a neighbourhood. This proves the second inequality.

## An inequality for two successive choices

Put

```math
\lambda=k(a_0/b_0-1),\qquad
F(d,e)=2\sqrt{k(k+\lambda)(de-1)} .
```

We have $`0<\lambda<1`$. By (1) and Ptolemy's inequality, $`ab\ge de-1`$, so $`k(a+b)+\lambda b\ge F(d,e)`$. Combine the two inequalities (2) with weights $`1-\lambda,\lambda`$. The result is

```math
F(d,e)-e-(1-\lambda)d-2\lambda
<
\lambda\bigl(|C|-e+|D|-1+(k+1)(b-b^*)\bigr).
\tag{3}
```

The expression on the left vanishes at $`d=e=c_0`$ since $`k(a_0+b_0)=2c_0`$ by the cubic. Its derivative in $`e`$ there is $`H_0=kc_0/b_0-1>0`$, and in $`d`$ it is $`H_0+\lambda`$. Since $`d>c_0`$, the left side is bounded below by $`H(e-c_0)`$, where $`H`$ is the divided difference in the second variable at $`(c_0,e)`$ and $`(c_0,c_0)`$. Use the derivative at equality. In particular $`H\to H_0`$.

For a point $`Y`$ away from the disk at the origin, set

```math
v(Y;X,Z)=\frac{2Y-X-Z}{|Y-X|+|Y-Z|}.
```

Then $`|Y-X|-|Y-Z|=v(Y;X,Z)\cdot(Z-X)`$. Define

```math
u=v(C;A,A'),\quad v=v(C;O,A)+v(D;O,A),\quad w=v(B;A^*,A).
```

We have $`e-c_0>|C-A|-|C-A'|=u\cdot(A'-A)`$ and $`|D|-1\le|D|-|D-A|`$. Substitution in (3) gives, with $`\rho=\lambda/H`$ and $`\gamma=(k+1)\rho`$,

```math
u\cdot A'<(u+\rho v)\cdot A+\gamma w\cdot(A^*-A).
\tag{4}
```

As the neighbourhood shrinks the three vectors $`u,v,w`$ converge uniformly to $`n,(1+c_0)n-a_0e_1,e_1`$ respectively. The coefficients $`\rho,\gamma`$ tend to $`\rho_0=\lambda/H_0,\gamma_0=(k+1)\rho_0`$.

## Two minima

Use the two independent linear forms

```math
P(X)=(n-\tau e_1)\cdot X,\qquad Q(X)=(e_1+\tau n)\cdot X
```

for a small fixed $`\tau>0`$. Write $`p,q`$ for their respective minima on $`\mathcal A`$, so $`p,q\le0`$. For each vector $`z`$, define $`z_P,z_Q`$ by $`z\cdot X=z_P P(X)+z_Q Q(X)`$. Set $`L=u+\rho v`$.

For small positive $`\tau`$, followed by a sufficiently small neighbourhood, we have

```math
u_P,u_Q>0,\quad L_P>u_P,\quad L_Q<0,\quad
w_P<0,\quad w_Q>0,
```

and

```math
\frac{u_Q-L_Q}{L_P-u_P}<\frac12,\qquad
\frac{\gamma w_Q-u_Q}{u_P-\gamma w_P}>\frac12 .
\tag{5}
```

Here is a check of the strict comparisons. At the trapezoid the coefficients of $`n`$ are $`(1,\tau)/(1+\tau^2)`$ and those of $`e_1`$ are $`(-\tau,1)/(1+\tau^2)`$. As $`\tau\downarrow0`$ the ratios in (5) tend to $`a_0/(1+c_0)`$ and $`\gamma_0`$. The first is less than $`0.41`$ and the second exceeds $`0.6`$. Indeed $`1.287<c_0<1.288`$ by substitution, implying $`0.92<a_0<0.926`$, $`0.45<\lambda<0.48`$ and $`1.84<H_0<1.86`$. All required signs and ratios persist by continuity with this choice of order.

Choose $`A`$ minimizing $`P`$ and take $`A^*=A`$. Inequality (4) yields

```math
u_Pp+u_Qq\le u\cdot A'<L\cdot A\le L_Pp+L_Qq.
```

By (5) and $`q\le0`$ this implies $`p>q/2`$. Next choose $`A=O`$ and $`A^*`$ minimizing $`Q`$. This uses new witnesses in (1) and hence possibly different coefficients, all obeying the same strict bounds. Now (4) gives

```math
u_Pp+u_Qq\le u\cdot A'<\gamma w\cdot A^*
\le\gamma(w_Pp+w_Qq).
```

By (5) we obtain $`p<q/2`$. This contradiction proves the claim.
