# Seven moving vertices with a prescribed origin

This extends the [deletion proof](deletion.md) to the remaining order-seven lifted case, $`h=0`$. In particular,

```math
G_{14}^{(7)}(n)=(1+o(1))(n/7)^7 .
```

Use the same minimum maximizing support and notation. Suppose $`L>1`$. The order-six height-zero bound has already been proved, so the link calculation gives $`x\lt(5/6)^6`$. We keep $`a=7/12`$, $`d=23/125`$ and $`g=33/200`$.

## An enlarged set of blockers

For an eligible $i$ write $P$ for projection onto $`U_i`$. Enlarge the previous $`K_i`$ by including also those other vertices $j$ with

```math
0\ne c_j\in U_i,\qquad \mathop{\mathrm{rank}}(P A_j)=1 .
```

From now on $K,k,u$ use this enlarged set. We claim the following.

* On an edge omitting $i$, $`N\ge2+K/2`$ still holds.
* When $i$ occurs as a nonsink, $`K\ge1`$, and if $`N=2`$ then $`K=2`$.

For the first assertion, the first vertex whose plane is not perpendicular to $`U_i`$ has zero projected center by the order on offsets with origin fixed. It belongs to $`B_i`$ but not the enlarged set. Thus $`K\le N-1`$, giving the assertion for $`N\ge3`$. If $`N=2`$, neither blocker is in the original $`K_i`$ by the [offset restriction](offsets.md#two-kinds-of-blockers). If one is new, the other is first and has zero projected center. Thus every $`c_jc_j^T`$ has zero cross block between the plane and its orthogonal complement. The two plane terms must have canceling cross blocks. Each cross block $`(P A_j)((I-P)A_j)^T`$ has image $`P U_j`$ because $`(I-P)A_j`$ has rank two by pair coverage. The two images would be the same line, contradicting spanning.

For the second assertion suppose $`N=2`$ and $i$ is present as a nonsink. The two projected centers are independent by the scalar matrix argument in [geometric fact 2](deletion.md#geometric-facts), which up to that step also works at fixed mean. Write $j,l$ for the blockers in order. By the [offset computation](offsets.md#two-kinds-of-blockers), $`P A_l=0`$ and $`P U_j\subseteq\mathbb R P c_l`$. Indeed the formula in row $j$ there only sees the later center $`c_l`$ on $`U_i`$. Take a nonzero $`v\in U_i`$ orthogonal to $`c_l`$. Applying the matrix identity to $v$ gives

```math
b_iD_i v-v=b_j c_j(c_j^T v).
```

The right side is nonzero, proving $`c_j\in U_i`$. Hence both count towards $K$.

## A dichotomy for the sink probability

Put $`p=1-x`$ for this section, and define $`\delta=t+m-2`$. The link bound requires

```math
6x^{1/6}-5+\delta\lt0 .
```

We will prove that for each eligible vertex

```math
x\lt d-gt \qquad\text{or}\qquad x\lt b=\frac{319}{2000}.
```

The moment inequalities from the [deletion proof](deletion.md#the-second-moment-of-the-offset-count) give $`k\ge au`$ and $`u\ge p`$. On the event $`Z_i=1`$ we have $`\binom K2\ge K-\mathbf{1}_{K>0}`$. Thus the upper bound $`ku-au^2`$ on the expected number of pairs leaves at most $`ku-au^2-t(u-p)`$ for edges omitting $i$. Also on a present nonsink $`N-2\ge 2-K`$ and $`N-2\ge K-2`$. Consequently

```math
\begin{aligned}
2D&\ge k-tu,\qquad D\ge k(1-u)-tp+au^2,
\\ \delta&\ge t(1-2x)+t|u-2p|+D .
\end{aligned}
```

**First case, $`u\le1`$.** Using $`k\ge au`$ in the second bound gives

```math
\delta\ge t(1-2x)+tp+(a-t)u .
```

For $`t\le a`$ this is at least $`t(1-2x)+ap`$, so the [positive-height numerical argument](deletion.md#positive-height) gives $`x\lt d-gt`$. For $`t\ge a`$ it is at least $`a+t(1-3x)`$. At $`b\le x\le1/3`$ this is at least $a$, which already contradicts the link bound at $b$ and above. For $`1/3\le x\le(5/6)^6`$ even $`a+1-3(5/6)^6`$ suffices at $`1/3`$.

**Second case, $`u\ge1`$ and $`t\le T_*=18/25`$.** Add $`u-1`$ times the first bound for $D$ to the second. This gives

```math
\delta\ge t(1-2x)+t|u-2p|+
\frac{(a-t)u^2+t(u-p)}{2u-1} .
```

For fixed $x,u$ the right side is affine in $t$. At zero it is at least $a$. At $`T_*`$ its minimum in $`u\ge1`$ occurs at $`2p`$. Indeed the derivative of the fraction in $u$ is

```math
\frac{2(a-T_*)u(u-1)+T_*(2p-1)}{(2u-1)^2}
```

and lies between $`-(T_*-a)/2`$ and $`T_*`$. Thus

```math
\delta\ge\min\left(a,\frac{4ap^2}{4p-1}-T_*x\right).
```

Each expression on the right contradicts the link bound at $`x=b`$. This persists up to $`1/2`$, since the derivative of the fraction with respect to $p$ is at most $a$ and $`x^{-5/6}>a+T_*`$.

**Third case, $`u\ge1`$ and $`t\ge T_*`$.** Set $`\phi(y)=(1-y/7)^7`$ on $`[0,7]`$. Delete $i$ and all the vertices counted by $K$ by setting their weights to zero. Maximality and homogeneity give

```math
1-t-(k-tu)\le\Pr(Z_i=0,\ K=0)\le\phi(t+k).
```

Use $`k\ge tu`$ on the right and substitute the resulting improved lower bound for $k$ once more. With $`H(t,u)=1+tu-\phi(t(1+u))`$ this yields

```math
2D\ge k-tu\ge1-t-\phi(H(t,u)).
```

As a function of $u$, $`H(t,u)`$ is increasing with derivative at most $`2t`$. The derivative of $`\phi`$ has magnitude at most one. Thus the term $`t|u-2p|`$ allows replacement of $u$ by $`2p`$ in the resulting lower bound on $`\delta`$. All arguments stay in the stated domain since $`t(1+u)\le t+k\le7`$, $`H(t,u)\le t+k`$ and at $`u=2p`$ both are at most three. We obtain

```math
\delta\ge\tfrac12+t(\tfrac12-2x)-\tfrac12\phi(H(t,2p)).
```

For $`b\le x\le1/4`$ the right side is increasing in $t$. At $`t=T_*`$ its derivative in $x$ is at least $`-4T_*`$, whereas $`x^{-5/6}>4T_*`$. Hence the contradiction to the link bound at $`(b,T_*)`$ holds on this range. For $`1/4\le x\le(5/6)^6`$ simply use $`\delta\ge T_*(1-2x)`$, which suffices already at $`1/4`$ and has derivative $`-2T_*`$. This proves the dichotomy.

## The five-set count with a linear lower bound

Use $`U,S,T,s,q,z,Y,C`$ from [the five-set count](deletion.md#counting-five-sets). We have $`x\lt d`$ for every eligible vertex. Also $`\delta\ge a(1-d)`$ throughout. Indeed in the first case with $`t\le a`$ use $`\delta\ge ap`$. In the remaining cases use the displayed lower bounds that give $`x\lt b`$, evaluated at $b$ since the bounds used there are nonincreasing in $x$ on $`[0,b]`$. Therefore the same available weight bound and count give $`Y\lt CU`$.

Set $`A=267/10`$. For each eligible vertex,

```math
\frac1t+900\frac{d-x}{1-x}\ge A.
```

For $`x\lt b`$ use $`1/t\ge1`$ and check at $b$. For $`x\lt d-gt`$ multiply the bound at $`d-gt`$ by $`t(1-d+gt)`$. The difference is a quadratic with positive leading coefficient $`g(900-A)`$ and discriminant $`-70122879/25000000`$.

For an eligible $j$ let $`y_j`$ be the probability, conditional on incidence, that it is one of the five eligible nonsinks on a good edge. Thus $`y_j\le1-x_j`$, and multiplying the last inequality by $`t_j y_j`$ and summing gives

```math
Y\ge 5A(1-s-q)-900(dU-S).
```

Here $`Y=\sum y_j`$ since the denominator $`t_j`$ cancels its incidence probability. This lower bound exceeds $`CU`$. Indeed subtract $`CU`$ and substitute $`S=1+s`$, $`U=6+s-q`$. The constant term is $`6687/6250`$, and the coefficients of $s$ and $q$ are $`3715177/6250`$ and $`241073/6250`$, all positive. This is the required contradiction.

The rational comparisons are included in the [arithmetic checker](verify.py). The argument does not establish the general-order leading term.
