# The cost of the endpoint condition for an expansive Salem association

Let $`S`$ be the minimal polynomial of a Salem number $`1<\lambda\le2`$. Write $`S(X)=X^d p(X+X^{-1})`$, $`t=\lambda+\lambda^{-1}`$ and $`h=\log\lambda`$. Order the roots of $`p`$ as $`-2<t_1<\cdots<t_{d-1}<2<t_d=t`$. Let $`I(p)`$ be the least positive leading coefficient of an integer polynomial strictly interlacing $`p`$. Let $`q_{\min}(S)`$ be the least positive constant term of a monic expansive integral polynomial $`B`$ of degree $`2d`$ satisfying $`(X-1)S=XB-B^*`$. Then

```math
 I(p)\le q_{\min}(S)-1\le16I(p),                                      \tag{CE1}
```

and, with an absolute implied constant, as $`h\to0`$,

```math
 q_{\min}(S)-1\le \big(4+O(h^{2/3})\big) I(p).                         \tag{CE2}
```

Equality in the lower bound can fail within $`1<\lambda<2`$. We give a degree-twelve example with $`I(p)=1`$ and $`q_{\min}(S)=3`$. Both comparisons retain the dependence on $`I(p)`$.

## An integral first crossing

Write $`F=\mathbb Q(t)`$ and $`R=\mathbb Z[t]`$. The trace dual is $`R^\vee=p'(t)^{-1}R`$. An element $`v=A(t)/p'(t)`$ with $`A\in\mathbb Z[Y]`$ of degree at most $`d-1`$ is totally positive precisely when $`A`$ strictly interlaces $`p`$ with positive leading coefficient. Its trace equals that coefficient, by partial fractions. The [exact expansivity test](matveev-bound-along-the-salem-axis.md#exact-value-of-the-first-cusp-pairing-from-an-expansive-polynomial) identifies $`q_{\min}(S)-1`$ as the minimum trace on the same set subject to the additional inequality

```math
 \mathop{\mathrm{Tr}}_F\frac{v}{2-t}=\frac{A(2)}{p(2)}<-\frac12.         \tag{CE3}
```

This proves the first inequality in (CE1). Fix a totally positive minimizer $`v`$ without the endpoint condition and write $`k=\mathop{\mathrm{Tr}}_F v=I(p)`$ and $`v_i=\sigma_i(v)`$. Such a minimizer exists since $`R^\vee`$ is a lattice, the positive cone has bounded sublevel sets of the trace, and $`1\in R^\vee`$. Set $`T_0=2`$, $`T_1=t`$ and $`T_{n+1}=tT_n-T_{n-1}`$. At a compact place $`t_i=2\cos\theta_i`$ one has $`T_n(t_i)=2\cos(n\theta_i)`$. At the exterior real place $`T_n(t_d)=\lambda^n+\lambda^{-n}`$.

Let $`N`$ be the first positive integer for which $`A_N=\mathop{\mathrm{Tr}}_F(vT_N)>2k`$. This occurs because the exterior summand tends to infinity and the others stay bounded. Take $`w=(2-t)(2-T_N)v\in R^\vee`$. At compact places both factors are positive. Equality $`T_N(t_i)=2`$ would make a conjugate of $`\lambda`$ a root of unity. At the exterior place both factors are negative. Moreover $`\mathop{\mathrm{Tr}}_F(w/(2-t))=2k-A_N`$ is a negative integer, so $`w`$ satisfies (CE3).

Put $`\delta=t_d-2\le1/2`$. Since $`A_{N-1}\le2k`$, including when $`N=1`$, and each compact $`T_{N-1}\ge-2`$, we have $`v_dT_{N-1}(t_d)\le4k-2v_d`$. Thus $`T_N(t_d)\le\lambda T_{N-1}(t_d)`$ bounds the exterior part of the charge by

```math
 \delta v_d(T_N(t_d)-2)\le\delta\big(4\lambda k-(2\lambda+2)v_d\big).
```

The compact charge is at most $`16(k-v_d)`$, giving already the bound $`20k`$. To sharpen it, $`(2+t)v`$ is totally positive and belongs to $`R^\vee`$. Its trace is at least $`k`$ by minimality, so $`A_1\ge-k`$. Therefore the compact charge is at most

```math
 4\sum_{i\lt d}(2-t_i)v_i=4(2k-A_1+\delta v_d)\le12k+4\delta v_d.
```

Adding gives $`\mathop{\mathrm{Tr}}_F w\le(12+4\lambda\delta)k+2\delta(1-\lambda)v_d\le16k`$. This proves (CE1).

## Averaging two integral factors

For positive integers $`j,N`$ put $`w_{j,N}=(2-T_j)(2-T_N)v`$. It is totally positive and belongs to $`R^\vee`$. The polynomial $`C_j(t)=(2-T_j(t))/(2-t)`$ belongs to $`\mathbb Z[t]`$. At compact places and at the exterior place respectively it satisfies

```math
 0\lt C_j(t_i)=\frac{\sin^2(j\theta_i/2)}{\sin^2(\theta_i/2)}\le j^2,
 \qquad C_j(t_d)=\frac{\sinh^2(jh/2)}{\sinh^2(h/2)}\ge j^2.
```

Let $`N_0`$ be least with $`v_d\lambda^{N_0}>4k`$. For every $`N\ge N_0`$, the compact part of $`\mathop{\mathrm{Tr}}_F(C_j(2-T_N)v)`$ is at most $`4j^2(k-v_d)`$ and the exterior part is less than $`-j^2(4k-2v_d)`$. This trace is an integer, since $`C_j(2-T_N)\in R`$, hence is at most $`-1`$. Every $`w_{j,N}`$ used below satisfies (CE3).

Choose $`J=\lceil h^{-2/3}\rceil`$. The Fejér kernel identity

```math
 1+\sum_{j=1}^{J}\left(1-\frac j{J+1}\right)2\cos(j\theta)
 =\frac1{J+1}\left|\sum_{a=0}^{J}e^{ia\theta}\right|^2\ge0
```

implies that at least one $`1\le j\le J`$ has $`\sum_{i<d}v_i T_j(t_i)\ge-2k/J`$. Indeed the weights in the sum add up to $`J/2`$. For this $`j`$,

```math
 \sum_{i\lt d}v_i(2-T_j(t_i))\le(2+2/J)k.
```

Choose $`L=\lceil1/h\rceil`$ and set $`N=N_0+U+V`$, where $`U,V`$ are independent uniform integers from $`0`$ to $`L-1`$. For a fixed compact angle $`\theta`$ the finite geometric sum gives

```math
 |\mathbb E T_N(2\cos\theta)|\le
 2\min\left(1,\frac1{L^2\sin^2(\theta/2)}\right),\qquad
 |(2-2\cos(j\theta))\mathbb E T_N(2\cos\theta)|\le\frac{8j^2}{L^2}.
```

Thus the expected compact charge is at most $`(4+4/J+8J^2/L^2)k`$. At the exterior place, minimality of $`N_0`$ gives $`v_d\lambda^{N_0}\le4\lambda k`$. Since $`N\le N_0+2L-2`$,

```math
 v_d(T_N(t_d)-2)(T_j(t_d)-2)
 \le4k e^{2hL}(2\cosh(jh)-2)=O(kJ^2h^2).
```

Here $`hL`$ stays bounded and $`Jh\to0`$. The total mean charge is at most $`(4+O(h^{2/3}))k`$, and some integer $`N`$ attains at most that mean. This proves (CE2). The only random choices were the two averaging indices, and the conclusion gives one integral numerator satisfying the strict endpoint test.

## A strict discrepancy below two

Take

```math
 p(Y)=Y^6-4Y^5+Y^4+11Y^3-10Y^2-Y+1.
```

The reduction $`\bar p`$ modulo two is irreducible. Indeed $`X^{64}=X`$ modulo $`\bar p`$, and its gcds with $`X^8-X`$ and $`X^4-X`$ are both one. The sign of $`p`$ changes across each of the intervals $`(a/1000,(a+1)/1000)`$ for

```math
 a=-1628,-316,323,1380,1760,2478
```

in increasing order. These give its six real roots, with the last between $`2`$ and $`5/2`$. The polynomial $`X^2-tX+1`$ is irreducible over $`F`$ since its discriminant is negative at a compact real embedding. Hence $`X^6 p(X+1/X)`$ is a degree-twelve Salem polynomial, with $`\lambda\simeq1.97100722<2`$. Two integer interlacers are

```math
 A_1=(Y-2)(Y-1)Y(Y^2-Y-1),\qquad
 A_2=2Y^5-5Y^4-3Y^3+13Y^2-5Y-1.
```

Each has exactly one root in every consecutive gap between roots of $`p`$. This follows by sign changes between the isolating intervals above, or by the rational counts below. Thus $`I(p)=1`$. Since $`p(2)=-1`$ and $`A_2(2)=1`$, the latter witness satisfies (CE3) at leading coefficient two.

Suppose there were a monic interlacer $`A`$ satisfying (CE3). Then $`A(2)>1/2`$. All its roots except possibly the last are in $`(-2,2)`$, and the sign of $`A(2)`$ forces the last root to be less than two as well. Consequently $`X^5 A(X+X^{-1})`$ is a monic integer polynomial all of whose roots have modulus one. By Kronecker, the irreducible factors of $`A`$ are real cyclotomic trace polynomials $`\Psi_q`$, whose roots are the distinct values $`2\cos(2\pi j/q)`$ for $`(j,q)=1`$. The endpoints $`\pm2`$ are unavailable, so $`q\ge3`$ and $`\phi(q)/2\le5`$, whence $`q\le200`$ by $`\phi(q)\ge\sqrt{q/2}`$. The latter inequality follows prime power by prime power, with only the factor for two possibly contributing a loss of $`\sqrt2`$.

Number the five gaps from left to right. The table lists every $`q`$ with all roots of $`\Psi_q`$ in distinct gaps.

| $`q`$ | Occupied gaps |
| --- | --- |
| 3 | 1 |
| 4 | 2 |
| 5 | 1, 3 |
| 6 | 3 |
| 8 | 1, 4 |
| 10 | 1, 4 |
| 14 | 1, 3, 5 |

For an exact computation of the table, the possible orders are $`3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,22,24,30`$. For each, write $`\Phi_q(X)=\sum c_iX^i`$ with degree $`2r`$ and compute $`\Psi_q(Y)=c_r+\sum_{i=1}^r c_{r+i}T_i(Y)`$. For each of these polynomials the six isolating intervals for $`p`$ contain no root. Sturm counts between consecutive isolators give the table after discarding polynomials with a missing or repeated placement. The following PARI/GP code reproduces the calculation with rational endpoints.

```gp
left=[-1628,-316,323,1380,1760,2478]/1000;
right=left+vector(6,i,1/1000);
T=vector(6);T[1]=2;T[2]=y;for(i=3,6,T[i]=y*T[i-1]-T[i-2]);
realcycl(q)={my(H=polcyclo(q,x),a=poldegree(H)/2);polcoef(H,a)+sum(i=1,a,polcoef(H,a+i)*T[i+1])}
slots(A)={if(sum(i=1,6,polsturm(A,[left[i],right[i]])),error("overlapping isolator"));vector(5,i,polsturm(A,[right[i],left[i+1]]))}
for(q=3,200,if(eulerphi(q)<=10,A=realcycl(q);z=slots(A);if(vecsum(z)==poldegree(A) && vecmax(z)<=1,print(q," ",z))));
```

Gap four requires order eight or ten and gap five requires order fourteen. Both required factors occupy gap one, contradicting strict interlacing. Thus $`q_{\min}(S)-1=2>I(p)`$ for this Salem number.
