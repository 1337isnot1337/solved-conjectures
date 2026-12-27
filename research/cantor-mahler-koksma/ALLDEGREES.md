# Prescribing unequal approximation exponents in every degree

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3312)

We use the notation of the [finite-degree proof](https://github.com/1337isnot1337/solved-conjectures/blob/13f37892cc9d12932eb48605bf116eaaacfb5b85/research/cantor-mahler-koksma/README.md). In particular, the base $`b`$, digit set $`\mathcal A`$ and integer $`c`$ satisfy its condition (1). Put $`s=\log|\mathcal A|/\log b`$.

**Theorem.** Fix $`0<u\le1/2`$. Let $`V_k`$ and $`\Delta_k`$ be finite real numbers satisfying

```math
 V_k\ge\frac{4096\,k^3}{u s}\quad(k\ge1),\qquad
 \Delta_1=0,\qquad 0\le\frac{k\Delta_k}{k-1}<\frac{2}{1+u}
 \quad(k\ge2).
 \tag{1}
```

There is a set $`E\subset K`$ of transcendental numbers with Hausdorff dimension zero and packing dimension $`s`$ such that every $`\xi\in E`$ satisfies, for all $`k\ge1`$,

```math
 \begin{aligned}
 e_k^*(\xi)&=V_k, & e_k(\xi)&=V_k+\Delta_k,
 \\ w_k^*(\xi)&=\max_{i\le k}V_i, &
 w_k(\xi)&=\max_{i\le k}(V_i+\Delta_i).
 \end{aligned}
 \tag{2}
```

For instance on the middle-third set we may take $`u=1/4`$, $`V_k=30000\,k^3`$ and $`\Delta_k=3(k-1)/(2k)`$ in every degree. The ordinary exponents then differ in every degree above one. This gives a restricted-digit version of the two-sequence problem described by [Amou and Bugeaud, pp. 86–87](https://ems.press/content/book-chapter-files/27394#page=8). Our bound on the gaps allows values above the range $`[0,(k-1)/k]`$ in the classical simultaneous prescription theorem of R. C. Baker. We require a larger lower bound on the exponents.

There are two difficulties with passing to infinitely many degrees. When approximating in high degree, we need a bound for polynomials of lower degree that is uniform in the degree of the approximant. When approximating in low degree, the next digits must protect the point from unintended very good approximations of much higher degree. We handle these by a determinant and a count of excluded digit strings, respectively.

## 1. A bound for binomial radicals

The estimate is a fixed-order form of the binomial Hermite–Padé argument. See [Long, Section 2](https://hexagonmath.org/pdf/2612.06191v1#page=2), which credits [Anand, Sections 2–3](https://doi.org/10.5281/zenodo.25315530). Here a Vandermonde calculation suffices because the order can be bounded before the degree cutoff increases.

Fix positive integers $`m<k`$ and $`a`$. For $`q`$ a large integer write $`\theta=(1+a/q)^{1/k}`$. For every fixed positive integer $`N`$ and every nonzero integer vector $`v=(v_0,\ldots,v_m)`$,

```math
 1\le C_{m,k,a,N}\left(
   q^{mN}\left|\sum_{i=0}^m v_i\theta^i\right|
       +\|v\|_\infty q^{-N}\right).
 \tag{3}
```

To see this, for each $`j=0,\ldots,m`$ construct a row of integer polynomials $`P_{ji}(z)`$ of degree at most $`N`$, at most $`N-1`$ for $`i\ne j`$, with

```math
 \sum_{i=0}^m P_{ji}(z)(1+az)^{i/k}=O(z^{(m+1)N})
 \quad(z\to0).
```

There are $`(m+1)N+1`$ unknown coefficients and $`(m+1)N`$ homogeneous rational conditions, so a nonzero row exists. Its diagonal entry has degree exactly $`N`$. Otherwise, in the variable $`t=1+az`$ we have a combination of the $`(m+1)N`$ distinct powers $`t^{l+i/k}`$ with $`0\le l<N`$ and $`0\le i\le m`$ vanishing to that order at $`1`$. The matrix of derivatives of orders zero through $`(m+1)N-1`$ is invertible. Its rows are evaluations of the monic falling factorials at the exponents, with determinant a Vandermonde product. This would make the row zero.

The determinant of $`P`$ has degree $`(m+1)N`$ by its diagonal term. Replacing the first column by the above row sums leaves the determinant unchanged and shows that it is a nonzero constant times $`z^{(m+1)N}`$. Thus the integer matrix $`q^N P(1/q)`$ is nonsingular. Choose $`m`$ of its rows that together with $`v`$ are independent. Their determinant with $`v`$ has modulus at least one. Make the same column replacement with the powers of $`\theta`$ and expand in that column. Each auxiliary row has entries $`O(q^N)`$ and replaced entry $`O(q^{-mN})`$, giving (3).

## 2. One stage

Here we first work with fixed degrees. At the end we let the degrees grow sufficiently slowly. At a stage of degree $`k`$ use $`X=b^x`$, with $`x`$ large, and a reduced rational $`r=P/Q\in[0,1]`$ satisfying

```math
 Q=b^t m_0,\qquad t=ux+O_k(1),\qquad m_0\mid M_k,
 \qquad \gcd(M_k,b)=1 .
 \tag{4}
```

The integer $`M_k`$ will be fixed for each degree. Put $`A_1=u`$, $`s_1=0`$ and take $`\alpha=r`$ for $`k=1`$. For $`k\ge2`$ write $`d=k\Delta_k/(k-1)`$ and choose

```math
 (\delta,A_k,s_k)=
 \begin{cases}
 (1-d,k,d)& (d<1),
 \\ (2-(1+u)d,k(1+u),(1+u)d)&(d\ge1).
 \end{cases}
```

Thus $`0<\delta\le1`$ and $`(k-1)s_k=A_k\Delta_k`$. Take the prime $`\ell`$ and integer $`a`$ of Section 2 of the finite-degree proof for this $`k`$. Choose integers

```math
 y=(\delta/k)x+O_k(1),\quad z=(1-1/k)\delta x+O_k(1),
 \qquad \ell(\ell-1)\mid y .
```

Use

```math
 Y=b^y,\quad q=Y^k,\quad B=1+b^z,\quad
 Z=(Y^k+a)^{1/k}=Y\theta,\qquad
 \alpha=r+\begin{cases}
 cB(Z-Y)/X &(d<1),
 \\ c/(X-BZ)&(d\ge1).
 \end{cases}
 \tag{5}
```

The extra factor $`B`$ lets us keep $`q\asymp_k X^\delta`$ while $`BY\asymp_k X^\delta`$ as well. It is a unit at every prime dividing $`b`$. In the second case $`\delta<1`$.

Write $`F`$ for the primitive minimal polynomial of $`\alpha`$. It has degree $`k`$, leading coefficient of modulus comparable to $`X^{A_k}`$ and height comparable to $`X^{A_k}`$. Its roots are bounded, and every other conjugate is at distance comparable to $`X^{-s_k}`$ from $`\alpha`$. Indeed in the first row the polynomial in the finite-degree proof uses $`cB`$ in place of $`c`$. Its leading coefficient is still $`(M_k X)^k`$ and its constant coefficient has eventually the valuation of $`(M_k c)^k a`$ at every prime dividing $`b`$. In the second row the polynomial is

```math
 (X(QT-P)-cQ)^k-B^k(Y^k+a)(QT-P)^k.
```

The content still divides $`c^k Q^{2k}`$ and the valuation of the constant coefficient at each prime dividing $`b`$ is eventually that of $`a`$. The conjugate distances are comparable to $`BY/X`$ or $`BY/X^2`$, respectively, by replacing $`Z`$ by $`\zeta Z`$. This proves the assertions, including at $`d=0`$.

Set $`R_k=A_k(V_k+1)`$. We will arrange at this stage that

```math
 |\xi-\alpha|\asymp b^{-a_j},\qquad
 a_j=R_k x-\sqrt{x}+O_k(1)
 \tag{6}
```

for the stage index $`j`$. As in (12) of the finite-degree proof this gives the desired lower bounds, and the exact exponents of these particular approximations, as each fixed degree recurs.

## 3. The first range of heights

For the test degree $`m\ge1`$ put

```math
 \eta_m=\frac{us}{16(m+1)},\qquad
 \eta_m V_m\ge128m^2 .
```

Let $`G`$ be a primitive irreducible polynomial of degree $`m`$ and height $`H`$. First suppose that

```math
 k\ge m\quad\text{or}\quad V_k\ge4m.
 \tag{7}
```

We treat the range

```math
 X^{\eta_m}\le H\lt X^{R_k/(4(m+1))}.
 \tag{8}
```

We claim that for $`G\ne\pm F`$ and all sufficiently large $`x`$, (6) forces

```math
 |G(\xi)|>H^{-V_m},\qquad
 |\xi-\gamma|>H^{-V_m-1}\quad\text{for every real root }\gamma\text{ of }G.
 \tag{9}
```

**When $`k\le m`$.** We have $`V_k\ge4m`$ by (7) and (1). The resultant as in the finite-degree proof gives

```math
 |G(\alpha)|\gg_{k,m} X^{-mA_k}H^{1-k}.
```

The error $`O_m(H X^{-R_k+1})`$ from (6) is negligible, since $`mA_k\le R_k/4`$ and $`H^k\le X^{R_k/4}`$.

**When $`k>m`$.** A direct resultant would have the unwanted factor $`H^{1-k}`$. Instead, write $`\alpha=L(\theta)/J(\theta)`$ using integer linear polynomials

```math
 (L(T),J(T))=
 \begin{cases}
 (PX+cBQY(T-1),QX)&(d<1),
 \\ (P(X-BYT)+cQ,Q(X-BYT))&(d\ge1).
 \end{cases}
```

Their coefficients and $`|J(\theta)|`$ are $`O_k(X^3)`$ by (4) and (5). Expanding

```math
 J(T)^m G(L(T)/J(T))=\sum_{i=0}^m v_i T^i
```

gives a nonzero integer vector with $`\|v\|_\infty\ll_{k,m} H X^{3m}`$. Choose the least positive $`N`$ with $`q^N\ge H X^{3m+1}`$. In (8) this $`N`$ stays bounded for fixed $`k,m`$ since $`q\asymp_k X^\delta`$ and $`\delta>0`$. Thus the constants in (3) can be bounded independently of $`x,H`$. The second term there is negligible. Using $`q\le X^2`$ for large $`x`$ gives

```math
 |G(\alpha)|\gg_{k,m} X^{-3m} q^{-mN}
       \ge X^{-3m^2-6m} H^{-m}.
```

Again the perturbation in (6) is negligible since $`H^{m+1}\le X^{R_k/4}`$ and $`R_k>100m^2`$ in this case.

In both cases $`|G(\xi)|\ge X^{-20m^2}H^{-m}`$ for large $`x`$. Since $`H\ge X^{\eta_m}`$ and $`\eta_m V_m\ge128m^2`$, this gives (9), using $`|G'|\ll_m H`$ on $`[-1,2]`$ for the root bound.

## 4. Digits and the remaining heights

For each fixed $`k\ge2`$, the two expansions in Section 3 of the finite-degree proof now have an extra factor $`B`$ in the first row and $`B^h`$ in the second. Expand this factor as well. The positions of the terms become

```math
 \begin{array}{ll}
 x+(kl-1)y-i z & (l\ge1,\ i=0,1),
 \\ (h+1)x+(kl-h)y-i z & (h,l\ge0,\ 0\le i\le h)
 \end{array}
```

in the respective rows. The coefficients are still $`c`$ times integers. The forms are distinct within each row. The minimum limiting position divided by $`x`$ for given $`l`$ or $`h,l`$ is, respectively,

```math
 1+(l-1)\delta,\qquad 1+h(1-\delta)+l\delta .
```

These are at least one and grow linearly in the varying indices, since in the second row $`\delta<1`$. The extra binomial coefficients cost only a fixed exponential in $`h`$. Consequently the same truncation at limiting position $`R_k`$ gives a fixed finite list and error $`O_k(X^{-R_k})`$. Choose residues of $`x,y,z`$ and a periodic background of period $`L_k`$ exactly as in the finite-degree proof, using these three variables to separate the distinct forms. We require a background digit $`a_0`$ at residue zero with $`a_0+c\in\mathcal A`$. Put $`M_k=b^{L_k}-1`$. For degree one take a constant background $`a_0`$ and no corrections.

We allow a different background for each degree. If the next stage has degree $`k'`$, choose its integer $`x'`$ in its prescribed residue class and choose $`t_j`$ a multiple of $`L_{k'}`$ with

```math
 x'=(j+4)R_k x/u+O_{k'}(1),\qquad t_j=u x'+O_{k'}(1).
 \tag{10}
```

Use nearest allowed positions. Take $`a_j`$ as in (6), a multiple of $`L_k`$. At the start of the stage the last change at $`t_{j-1}=ux+O_k(1)`$ is the digit $`a_0+c`$ followed by the periodic background for degree $`k`$. The rational so defined satisfies (4) by the numerator congruence in Section 4 of the finite-degree proof. Initialize the first stage in this way at a large $`x_1`$.

Implement the kept corrections strictly between $`t_{j-1}`$ and $`a_j`$ as before. Increase the digit at $`a_j`$ by $`c`$, leave the next digit unchanged and provisionally allow all digits from $`a_j+2`$ through $`t_j-1`$. At $`t_j`$ switch to the next background with its digit raised by $`c`$. All future stages start beyond $`t_j`$. The guard at $`a_j+1`$ proves (6) independently of the choices in this interval or the switch of background.

**Exclusion by counting.** For each test degree $`m`$ set

```math
 H_0=\begin{cases}
 X^{R_k/(4(m+1))}&\text{if (7) holds},
 \\ X^{\eta_m}&\text{otherwise},
 \end{cases}
 \qquad H_1=b^{\eta_m x'} .
```

We enforce (9) for all $`H_0\le H<H_1`$ by discarding a small fraction of the provisional words. In this estimate $`k,k',m`$ are fixed and $`x`$ is large, with all estimates uniform in $`j\ge1`$.

First, if $`|G(\xi)|\le H^{-V_m}`$ then $`\xi`$ is within $`C_m H^{-V_m+2m}`$ of some complex root of $`G`$. Indeed the nonzero resultant of $`G,G'`$ is an integer combination $`UG+TG'`$ with the coefficients of $`U,T`$ bounded by $`O_m(H^{2m-2})`$ by the cofactors of the Sylvester matrix. Thus $`|G'(\xi)|\gg_m H^{-(2m-2)}`$ for large $`H`$. If $`G(\xi)\ne0`$, apply the logarithmic derivative identity

```math
 \frac{G'(\xi)}{G(\xi)}=\sum_{G(\gamma)=0}\frac1{\xi-\gamma}.
```

Take $`C_m\ge1`$. The same neighborhoods cover all failures of the root inequality in (9). We can use intervals of radius $`C_m H^{-V_m+2m}`$ about the real parts of the roots.

For an interval of radius $`r_0`$, the fraction of provisional words whose closed cylinders of order $`t_j`$ meet it is at most

```math
 C_b\, b^{s a_j}\left(r_0^s+b^{-s t_j}\right).
 \tag{11}
```

Indeed, at order $`l`$ with $`a_j+1\le l\le t_j-1`$ every prefix of a uniform provisional word has probability at most $`|\mathcal A|^{-(l-a_j-1)}`$. Use $`l=\lfloor-\log_b r_0\rfloor`$ clipped to this range. Below the range use the trivial bound one, and otherwise only a bounded number of cylinders of order $`l`$ can meet the interval.

There are $`O_m(H^{m+1})`$ polynomials of height $`H`$ and degree $`m`$, a deliberately loose bound. By (11) the fraction discarded for this degree is at most a constant times

```math
 b^{s a_j} H_0^{\,m+2-s(V_m-2m)}
       + b^{s(a_j-t_j)}H_1^{\,m+2}.
 \tag{12}
```

Here we summed the first power to infinity. Its exponent on $`H_0`$ is at most $`-sV_m/2`$. In the first case for $`H_0`$ we have $`V_m R_k/(8(m+1))>2R_k`$. In the second case $`k<m`$ and $`V_k<4m`$, so $`R_k\le8m^2`$ and $`\eta_m V_m/2\ge64m^2`$. Thus the first term tends to zero in both cases. For the second use

```math
 \eta_m(m+2)\le us/8,\qquad
 t_j=u x'+O_{k'}(1),\qquad a_j\le t_j/3
```

for large $`x`$, by (10). This tends to zero as well. Hence one can keep at least half the words, simultaneously for any fixed finite list of test degrees, once $`x`$ is sufficiently large.

## 5. Passing to all degrees and measuring the set

Here are precise choices for the slow increase of the degree bound. For each positive integer $`n`$ choose an increasing threshold $`T_n`$ on the **integer** $`x`$ sufficient for all uses of “large” above with $`k,k',m\le n`$, including the simultaneous retention of at least half the words for $`m\le n`$. Include the requirements $`x'\ge2x`$, $`a_j\le2R_k x`$ and $`t_j\ge(j+3)R_k x`$. The thresholds exist because there are finitely many degree choices and the estimates were uniform in $`j`$ and the earlier digits. In particular the first range (8), which bounds the orders of the auxiliary polynomials in (3), does not grow with the factor $`j+4`$ in (10).

Take $`x_1\ge T_1`$ in the required residue class. Set $`n_0=1`$ and

```math
 n_j=\max\{n\le j:T_n\le2^{j-1}x_1\},\qquad
 k_j=\min\{n_{j-1},1+v_2(j)\}.
```

Here $`v_2(j)`$ is the exponent of two in $`j`$. At stage $`j`$ use $`k=k_j`$ and $`k'=k_{j+1}`$ and test $`1\le m\le n_j`$. Indeed $`k,k'\le n_j`$ and by induction $`x_j\ge2^{j-1}x_1`$. The sequence $`n_j`$ tends to infinity, and every fixed degree occurs infinitely often.

For each fixed test degree $`m`$ we eventually protect every height in the successive ranges

```math
 b^{\eta_m x_j}\le H\lt b^{\eta_m x_{j+1}} .
```

Condition (9) holds throughout except possibly for the marked polynomials $`\pm F`$ when $`k=m`$. These have height comparable to $`X^{A_m}`$ and lie in (8) for large $`x`$ by (1). On these stages (6) and the conjugate distances give

```math
 |\xi-\alpha|=H(F)^{-V_m-1+o(1)},\qquad
 |F(\xi)|=H(F)^{-V_m-\Delta_m+o(1)}
```

as in the finite-degree proof. Other real roots are farther away. This proves the exact-degree assertions on deleting any algebraic points. The argument for products in Section 5 of that proof gives (2).

Finally put a probability measure on the construction by choosing uniformly among the retained words at each step. Each particular digit prefix through position $`t_j`$ has probability at most

```math
 2|\mathcal A|^{-(t_j-a_j-2)} .
```

As $`a_j/t_j\to0`$, this measure has no atoms. The set $`E`$ left by removing the algebraic points has full measure. Any interval of length $`2b^{-t_j}`$ meets at most four closed cylinders of order $`t_j`$. Thus any subset of $`E`$ of positive outer measure has, for all large $`j`$, at least a positive constant times $`|\mathcal A|^{t_j-a_j-2}`$ points at mutual distances at least $`b^{-t_j}`$. Use a maximal separated set and cover by intervals about its points. For every $`0<d<s`$ the sum of the $`d`$-th powers of the diameters of the disjoint balls of radius $`b^{-t_j}/3`$ about those points tends to infinity. Every countable cover of $`E`$ has a member meeting $`E`$ in positive outer measure, so the packing dimension is at least $`s`$ by the definition using packing premeasure. The reverse bound follows from the $`|\mathcal A|^l`$ cylinders of order $`l`$ covering $`K`$, or equivalently its upper box dimension bound.

For any fixed $`m`$, every point in $`E`$ lies in infinitely many intervals of radius $`H^{-V_m}`$ about real roots of polynomials of degree $`m`$ and height $`H`$. There are $`O_m(H^{m+1})`$ such intervals at height $`H`$. Summation gives Hausdorff dimension at most $`(m+2)/V_m`$, which tends to zero with $`m`$. $`\square`$
