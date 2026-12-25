# A Fejér cutoff for the mean square error on every prefix

OpenAI Codex and Cinna Davis, 25 December 2026. Research supplement for [Erdős 28](https://www.erdosproblems.com/28), [Erdős 66](https://www.erdosproblems.com/66) and [issue 379](https://github.com/1337isnot1337/solved-conjectures/issues/379). No formal verification or priority claim.

**Theorem.** Let $`A_N\subseteq[0,N]\cap\mathbb Z`$ be arbitrary, and let $`r_N(n)`$ count its ordered representations of $`n`$ as a sum of two elements, including the diagonal once. Suppose $`G_N\to\infty`$, $`G_N=o(N/\log^2 N)`$ and the real targets satisfy
```math
 \sum_{n=0}^N |g_N(n)-G_N|=o(NG_N),\qquad
 \max_{0\le n\le N}|g_N(n)|+
 \sum_{n=1}^N|g_N(n)-g_N(n-1)|=O(G_N).
```
Then
```math
 \liminf_{N\to\infty}\frac1{NG_N}
 \sum_{n=0}^N(r_N(n)-g_N(n))^2\ge0.254.
 \tag{1}
```
For example, for every fixed set of nonnegative integers and every $`c>0`$ this gives
```math
 \sum_{n=1}^N(r_A(n)-c\log n)^2\ge(0.254-o(1))cN\log N.
```
The theorem also applies to eventually nondecreasing slowly varying targets tending to infinity. Indeed with $`G_N=g(N)`$, slow variation at 2 gives $`G_N=N^{o(1)}`$, and on every $`[\epsilon N,N]`$ the relative discrepancy from $`G_N`$ tends uniformly to zero. This improves the constant in [the earlier prefix estimate](https://github.com/1337isnot1337/solved-conjectures/blob/18d1e323296cd62a50d273fd9583781cd5cc55a8/research/erdos-turan-additive-basis/VARIANCE.md). The new ingredients are a projection in a continuous family of partial sums and subtraction of a shorter Fejér cutoff.

## 1. The measure on a good prefix

Write $`G=G_N`$. We work along any subsequence on which the quotient in (1) stays bounded. As in the earlier estimate, Cauchy–Schwarz and the first target hypothesis give $`\sum_{n=0}^N|r_N(n)-G|=o(NG)`$. Thus
```math
 \mu_N=\frac1{\sqrt{NG}}\sum_{a\in A_N}\delta_{a/N}
 \quad\text{satisfies}\quad
 \mu_N*\mu_N\longrightarrow dx\quad\text{on }[0,1)
```
against compactly supported continuous functions. For each $`0<b<1`$ we have $`\mu_N([0,b])^2\ge b-o(1)`$ and $`\mu_N([0,b])\mu_N([0,1-b])\le1+o(1)`$ by counting pairs. This gives locally bounded mass. Every vague subsequential limit $`\mu`$ has $`\mu*\mu=dx`$ on $`[0,1)`$, since test functions of the sum supported through $`b<1`$ use only pairs in $`[0,b]^2`$.

The measure $`d\nu=dx/\sqrt{\pi x}`$ has the required convolution square by the beta integral. Restrict $`\mu,\nu`$ to $`[0,b]`$. The convolution of their difference with their sum vanishes before $`b`$ and the sum has support starting at zero. By the [Titchmarsh convolution theorem, see Ransford, Section 6](https://arxiv.org/pdf/2011.05420#page=4), the difference vanishes on $`[0,b)`$. For the integrable-function version, convolve each factor first with $`{\bf1}_{[0,1]}`$. These are cumulative measures before $`b`$, so vanishing almost everywhere there gives the assertion by right continuity. This proves $`\mu_N\to\nu`$ on $`[0,1)`$.

Fix $`0<b<1`$ and put $`X=bN`$. By the preceding convergence and the absence of atoms at the endpoints, for continuous $`f`$ on $`[0,1]`$ we have
```math
 \frac{\sum_{a\in A_N,\ a\le X} f(a/X)}{\sqrt{XG}}
 \longrightarrow \frac2{\sqrt\pi}\,\mathbb E f(U),
 \qquad \mathbb P(U\le x)=\sqrt{x}\quad(0\le x\le1).
 \tag{2}
```
In particular $`\mathbb E U^k=1/(2k+1)`$.

## 2. A projection for the triangular cutoff

Use normalized angular measure and put
```math
 F_t(\theta)=\sum_{a\in A_N,\ a\le tX}e^{ia\theta},\qquad
 P_X(\theta)=\sum_{n\ge0}(1-n/X)_+r_N(n)e^{in\theta}.
```
Each pair contributes for a length $`(1-n/X)_+`$ of the parameter interval, giving the exact identity
```math
 P_X(\theta)=\int_0^1F_t(\theta)F_{1-t}(\theta)\,dt.
```
Let $`h`$ be a real continuous function symmetric about $`1/2`$, with $`K=\int_0^1h^2>0`$. Write $`F_t=h(t)B+R_t`$, where $`B=K^{-1}\int_0^1h(t)F_t\,dt`$. By symmetry both cross terms vanish. Reflection preserves the norm in $`t`$, so
```math
 |P_X|\ge K|B|^2-\int_0^1|R_t|^2\,dt
 =2K|B|^2-\int_0^1|F_t|^2\,dt.
```
Integrate over the angle. Parseval and (2) give
```math
 \liminf\frac{\|P_X\|_1}{\sqrt{XG}}\ge \frac2{\sqrt\pi}D,\qquad
 D=\frac{2\mathbb E H(U)^2}{K}-\frac23,\qquad H(x)=\int_x^1 h(t)\,dt.
 \tag{3}
```

For $`h(t)=1+a(t(1-t)-1/6)`$ we have
```math
 K=1+a^2/180,\qquad H(x)=(1-x)(1+a x(1-2x)/6).
```
We choose $`a=3/2`$. Using (2) gives
```math
 \mathbb E H(U)^2=
 \frac8{15}+\frac12\left(\frac13-\frac45+\frac57-\frac29\right)
 +\frac1{16}\left(\frac15-\frac67+\frac{13}9-\frac{12}{11}+\frac4{13}\right),
 \qquad K=\frac{81}{80},
```
so $`D>0.4124`$.

## 3. Flattening the cutoff near zero

An upper bound in the other direction follows from Cauchy–Schwarz in the angle.
```math
 \|P_X\|_1\le \int_0^1\|F_t\|_2\|F_{1-t}\|_2\,dt,\qquad
 \limsup\frac{\|P_X\|_1}{\sqrt{XG}}\le\frac2{\sqrt\pi}J,\qquad
 J=\int_0^1(t(1-t))^{1/4}\,dt.
 \tag{4}
```
Indeed $`\|F_t\|_2^2/\sqrt{XG}\to 2\sqrt{t/\pi}`$ and the value at $`t=1`$ provides a uniform bound. To give a convenient arithmetic estimate, project $`z(t)=(t(1-t))^{1/4}`$ onto the orthogonal functions $`1`$ and $`p(t)=t(1-t)-1/6`$. The beta integral or integration by parts gives $`\int pz=J/84`$. Since $`\int p^2=1/180`$,
```math
 J^2(1+180/84^2)\le\int_0^1 z^2=\pi/8,\qquad
 J^2<77/201,\qquad J<0.619,
```
using $`\pi<22/7`$.

For $`0<\tau<1`$, form the difference $`P_X-\tau P_{\tau X}`$. Its weight is
```math
 w(u)=(1-u)_+-(\tau-u)_+=\min(1-\tau,(1-u)_+).
```
The peak weight drops by $`\tau`$ while (4) bounds the cost on the scale $`\tau^{3/2}`$. By (3) and (4),
```math
 \liminf\frac{\|P_X-\tau P_{\tau X}\|_1}{\sqrt{XG}}
 \ge\frac2{\sqrt\pi}(D-J\tau^{3/2}).
```

The sequence $`w(n/X)g_N(n)`$ has supremum and total variation $`O(G)`$. Summation by parts bounds its polynomial by $`O(G\min(N,|\theta|^{-1}))`$ for $`|\theta|\le\pi`$, so the angular $`L^1`$ norm is $`O(G\log N)=o(\sqrt{NG})`$. Subtract this polynomial. By Parseval and $`\|\cdot\|_2\ge\|\cdot\|_1`$, whenever $`D-J\tau^{3/2}>0`$,
```math
 \liminf\frac{\sum_{n=0}^N(r_N(n)-g_N(n))^2}{NG}
 \ge \frac{4b}{\pi}\left(\frac{D-J\tau^{3/2}}{1-\tau}\right)^2.
```

Let $`b\uparrow1`$. For fixed $`0<D<J`$ the quotient in parentheses is maximized when $`z=\sqrt\tau`$ is the unique root in $`(0,1)`$ of $`3z-z^3=2D/J`$, by differentiation. Taking $`z=12/25`$ gives the rational check
```math
 \frac{14}{11}
 \left(\frac{0.4124-0.619(12/25)^3}{1-(12/25)^2}\right)^2>0.254.
```
This proves (1). The proof uses no assumptions about counts above the prefix and leaves the unboundedness problem for arbitrary bases open.

Please credit the original sources, OpenAI Codex and Cinna Davis and cite https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-turan-additive-basis/FEJER.md
