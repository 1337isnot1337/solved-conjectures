# A sharper growth estimate for measure-preserving actions

The finite argument in [Counting the final sums from each starting point](https://github.com/1337isnot1337/solved-conjectures/blob/a52d57d040cf798ad6264f4451014fc5072bc260/research/bulinski-rectangular-density/ENDPOINT-COUNTS.md) improves the ordinary bound on $`|kB|`$ from $`|P|`$ and $`|P+rB|`$. Here we transfer the removal argument to countably many translates in a probability space. The consequence for Banach density holds in any countable abelian group. A [separate application](profiles.md) concerns the lower rectangular densities in Bulinski's Question 1.6.

## 1. Statement

Write a countable abelian group $`G`$ additively and let it act by invertible measure-preserving maps on a probability space. Use $`X+D`$ for the union of the translates of a measurable set $`X`$ by the elements of $`D`$. Fix a nonempty set of increments $`B`$, possibly infinite, and integers $`0\lt r\lt k`$. Set

```math
 d=k-r,\qquad p=d/r,\qquad \theta=\min(1,p),\qquad q=r/k.
```

Let $`P`$ have measure $`h\gt0`$ and put $`s=\mu(P+rB)`$. Assume that

```math
 \mu(X+kB)\ge \tau
 \quad\text{for every measurable }X\subseteq P
 \text{ with }\mu(X)\gt0.                                   \tag{1}
```

**Theorem.** Under (1),

```math
 (1+p)h^p\tau\ \le\ s^{1+p}+p h^\theta s^{1+p-\theta}.       \tag{2}
```

For $`k=2r`$ this says $`2h\tau\le s^2+hs`$. In general write

```math
 R(v)=\frac{v^{1+p}+p v^{1+p-\theta}}{1+p},\qquad
 \Psi(h,\tau)= h\max\{1,R^{-1}(\tau/h)\}\quad(h\gt0),
 \qquad \Psi(0,\tau)=0.
```

Since $`s\ge h`$ by one translate, (2) gives $`s\ge\Psi(h,\tau)`$. For $`\tau\gt h\gt0`$ this strictly improves $`h^{1-q}\tau^q`$, as $`R(v)\lt v^{1+p}`$ for $`v\gt1`$. The function $`\Psi`$ is nondecreasing in either variable. For $`h`$ this follows by dividing (2) by $`h^p`$ and observing that $`\theta\le p`$.

## 2. A truncated measure inequality

We give details for the infinite family of increments. The measure graph and approximation methods in [Bulinski and Fish](https://arxiv.org/pdf/1407.4174#page=4) give the context for this step. Here we need to carry an exclusion through successive layers.

Fix a measurable first-layer exclusion $`C`$, write $`C_j=C+(j-1)B`$ and define $`N_j(X)=(X+jB)\setminus C_j`$. For integers $`1\le i\lt j`$ and measurable $`T`$ of positive measure we use

```math
 \inf_{\substack{X\subseteq T\\ \mu(X)>0}}
 \frac{\mu(N_j(X))}{\mu(X)}
 \ \le\ \left(\frac{\mu(N_i(T))}{\mu(T)}\right)^{j/i}.         \tag{3}
```

**Finite increments.** Let $`B=\{b_1,\ldots,b_l\}`$ and let $`\pi:\mathbb Z^l\to G`$ send the standard basis $`E`$ to this list. Suppose $`\mu(N_j(X))\ge\lambda\mu(X)`$ for every measurable $`X\subseteq T`$. By integrating this assertion on level sets, for every bounded nonnegative measurable $`f`$ supported in $`T`$,

```math
 \int_{C_j^c}\max_{g\in jB} f(y-g)\,d\mu(y)\ \ge\ \lambda\int f\,d\mu.
```

For a base point $`x`$ record the positions $`t\in [0,m)^l\cap\mathbb Z^l`$ where $`x+\pi(t)\in T`$, and the positions in $`[-j,m+j]^l\cap\mathbb Z^l`$ where $`x+\pi(t)\in C`$. Partition the space into the finitely many records. Fix a class $`D`$ of positive measure, with recorded sets $`T',C'`$. For $`Z\subseteq T'`$ put

```math
 f(y)=\sum_{t\in Z}1_D(y-\pi(t)).
```

This function is supported in $`T`$ and has integral $`|Z|\mu(D)`$. On $`C_j^c`$ the maximum in the preceding display is bounded by

```math
 \sum_{u\in (Z+jE)\setminus(C'+(j-1)E)}1_D(y-\pi(u)).
```

Indeed for each $`g`$ choose one lift in $`jE`$ and add it to every $`t`$. Any term in the lifted exclusion forces $`y\in C_j`$. This argument counts multiplicities even if the action is not free.

After integration and cancellation the lifted graph has expansion at least $`\lambda`$ at layer $`j`$ for every $`Z\subseteq T'`$. By [Bulinski's finite truncated inequality, Theorem 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=10), its layer $`i`$ on $`T'`$ has at least $`\lambda^{i/j}|T'|`$ surviving positions. This is automatic for the empty record of starts. Every surviving position $`u`$ has $`x+\pi(u)\in N_i(T)`$. Indeed all positions obtained by subtracting an element of $`(i-1)E`$ from $`u`$ were tested for membership in $`C'`$. Average over $`x`$ to get

```math
 (m+j)^l\mu(N_i(T))\ \ge\ \lambda^{i/j}m^l\mu(T).
```

Let $`m`$ increase to infinity.

**Countable increments.** Take increasing nonempty finite $`B_n`$ exhausting $`B`$. Suppose the infimum on the left of (3) is strictly above $`\lambda\gt\lambda'\gt0`$. Define

```math
 D_n(X)=(X+jB_n)\setminus C_j,\qquad
 u_n=\sup_{X\subseteq T}\big(\lambda\mu(X)-\mu(D_n(X))\big).
```

Here $`C_j`$ still uses all increments. Then $`u_n\downarrow0`$. To see this take sets within $`1/n`$ of the supremum and a subsequence of their indicators converging weakly in $`L^2`$ to $`0\le f\le 1_T`$. For each fixed $`m`$ the integral of $`\max_{g\in jB_m} f(y-g)`$ on $`C_j^c`$ is a norm-continuous convex functional, hence weakly lower semicontinuous. Comparing $`m\le n`$ and then letting $`m`$ increase gives

```math
 \lim_n u_n\ \le\ \lambda\int f\,d\mu-
 \int_{C_j^c}\sup_{g\in jB}f(y-g)\,d\mu(y)\le0
```

by the level-set inequality. The empty set gives $`u_n\ge0`$.

We use the following elementary maximization fact here and again below. For a countable increment set $`L`$ and measurable $`F`$, the functional $`c\mu(X)-\mu((X+L)\setminus F)`$ attains its supremum on measurable subsets of a given set. Indeed its values on a union and intersection sum to at least the sum of the original two values. Take a maximizing sequence with errors at most $`2^{-n}`$. The union of each tail has error at most the sum of its errors, by finite induction and continuity along increasing unions. The intersection of those tail unions attains the supremum, since the image of an intersection is contained in the intersection of the images.

Apply this fact to choose $`X_n`$ maximizing $`\lambda'\mu(X)-\mu(D_n(X))`$. Its measure is at most $`u_n/(\lambda-\lambda')`$, by comparison with the empty set. Every subset of $`T\setminus X_n`$ has expansion at least $`\lambda'`$ under $`D_n`$, by adjoining that subset to $`X_n`$. The same is true with the smaller exclusions $`C+(j-1)B_n`$. Apply the finite result to $`T\setminus X_n`$ and $`B_n`$. Since $`C+(i-1)B_n`$ increases to $`C_i`$, it follows in the limit that $`\mu(N_i(T))\ge(\lambda')^{i/j}\mu(T)`$. This proves (3).

## 3. Removal in a probability space

We use the removal construction of [the finite argument, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/a52d57d040cf798ad6264f4451014fc5072bc260/research/bulinski-rectangular-density/ENDPOINT-COUNTS.md). We include the limiting details since the smallest expansion ratio need not be attained.

For a measurable forbidden set $`F`$, put $`S=(P+rB)\setminus F`$ and $`s_0=\mu(S)`$. Assume almost every point of $`P`$ has a translate in $`S`$ by $`rB`$. For every $`L\gt s_0/h`$ there is a measurable $`H\subseteq S`$ of measure $`\Delta\gt0`$ such that, for $`J=\mu((H+dB)\setminus(F+dB))`$,

```math
 \begin{array}{ll}
 p\ge1: &\Delta\le h,\qquad J\le L^p\Delta,
 \\ p\lt1: & J\le L^p\min(\Delta,s_0^{1-p}h^p).
 \end{array}                                                  \tag{4}
```

First let $`U`$ have positive measure and let almost every point of $`U`$ have a translate by the countable set $`D`$ outside $`F`$. For $`c\gt\mu((U+D)\setminus F)/\mu(U)`$, maximize $`c\mu(X)-\mu((X+D)\setminus F)`$ over $`X\subseteq U`$. The maximum is positive. Take $`b\in D`$ such that $`W=(X+b)\setminus F`$ has positive measure, possible by countability. Then

```math
 \mu((W+D)\setminus(F+D))\le c\mu(W).                         \tag{5}
```

In fact let $`Y=\{x\in X:x+b\in F\}`$. The surviving set lies in the translate by $`b`$ of $`((X+D)\setminus F)\setminus(Y+D)`$. Its measure is at most $`c(\mu(X)-\mu(Y))`$ by maximality.

Induct on $`r`$, allowing every $`d\ge1`$. For $`d\ge r`$ take $`U=P,D=rB`$ in (5) and $`s_0/h\lt c\lt L`$. If $`d=r`$ use $`H=W`$. Otherwise (3) applied to $`W`$ at orders $`r,d`$ with first exclusion $`F+B`$ gives a positive-measure $`H\subseteq W`$ of expansion at most $`L^p`$. This includes the base case $`r=1`$.

For $`d\lt r`$ put

```math
 F'=\{y:y+dB\subseteq F\},\quad T=(P+(r-d)B)\setminus F',
 \quad v=\mu(T),\quad M=s_0^{1-p}h^p.
```

Every point of $`T`$ has a surviving translate and $`(T+dB)\setminus F=S`$. Almost every start in $`P`$ reaches $`T`$, so $`v\gt0`$. If $`v\ge M`$, apply (5) with $`U=T,D=dB`$ and $`s_0/v\lt c\lt L^p M/v`$. This is possible since $`L^p M\gt s_0`$. Then $`J\le c\Delta`$ and $`\Delta\le v`$, as required.

If $`v\lt M`$ apply induction with intermediate order $`r-d`$, final order $`r`$ and forbidden set $`F'`$. Since $`(v/h)^{d/(r-d)}\lt L^p`$, choose the induction parameter sufficiently close to $`v/h`$ to obtain a positive-measure $`W\subseteq T`$ with

```math
 \mu((W+dB)\setminus F)\le
 \mu((W+dB)\setminus(F'+dB))\lt L^p\mu(W).
```

Apply (5) with $`U=W,D=dB`$ and $`c=L^p`$. This time $`\Delta\le v\lt M`$, proving (4).

## 4. Summation and the possibility of infinitely many steps

Initially take $`F=\varnothing`$. At each step replace $`F`$ by $`F\cup H`$. As long as $`\mu(F+dB)\lt\tau`$, almost every start still has some translate by $`rB`$ outside $`F`$. Otherwise the positive-measure set of starts with all those translates in $`F`$ would contradict (1). In particular $`s_0\gt0`$ at such a step.

Fix $`\epsilon\gt0`$. At the current step apply (4) with $`L=(1+\epsilon)s_0/h`$. Among the admissible choices take $`\Delta`$ at least half its supremum. Write $`s_i`$ for the measure left at order $`r`$ before step $`i`$, and $`J_i,\Delta_i`$ for the gains at the last layer and losses at order $`r`$, respectively.

We have $`\sum_i J_i\ge\tau`$. This holds by the stopping condition for a finite run. Otherwise take the union $`F_\infty`$ of the increasing forbidden sets. If $`\mu(F_\infty+dB)\lt\tau`$, then the remaining intermediate measure $`s_\infty`$ is positive. Apply (4) there with $`L=(1+\epsilon/2)s_\infty/h`$. The resulting fixed $`H`$ would be admissible at all sufficiently late finite steps. Indeed its new endpoint measure decreases to the limiting one, and the smaller multiplier gives strict slack while $`s_i\ge s_\infty`$. This contradicts $`\Delta_i\to0`$.

For the numerical summation write $`x=s_i`$, $`y=s_i-\Delta_i`$. If $`p\ge1`$, (4) gives

```math
 \frac{h^p J_i}{(1+\epsilon)^p}
 \ \le\ (x-y)x^p
 \ \le\ \int_y^x t^p\,dt+\frac{p h}{1+p}(x^p-y^p).
```

Use the tangent inequality for $`x^p`$ at $`y`$ and $`x-y\le h`$. If $`0\lt p\lt1`$, set $`z=\min(x-y,x^{1-p}h^p)`$. Then

```math
 \frac{h^p J_i}{(1+\epsilon)^p}
 \ \le\ x^p z
 \ \le\ \int_y^x t^p\,dt+\frac{p}{1+p} h^p(x-y).
```

Indeed $`x^p z-\int_{x-z}^x t^pdt`$ equals $`x^p z\int_0^1(1-(1-vz/x)^p)\,dv`$. Convexity of $`1-(1-u)^p`$ bounds this by $`p x^{p-1}z^2/(1+p)`$, which suffices. Sum the inequalities over the disjoint intervals, using $`s_1=s`$, and let $`\epsilon`$ decrease to zero. This proves (2).

## 5. Upper and lower Banach densities

Let $`A,B`$ be subsets of any countable abelian group. Use either upper Banach density $`D=d^*`$ or lower Banach density $`D=d_*`$, defined by taking the supremum of upper limits or infimum of lower limits along Følner sequences. Then

```math
 D(A+rB)\ \ge\ \Psi\big(D(A),d^*(kB)\big)                   \tag{6}
```

for nonempty $`B`$. This strengthens the two inequalities in [Bulinski and Fish, Theorem 1.3](https://arxiv.org/pdf/1407.4174#page=3) whenever $`0\lt D(A)\lt d^*(kB)`$.

By [their Proposition 1.9](https://arxiv.org/pdf/1407.4174#page=4) with the translating set $`rB`$, there is an ergodic probability action and a measurable $`P`$ with $`\mu(P)\ge D(A)`$ and $`\mu(P+rB)\le D(A+rB)`$. Every positive-measure $`X`$ satisfies $`\mu(X+kB)\ge d^*(kB)`$. Indeed average $`1_X(y-g)`$ over $`g`$ in a Følner set and integrate on the complement of $`X+kB`$. Only $`g\notin kB`$ can contribute, each having integral at most $`\mu(X)`$. Along a Følner sequence realizing the upper density, the mean ergodic theorem gives $`\mu(X)(1-\mu(X+kB))\le\mu(X)(1-d^*(kB))`$. Apply (2) and monotonicity, with the case $`D(A)=0`$ immediate.

For $`k=2,r=1`$, equality in (2) occurs for both Banach densities on $`\mathbb Z`$ at every positive integer ratio $`s/h=K`$. Take $`A`$ to be the multiples of $`m\gt 2\cdot 3^{K-1}`$ and $`B`$ to consist of the classes of $`1,3,\ldots,3^{K-1}`$ modulo $`m`$. The $`K(K+1)/2`$ unordered sums are distinct by base three, so the three densities are $`1/m,K/m,K(K+1)/(2m)`$.

[Source notes](README.md) · [Growing rectangles](profiles.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
