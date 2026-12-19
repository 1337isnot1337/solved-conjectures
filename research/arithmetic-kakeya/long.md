# Unions of long arithmetic progressions with arbitrary real steps

**Partial theorem for arithmetic Kakeya.** Let $`D`$ be a set of $`M`$ distinct positive real numbers. For each $`d\in D`$ choose any $`x_d\in\mathbb R`$ and write
```math
P_d=\{x_d+i d:0\le i\lt L\},\qquad U=\bigcup_{d\in D}P_d .
```
All indices are integers. Uniformly in $`L\ge2`$, as $`M\to\infty`$,
```math
|U|\ge M^{-o(1)}
 \min\{M^{1/2} L^{3/2},\ M^{2/3}L\}.
 \tag{1}
```
In particular, $`L=\lfloor M^{1/4}\rfloor`$ forces at least $`M^{7/8-o(1)}`$ points. The steps can have irrational ratios and need no size bound. The starts can be arbitrarily far apart.

For comparison, [Gilboa and Pinchasi, Theorem 1.1](https://arxiv.org/pdf/1310.4348#page=2) give exponent $`3/4-o(1)`$ at this length. See also [Zamir, §3.5](https://arxiv.org/pdf/2608.23502v2#page=10). The two powers in (1) improve on the respective general bounds of Gilboa and Pinchasi for $`L=M^{\eta+o(1)}`$ with fixed $`0\lt\eta\lt2/3`$. Other bounds, including those from fixed projections for small $`\eta`$, can be stronger.

The [polynomial-length question of Bourgain](https://arxiv.org/pdf/1712.02108#page=4) asks for exponent at least one for **every** fixed $`\eta>0`$ with the steps $`1,\ldots,M`$. Formula (1) reaches one at $`\eta=1/3`$. The cube-root scale for related matching questions already occurs in [Chen and Korsky](https://arxiv.org/abs/2607.26450v2) and [Shin](https://github.com/La5u/erdos-709/blob/1761232efe2d719034192ec4b3cbfb6000850285/paper/erdos709.tex). We leave the conjecture open.

## 1. A bound with missing terms

Let $`A`$ be any set of $`n`$ real numbers. Suppose that $`|P_d\cap A|\ge K`$ for every $`d\in D`$, where $`2\le K\le L`$. For $`d,e\in D`$ put
```math
H(d,e)=\max(u,v)\quad\text{if }d/e=u/v
 \text{ in lowest positive terms},
```
and take $`H(d,e)=\infty`$ when the ratio is irrational. Use the two quantities
```math
B=\frac1M\sum_{d,e\in D}H(d,e)^{-2},\qquad
 Z=\sup_{\sum_d w_d^2=1}\sum_{d,e\in D}\frac{w_dw_e}{H(d,e)} .
```
The weights are real. Both quantities are at least one, and absolute values can only increase the quadratic form.

**Theorem.** With an absolute implied constant,
```math
M^2K^5\ll B n^2 L^2\left(M+n (L/K)^{4/3} Z\right).
 \tag{2}
```
In particular, for $`A=U`$ and $`K=L`$ this gives
```math
|U|\gg\min\left\{
  \frac{M^{1/2}L^{3/2}}{B^{1/2}},
  \frac{M^{2/3}L}{(BZ)^{1/3}}\right\}.
 \tag{3}
```
Indeed one of the two summands on the right of (2) is at least half the sum.

Here $`B\ll(1+\log\log(3M))^2`$ and $`Z=M^{o(1)}`$. To see this, split $`D`$ into equivalence classes for the relation $`d/e\in\mathbb Q`$. Within each class scale all the steps by a common positive factor to give distinct positive integers. This preserves every height in that class. For integer representatives $`a,b`$ we have
```math
H^{-1}=\frac{\gcd(a,b)}{\max(a,b)}
 \le \frac{\gcd(a,b)}{\sqrt{ab}}.
```
Apply [Gál's theorem, as stated by Lewko and Radziwiłł](https://arxiv.org/pdf/1408.2334#page=2) to the squares of the right sides. It bounds their sum for a class of size $`s`$ by $`O(s(1+\log\log(3s))^2)`$. For the weighted bound use [de la Bretèche and Tenenbaum, Theorem 1.2](https://arxiv.org/pdf/1804.01629v8#page=2). For every $`\epsilon>0`$ it bounds the quadratic form with the unsquared right sides by $`O_\epsilon(s^\epsilon)`$ times the sum of squares of the weights. Summing over the classes proves both assertions and hence (1). In particular the first denominator in (3) costs at most a constant times $`1+\log\log(3M)`$.

**Method.** Count pairs of popular points that have a third point at a prescribed relative position. The lower bound groups the indices into residue classes. It measures repeated pairs by $`B`$. The upper bound shifts each affine relation along a row and counts coincidences. The main step is to control the second moments of the shifted counts. We adapt [Shin's residue second moment](https://github.com/La5u/erdos-709/blob/1761232efe2d719034192ec4b3cbfb6000850285/paper/erdos709.tex#L138-L208) to short multiples and arbitrary rescalings. The residue classes and shifts come from [the counting argument for linear hashing](https://github.com/1337isnot1337/solved-conjectures/blob/e1eae47b35664a430759795ae83fddff6e63a6b4/research/modular-linear-hashing/proof.md#2-counting-directions-with-many-hits). The proof of (2) follows in full.

## 2. Popular points and short multiples

If $`2\le K\lt64`$, two distinct hits determine the step once their index gap is given, so $`M\le n^2 L`$. This implies (2) with an absolute constant. Assume henceforth that $`K\ge64`$.

Select exactly $`K`$ points $`C_d\subseteq A\cap P_d`$ for each $`d`$. Let $`\nu(a)`$ count the selected rows through $`a`$. Put
```math
\sigma=\frac{MK}{4n},\qquad X=\{a\in A:\nu(a)\ge\sigma\},
 \qquad m=|X|.
```
At most $`MK/4`$ incidences lie outside $`X`$. At least $`M/2`$ rows have $`|C_d\cap X|\ge K/2`$.

For a real $`t`$ define
```math
r(t)=\#\{(d,h): d\in D,\ h\in\mathbb Z,\ 0\lt |h|\lt 2L,\ hd=t\}.
```
Thus $`r(0)=0`$ and $`r(t)\le4L`$ since $`h`$ determines $`d`$. For two rows the number of nonzero short multiples they share is at most $`4L/H(d,e)`$. Indeed if $`d/e=u/v`$ in lowest terms the labels must be $`(hv,hu)`$ for some nonzero integer $`h`$. It follows that
```math
\sum_t r(t)^2\le4LMZ .
 \tag{4}
```
Sums indexed by real values here and below have finite support.

For $`\theta\ne0`$ let
```math
E_\theta=\sum_{x,y\in X}r\big(\theta(x-y)\big).
```
We claim the uniform estimate
```math
E_\theta\ll Mn+n^2(L/K)^{4/3}Z .
 \tag{5}
```

Fix $`\theta`$ and let $`\phi\in\{1,\theta\}`$ maximize $`E_\phi`$, writing $`E=E_\phi`$. Form
```math
N_{d,y}=\sum_{x\in X\cap P_d}r\big(\phi(x-y)\big),\qquad
 T=\sum_{d,y}N_{d,y},\qquad S=\sum_{d,y}N_{d,y}^2
```
with $`d\in D`$, $`y\in X`$. Each $`x\in X`$ lies on at least $`\sigma`$ rows. Hence $`T\ge\sigma E`$ and $`S\ge T^2/(Mm)`$. If $`T\le8LMm`$, we obtain $`E\le32nmL/K`$, enough for (5). Otherwise the diagonal $`x=x'`$ in $`S`$ contributes at most $`4LT\lt S/2`$.

For $`u\ne v`$ let $`\mu(u,v)`$ count the pairs $`(d,y)`$ for which $`y+u,y+v\in X\cap P_d`$, and let $`Q=\sum_{u\ne v}\mu(u,v)^2`$. By Cauchy–Schwarz and (4),
```math
\frac S2\le
 \sum_{u\ne v}r(\phi u)r(\phi v)\mu(u,v)
 \le 4LMZ\sqrt Q .
 \tag{6}
```
The rescaling by $`\phi`$ does not affect the sum of squares.

To bound $`Q`$, put
```math
g_d(u)=\#\{(x,y)\in(X\cap P_d)\times X:x-y=u\},
 \qquad q_d=\sum_u g_d(u)^2.
```
Each term counted by $`Q`$ has two pairs $`(d,y),(e,y')`$. The difference $`v-u`$ is a nonzero short multiple of both steps, with at most $`4L/H(d,e)`$ choices. For a fixed such difference drop the conditions at $`v`$, leaving at most $`\sum_u g_d(u)g_e(u)\le\sqrt{q_dq_e}`$ choices. Thus
```math
Q\le4L\sum_{d,e}\frac{\sqrt{q_dq_e}}{H(d,e)}
 \le4LZ\sum_d q_d.
```
In $`q_d`$ we count $`x-y=x'-y'`$. For fixed $`y,y'`$ the difference $`y-y'=x-x'`$ specifies the index gap on $`P_d`$, if it exists, and there are at most $`L`$ choices of $`x`$. Off the diagonal the number of possible rows is at most $`r(y-y')`$. Consequently
```math
\sum_d q_d\le L(Mm+E_1)\le L(Mn+E).
```
Combining with (6) and $`S\ge\sigma^2 E^2/(Mm)`$ gives
```math
E^2\ll n^3(L/K)^2 Z^{3/2}(Mn+E)^{1/2}.
```
If $`E\ge Mn`$, cancel a factor $`E^{1/2}`$ and raise to power $`2/3`$. This proves (5) in all cases.

## 3. Translating a relation

Fix $`\lambda\in\mathbb R\setminus\{0,1\}`$ and let $`f_\lambda(a)`$ count $`b\in X`$ for which $`(1-\lambda)a+\lambda b\in X`$. We claim
```math
\sum_{a\in X} \nu(a) f_\lambda(a)
 \ll Mn+n^2(L/K)^{4/3}Z .
 \tag{7}
```
Here $`\nu(a)`$ is still the number of selected rows. For a row through $`a=x_d+i d`$ write $`\Delta_d=(1-\lambda)d`$. If $`c=(1-\lambda)a+\lambda b`$ belongs to $`X`$, then for every $`0\le j\lt L`$,
```math
c+j\Delta_d=\lambda b+(1-\lambda)x_d+(i+j)\Delta_d .
```
Let $`F_d(z)`$ count representations of $`z`$ by the left side for $`c\in X`$, $`0\le j\lt L`$. Let $`V_d(z)`$ count the right side for $`b\in X`$, replacing $`i+j`$ by a free integer $`t`$ in $`[0,2L)`$. The coincidence data recover $`i=t-j`$, so
```math
L\sum_{a\in X} \nu(a) f_\lambda(a)\le\sum_{d,z}F_d(z)V_d(z).
```
For the squares we have
```math
\begin{aligned}
 \sum_{d,z} F_d(z)^2&\le L\big(Mm+E_{1/(1-\lambda)}\big),
 \\ \sum_{d,z} V_d(z)^2&\le 2L\big(Mm+E_{\lambda/(1-\lambda)}\big).
 \end{aligned}
```
In either count equal indices force the same point. For unequal indices the scaled difference of the points is a short multiple of $`d`$, and fixing the index difference leaves at most the indicated interval length in choices. The shift involving $`x_d`$ cancels. Cauchy–Schwarz and (5) now give (7).

## 4. Counting distinct pairs

Keep the rows with $`|C_d\cap X|\ge K/2`$. For each kept $`d`$ and each integer $`t\in[K/16,K/8]`$ split the indices of $`C_d\cap X`$ into classes modulo $`t`$. At least $`K/4`$ indices are in classes of size at least three since all smaller classes account for at most $`2t`$ indices.

Group the rows and multipliers by the value $`s=td`$. For a class $`J`$ in row $`d`$ with multiplier $`t`$, let $`w_J`$ be one plus the number of other kept rows $`e`$ in this group whose progression $`P_e`$ contains some point of the class. There is only one multiplier per row in the group.

We have
```math
\sum_J w_J\ll M K^2 B .
 \tag{8}
```
The initial ones cost at most $`MK^2`$. For fixed $`td=t'e`$ with $`d\ne e`$, at most $`\gcd(t,t')`$ classes of $`d`$ can meet $`P_e`$. Indeed subtracting two coincidences gives $`t'\Delta i=t\Delta j`$ in the respective index differences, so $`\Delta i`$ is divisible by $`t/\gcd(t,t')`$. Now fix the two rows. If $`d/e=u/v`$ is rational in lowest terms, the allowed multipliers have the form $`(t,t')=(hv,hu)`$ with $`1\le h\le K/H(d,e)`$. Their greatest common divisors sum to at most $`(K/H(d,e))^2`$. Irrational ratios contribute nothing. This proves (8).

In each class of size $`m_J\ge3`$, choose for each ordered pair $`a,b`$ of distinct points one further point $`c`$ of the class. Give the pair weight $`1/w_J`$ and labels
```math
h=(i_b-i_a)/t,\qquad j=(i_c-i_a)/t .
```
Both labels are nonzero integers of absolute value at most $`16L/K`$, with $`h\ne j`$. We have $`b-a=hs`$ and $`c=(1-j/h)a+(j/h)b`$.

For fixed $`(a,b,h,j)`$ the value $`s=(b-a)/h`$ is determined. A row contributes at most once for this $`s`$. If $`v`$ rows contribute this tuple, each of their weights is at most $`1/v`$ since the other $`v-1`$ rows all contain $`a`$. Thus the total weight is a lower bound for the number of distinct labeled tuples.

There are at least $`K/32`$ choices of multiplier per row. Summing only over classes of size at least three, we have $`\sum m_J\gg MK^2`$. By Cauchy–Schwarz and (8) the weight totals at least
```math
\sum_{m_J\ge3}\frac{m_J(m_J-1)}{w_J}
 \ge\frac{2}{3}\frac{(\sum_{m_J\ge3}m_J)^2}{\sum_Jw_J}
 \gg\frac{MK^2}{B}.
```
Each distinct tuple contributes at least $`\sigma`$ to the left of (7) summed over the $`O((L/K)^2)`$ choices of **integer labels** $`(h,j)`$ with $`\lambda=j/h`$. We sum separately even for equal ratios. Consequently
```math
\frac{M^2K^3}{n B}\ll
 \left(\frac LK\right)^2\left(Mn+n^2(L/K)^{4/3}Z\right),
```
which is (2).

[Sources and audit](long-audit.md) · [Exact finite checks](long_check.py) · [Project issue](https://github.com/1337isnot1337/solved-conjectures/issues/1381)
