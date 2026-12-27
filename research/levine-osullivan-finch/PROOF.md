# The discrete reciprocal maximum of Finch and Levine–O’Sullivan

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

## The problem

[Finch, p. 1](https://arxiv.org/pdf/math/9912035#page=1) asks for the unique maximum of a convex function on a polyhedron. In any finite dimension $`N`$ the constraints on the real vector $`x`$ are
```math
 x_1\ge 1,\qquad x_n\ge (i+1)(n-x_i)\quad(1\le i\le n\le N).
 \tag{1}
```
Put
```math
 q_1=1,\qquad q_n=\max_{1\le i\lt n}(i+1)(n-q_i)\qquad(n\ge2).
```

**Theorem.** Every vector satisfying (1) obeys
```math
 \sum_{n=1}^N\frac1{x_n}\le\sum_{n=1}^N\frac1{q_n}.
```
Equality holds exactly at the displayed sequence $`q`$, truncated at $`N`$.

In particular the reciprocal sum of every increasing positive integer $`\kappa`$-sequence is at most that of $`q`$, as conjectured by Levine and O’Sullivan. Indeed each prefix satisfies (1), and the lower bound for $`q_n`$ in Section 1 gives convergence. The theorem concerns the discrete problem, including real variables. It makes no assertion about the continuous analogue or the sharp constant for sum-free sets.

The proof examines the **first** deviation at a maximum. Entries higher than their prescribed values must support active constraints farther along the sequence. We move a whole block of such entries. The cost of the move is controlled by successive differences of $`t/F(t)`$, where $`F`$ is an envelope of lines. A second estimate groups later indices into intervals cut out by the sequence values. The finite checks in Section 6 are part of the proof.

## 1. Preliminaries

There is a maximum. All coordinates are positive by the diagonal constraints $`x_i\ge i(i+1)/(i+2)`$. Capping all entries at $`(N+1)^2`$ preserves (1), since a capped entry is large enough as a left side and makes any right side using it nonpositive. Thus we may maximize on a compact set.

We can assume $`x`$ is nondecreasing. Indeed, swap any adjacent inverted entries $`x_i>x_{i+1}`$. Lines from earlier indices are increasing. At later indices the new line of slope $`i+1`$ is bounded by the old line of slope $`i+2`$ wherever positive, and the other line has only gone down. The diagonal bounds still hold, including $`x_1\ge1`$, and the new pair satisfies (1) since
```math
 (i+1)(i+1-x_{i+1})\le (i+1)^2/(i+3)\lt x_{i+1}.
```
Once we prove that the sorted maximizing vector is $`q`$, its only feasible permutation is the identity. The value 1 must be first. After any correct prefix, a line giving the next value is strictly larger at every later index.

Here are the elementary features of $`q`$ we use. Write $`q_0=0`$, $`d_i=q_i-q_{i-1}`$, and
```math
 c_0=2,\qquad c_i=(i+2)q_{i+1}-(i+1)q_i
     =q_i+(i+2)d_{i+1}\quad(i\ge1).
```
The line of slope $`i+1`$ gives $`q_n`$ for $`c_{i-1}\le n\le c_i`$. We have $`d_1=d_2=1`$, and the differences increase by one just after each $`c_i`$ for $`i\ge1`$. To see this, start with slope 2 from 2 to $`c_1=4`$. When $`c_i`$ has been reached, the next crossing can be computed from values already known, because $`c_i\ge i+2`$. The length from $`c_i`$ to $`c_{i+1}`$ is
```math
 2d_{i+2}+(i+1)(d_{i+2}-d_{i+1})>0 .
```
Continuing with successive slopes therefore constructs a convex sequence. Since the crossings are increasing, comparison of consecutive lines gives the maximum over all the lines. The constructed sequence has $`q_i\ge i`$, so later lines do not affect the recursion. It is feasible for (1).

We record three estimates:
```math
 q_i\ge \tfrac35 i^{3/2}\quad(i\ge1),\qquad
 q_i\le \tfrac35 i^{5/3}\quad(i\ge7),\qquad
 q_i\le\tfrac45 i d_i\quad(i\ge3). \tag{2}
```
For the first inequality through 41, convexity of the power reduces the check on the linear pieces to $`i=1,2,4,10,14,24,30,36,41`$, where the values are $`1,2,6,24,40,90,126,168,208`$. For the second from 7 to 19, the ratio $`(i-q_j)/i^{5/3}`$ on a piece has its unrestricted peak at $`5q_j/2`$, so it suffices to check $`7,10,15`$. For the inductive step of the upper bound when $`i\ge20`$, maximize $`u(i-\tfrac35 u^{3/2})`$ for $`u\ge0`$ and allow another $`i`$ for the extra 1 in the slope. This gives
```math
 q_i\le \tfrac35(2/3)^{2/3}i^{5/3}+i\le\tfrac35 i^{5/3}.
```
For the lower bound when $`i\ge42`$, take $`j=\lfloor(5i/8)^{3/5}\rfloor\ge7`$ in the recursion. The upper bound at $`j`$ gives $`q_i\ge(5i/8)^{8/5}\ge\tfrac35 i^{3/2}`$.

For the last inequality in (2), if $`c_{j-1}\lt i\le c_j`$, then $`d_i=j+1`$ and $`q_i/(i d_i)=1-q_j/i`$. It suffices to show $`(j+2)d_{j+1}\le4q_j`$. For $`j\le5`$ this follows from the listed pieces. For $`j\ge6`$ use $`q_j\ge j d_j/2`$ and $`d_{j+1}\le d_j+1\le4d_j/3`$. The former follows by writing $`q_j=d_j(j-q_a)`$ on the piece with $`c_{a-1}\lt j\le c_a`$, since $`j>q_a+a d_a\ge2q_a`$.

Fix a sorted maximizer other than $`q`$. At the first differing index $`m`$ we necessarily have $`a=x_m>q_m`$. Put $`Q=q_{m-1}`$.

## 2. The first two possible indices

If $`m=1`$ or $`2`$, replace $`a`$ by $`q_m`$ and raise later entries just enough to respect this one new line. This is feasible since raising those entries only relaxes their own lines. We show that the gain $`1/q_m-1/a`$ strictly exceeds the total cost. Sorting the new vector is unnecessary.

First suppose $`m=1`$ and $`b=x_2\le2`$ (dimension one is immediate). Only entries 2 and 3 can cost anything, since $`x_n\ge3(n-b)\ge2(n-1)`$ for $`n\ge4`$. We have $`b\ge\max(3/2,4-2a)`$ and $`x_3\ge\max(6-2a,9-3b)`$ when present.

* If $`b\le5/3`$, only the second entry costs anything. Its cost $`(2-b)/(2b)`$ is less than $`(2-b)/(4-b)\le1-1/a`$.
* If $`b\ge5/3`$ and $`t=a-1\le1/6`$, the cost is at most $`t/(2(1-t))+t/(4(2-t))\lt t/(1+t)`$.
* If $`b\ge5/3`$ and $`7/6\le a\le5/4`$, it is at most $`1/10+1/28<1/7`$. For $`a\ge5/4`$ in the same range of $`b`$, it is at most $`1/10+1/12<1/5`$.

In the other cases put $`t=a-q_m>0`$. Write the later index as $`n=q_m+s`$. We have $`q_m=m`$, and only $`s\ge m+1`$ need be counted. For $`m=1`$ the second entry costs nothing, and for $`m=2`$ the first line already covers the second line through index 4. If $`t\le1`$, the old line alone bounds the total cost by
```math
 \frac{t}{m+1}\sum_{s=m+1}^\infty\frac1{s(s-1)}
 =\frac{t}{m(m+1)}\le\frac{t}{m(m+t)}.
```
The finite sum is strictly smaller.

**Index 1, $`a\ge2`$.** Here $`x_{s+1}\ge\max\{a,s,2(s-t)\}`$ by order, the diagonal and the old line. An upper bound for the cost is $`\sum_{s\ge 2}f(s)`$, where
```math
 f(u)=\begin{cases}
 0 & u\le a/2,\\
 1/a-1/(2u) & a/2\le u\le a,\\
 1/(2u) & a\le u\le 2t,\\
 1/(2(u-t))-1/(2u)&u\ge 2t.
 \end{cases}
```
For $`2\le a\le4`$, this sum plus $`1/a`$ is convex on each successive half-unit interval in $`a`$. In fact at integral $`s`$ each formula there is convex in $`a`$, and all changes of formula occur at endpoints of these intervals. The following endpoint bounds suffice. At $`a=2,3`$ the last series telescopes. At the two half-integers we bound the last series starting at $`s=2t+1`$ by its integral from $`2t+1/2`$, using convexity.
```math
\begin{array}{c|c}
 a&\text{upper bound on }\sum f(s)\\ \hline
 2&1/2\\
 5/2&3/20+1/6+\tfrac12\log(7/4)<3/5\\
 3&1/12+1/6+1/8+\tfrac12(1/3+1/4)=2/3\\
 7/2&1/28+5/42+1/8+1/10+\tfrac12\log(11/6)<5/7
\end{array}
```
For $`a\ge4`$, including the remaining endpoint, integration gives
```math
 \int_{\mathbb R} f(u)\,du=\tfrac12+\tfrac12\log(2-2/a).
```
The trapezoidal sum minus this integral is at most
```math
 \frac18\left(\frac{5}{2a^2}+\frac{1}{4t^2}\right)<0.027.
```
Indeed on each unit interval the error is the integral of $`v(1-v)/2`$ against the second derivative measure, where $`v`$ is distance from the left endpoint. This follows by two integrations by parts on the smooth pieces, counting derivative jumps. The positive and negative masses are equal as the derivative vanishes at both ends of the real line. The negative mass consists of $`3/(2a^2)`$ on $`(a/2,a)`$ and downward jumps of $`1/a^2`$ at $`a`$ and $`1/(4t^2)`$ at $`2t`$. Meanwhile $`1-1/a-\int f`$ increases for $`a\ge4`$, starting at $`1/4-\tfrac12\log(3/2)>0.04`$. This proves the cost bound. Even in the equality cases of the table the actual finite cost is strictly smaller than the infinite majorant.

**Index 2, $`a\ge3`$.** Here $`x_{s+2}\ge\max\{a,2(s+1),3(s-t)\}`$. Use the nonnegative part of
```math
 f(u)=\frac1{\max\{a,2(u+1),3(u-t)\}}-\frac1{3u},\qquad u>0.
```
Its positive part is unimodal. The first two possible pieces are increasing up to a single peak or the next piece, since the second is $`(u-2)/(6u(u+1))`$, and the last piece decreases. The maximum is at most $`1/50`$ by the second expression. Thus the sum over integers exceeds the integral by at most $`1/50`$, by comparison on each side of the peak. For $`3\le a\le6`$ the positive part starts at 2 and the switch to the last piece occurs at $`2+3t`$. For $`a\ge6`$ it starts at $`a/3`$, switching at $`a/2-1`$ and $`2+3t`$. Integrating gives respectively
```math
 \tfrac16\log(1+t),\qquad
 \tfrac16(1+\log(6(1-1/a)))-1/a.
```
In the first case $`1/2-1/(2+t)-\tfrac16\log(1+t)`$ has its minimum on $`[1,4]`$ at an endpoint, both values exceeding $`1/50`$. In the second use $`1/2-(1+\log6)/6>1/50`$. This completes the two initial cases.

## 3. How much can an initial block contribute?

Assume henceforth $`m\ge3`$, and put
```math
 L=c_{m-1}+1=q_m+m d_m+1=Q+(m+1)d_m+1.
```
We have $`x_n\ge q_n`$ for $`n\lt L`$, by the unchanged lines from indices below $`m`$. Call $`n`$ a **contact** of $`i`$ if $`x_n=(i+1)(n-x_i)`$. Whenever $`x_i>q_i`$, it is strictly above all its own lower bounds provided $`x_j\ge q_j`$ for all $`j\lt i`$. Such an $`i`$ must have a later contact, as otherwise we could decrease $`x_i`$ a little. Every contact of an index with $`x_i>q_i`$ satisfies $`x_n\lt q_n`$. In particular $`m`$ has a contact, and $`N\ge L`$.

We use a lower bound $`B`$ on all contacts of the indices to be moved:
```math
 B=\begin{cases}
 30 &m=3,\\
 54 &m=4,\\
 96 &m=5,\\
 L &m\ge6.
 \end{cases}
```
Here is why the three improvements hold. At any contact $`n`$ of $`m`$, the preceding line gives
```math
 n\ge (m+1)a-mQ,\qquad n-a\ge m(a-Q).
```
Decreasing $`a`$ by a small $`\epsilon>0`$ and increasing each of its contacts by $`(m+1)\epsilon`$ is feasible. Unaffected inequalities with slack stay valid for sufficiently small $`\epsilon`$, and increasing a variable only lowers its line. At a maximum the directional derivative gives
```math
 \frac{m+1}{a^2}\le\sum_{n\text{ a contact of }m}\frac1{(n-a)^2}
 <\frac1{m(a-Q)-1/2}.
```
For the last step integrate the convex function $`u^{-2}`$ on the unit intervals centered at $`n-a`$. Thus $`a^2-m(m+1)(a-Q)+(m+1)/2>0`$. For $`m=3,4,5`$ this quadratic is negative at both ends of $`[q_m,b]`$ with $`b=9,14,21`$, respectively. So $`a>b`$ and $`n\ge B`$. Any contact of $`i>m`$ with $`i\lt L`$ and $`x_i>q_i`$ occurs at or after every contact of $`m`$, by comparing the two lines at the two contacts. Both lines are available there.

Fix an integer $`h`$ with $`m\lt h\le L`$ such that $`x_i>q_i`$ for $`m\le i\lt h`$. Use
```math
 D=m(B-Q),\qquad X=B/D,\qquad M_h=1+\frac{m+h+1}{2D},\qquad
 Y_h=\frac{c_{h-1}}{q_{c_{h-1}}}
 =\frac1{h+1}+\frac{q_h}{h(h+1)d_h}.
```

**Block estimate.** We have
```math
 \sum_{i=m}^{h-1}\frac1{x_i}\le M_h(X-1/h). \tag{3}
```
If also $`x_h\le q_h`$, then
```math
 \frac{(h-m)(m+h+1)}{(h+1)q_h+mQ}
 \le\sum_{i=m}^{h-1}\frac1{x_i}\le M_h(X-Y_h). \tag{4}
```

*Proof.* Form the upper envelope
```math
 F(u)=\max_{m-1\le i\lt h}(i+1)(u-x_i).
```
It is positive on $`[B,\infty)`$ and $`u/F(u)`$ is nonincreasing there. Move each $`x_i`$ with $`m\le i\lt h`$ down at speed
```math
 w_i=x_i/(1+(i+1)/D).
```
At each contact $`n`$ of these indices increase $`x_n`$ at the largest of the required speeds $`(i+1)w_i`$, counting $`n`$ only once. As before this gives a feasible direction, since all entries being lowered have slack in their own bounds and all contacts are outside the block. At a contact with chosen index $`i`$, we have $`F(n)=x_n\ge D`$ and $`F(n+1)\ge F(n)+i+1`$. Thus the rate of cost there is at most
```math
 \frac{(i+1)w_i}{F(n)^2}
 \le\frac{(i+1)x_i}{F(n)(F(n)+i+1)}
 \le\frac n{F(n)}-\frac{n+1}{F(n+1)}.
```
Sum over contacts, inserting the other nonnegative differences. The initial term is at most $`X`$ by the line of slope $`m`$. The subtracted term is at least $`1/h`$, since all slopes are at most $`h`$ and all intercepts negative. If $`x_h\le q_h`$, there are no contacts of the block at or beyond $`c_{h-1}`$, as the line from $`h`$ is strictly above every moved line there. If $`c_{h-1}\le B`$ this is already impossible, since $`m`$ has a contact. Otherwise we telescope up to $`c_{h-1}`$ and subtract at least $`Y_h`$, because $`F(c_{h-1})\le q_{c_{h-1}}`$.

At a maximum the rate of gain is no larger than this cost. Since both factors in the sum on the left below are decreasing in $`i`$, the elementary inequality for similarly ordered lists and convexity of the reciprocal give
```math
 \sum_{i=m}^{h-1}\frac1{x_i}\frac1{1+(i+1)/D}
 \ \ge\ \frac1{M_h}\sum_{i=m}^{h-1}\frac1{x_i}.
```
This proves the upper bounds.

For the lower bound in (4), take any contact of $`i`$ in the block, meaning $`m\le i\lt h`$. Its line is at least as high there as both lines from $`m-1`$ and $`h`$. Interpolating those lines to slope $`i+1`$ gives
```math
 x_i\le q_h-\frac{m(h-i)}{(h-m+1)(i+1)}(q_h-Q).
```
The average of $`(h-i)/(i+1)=(h+1)/(i+1)-1`$ on this block is at least $`(h-m+1)/(m+h+1)`$ by convexity. Hence the mean of $`x_i`$ is at most $`((h+1)q_h+mQ)/(m+h+1)`$. Taking reciprocals gives (4). ∎

## 4. Grouping the tail by values

Write $`H(u)=(1+\log u)/u`$. We claim
```math
 \sum_{n=L}^N\frac1{x_n}\le T,\qquad
 T=H(m)+H(L+1)+\frac1{4m^2}. \tag{5}
```
Start with $`k_{-1}=m-1`$, $`k_0=L`$. At each index $`b=k_j\le N`$ set $`k_{j+1}=\lfloor x_b\rfloor+1`$. These indices grow since $`x_b\ge m(b-Q)\ge2b`$ for $`b\ge L`$. The last inequality uses $`L>2Q`$ for $`m\ge4`$ and $`L=11,Q=2`$ for $`m=3`$.

Put $`u=k_{j-1}+1`$, $`z=x_{k_{j-1}}`$, $`w=x_b`$. By order and (1), the contribution of $`b\le n\lt k_{j+1}`$ with $`n\le N`$ is at most
```math
 \int_{b-1}^{w}\frac{dv}{\max\{w,u(v-z)\}}
 =H(u)-\frac{b-1-z}{w}+\frac1u\log(1-z/w).
```
Indeed the integrand decreases, and the break $`z+w/u`$ lies between $`b`$ and $`w`$ since $`w\ge u(b-z)`$, $`z\lt b`$, $`w\ge2b`$ and $`u\ge3`$. In the first block keep the subtraction $`(L-1-Q)/x_L`$ and discard the logarithm. In all later blocks the two last terms together are nonpositive, since $`z\ge u`$ and $`z\lt b`$.

The first two $`H`$ terms give $`H(m)+H(L+1)`$. To estimate any remaining terms put $`y=x_L`$ and $`\mu=8/3`$. We have $`k_1>y`$, and for $`b=k_j`$ with $`j\ge1`$,
```math
 k_{j+1}>m(b-Q)\ge \left(m-\frac Q{L-Q}\right)b\ge\mu b,
```
using $`b\ge m(L-Q)`$ and the same bounds on $`L,Q`$. Since $`H`$ decreases, the remaining terms, less the first subtraction, are at most
```math
 \sum_{r\ge0}H(\mu^r y)-\frac{L-1-Q}{y}
 \le \frac{(8/5)(1+\log y)+1-(2m+2)}{y}.
```
Here $`\mu\log\mu/(\mu-1)^2<1`$ and $`L-1-Q=(m+1)d_m\ge2m+2`$. Maximizing in $`y>0`$ gives $`(8/5)\exp(-5(2m+1)/8)<1/(4m^2)`$. The inequality holds at 3 and the ratio decreases after that. This proves (5).

## 5. Excluding every later first deviation

We give two explicit tests. Choose integers $`m\lt K\le L`$ and $`P\ge L-1`$. A sum from $`L`$ to $`L-1`$ means zero. A first return $`x_h\le q_h`$ with $`m\lt h\lt K`$ is impossible by (4) if
```math
 \frac{(h-m)(m+h+1)}{(h+1)q_h+mQ}>M_h(X-Y_h)
 \qquad(m\lt h\lt K). \tag{6}
```
If this test passes, (3) at $`K`$ holds. Take $`T'\ge T`$ such that
```math
 \sum_{i=L}^P\frac1{m(i-Q)}\le T'.
```
The test for the remaining case is
```math
 \sum_{i=m}^{K-1}\frac1{q_i}+\sum_{i=L}^P\frac1{q_i}
 >M_K(X-1/K)+T'. \tag{7}
```
Indeed the terms from $`K`$ through $`L-1`$ cannot give any gain over $`q`$. If $`N\ge P`$, (3), (5) and (7) give a strict loss. If $`N\lt P`$, we still have
```math
 \sum_{i=L}^N\frac1{x_i}\le T'-\sum_{i=N+1}^P\frac1{m(i-Q)}
 \le T'-\sum_{i=N+1}^P\frac1{q_i},
```
using the line of slope $`m`$ twice. Thus (7) gives a strict loss in this case too. This contradicts maximality.

We first verify both tests for $`m\ge256`$. Use $`K=4m`$, $`P=L-1`$ and $`T'=T`$. Since $`L>2q_m\ge(6/5)m^{3/2}`$, this is allowed. For $`m\lt h\le K`$ we have $`M_h<1.02`$ since $`D=m(L-Q)>m q_m`$. Also $`X\le Y_m\le 1.8/(m+1)`$ by (2).

The left side of (6) is at least $`(h-m)/q_h`$. When $`m\lt h\le 5m/4`$, the formula for $`Y`$ gives
```math
\begin{aligned}
 \frac{q_h(Y_m-Y_h)}{h-m}
 &\le\frac{q_h}{h(h+1)}
  \left(\frac h{m+1}+\frac45\frac{m+h+1}{m+1}\right)
  +\frac{16}{25}\frac m{h+1}\\
 &\le 0.6\,m^{-1/3}(1.25+0.8\cdot2.25)+0.64<0.94.
\end{aligned}
```
For the first line, replace $`q_h`$ by $`q_m`$ in the subtracted second term of $`Y_h`$. Subtract the fractions by first changing the factor $`1/(m(m+1))`$ to $`1/(h(h+1))`$, then $`1/d_m`$ to $`1/d_h`$. Use $`d_h-d_m\le h-m`$ and the last bound of (2) at both indices. This proves (6) for such $`h`$. For $`5m/4\le h\le4m`$, set $`r=h/m`$. By (2)
```math
 \frac{m(h-m)}{q_h}\ge \frac53 m^{1/3}(1-1/r)r^{-2/3}>1.7 .
```
The minimum of the last two factors is at an endpoint of $`[5/4,4]`$. In contrast $`mM_h(X-Y_h)<1.02(1.8-1/4)<1.6`$.

For (7), summing the reciprocal upper bound on $`q_i`$ by integration gives
```math
 m\sum_{i=m}^{4m-1}\frac1{q_i}
 \ge \tfrac52(1-4^{-2/3})m^{1/3}>1.5m^{1/3}.
```
The first term on the right of (7) times $`m`$ is less than $`1.6`$. Also $`mH(L+1)<0.6`$, since $`mH((6/5)m^{3/2})`$ decreases from a value below $`0.6`$ at 256. Thus the right side times $`m`$ is below $`\log m+3.3`$, smaller than $`1.5m^{1/3}`$ at 256 and thereafter by differentiation.

## 6. The finite arithmetic

For $`3\le m\le255`$ the [integer and rational checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/levine-osullivan-finch/check.py) verifies (6) and (7). It uses only the formulas above and the following explicit rounding conventions. These checks involve a single variable $`h`$ for each $`m`$. There is no enumeration of feasible vectors.

* Take $`K=\min(L,8m)`$. If (6) fails for some $`m\lt h\lt K`$, shorten $`K`$ to the first such $`h`$. Only the strictly smaller indices are needed in (6). The checker requires $`K>m`$ and checks (7) with the actual $`K`$.
* Put $`P=\max(L-1,\min(4000,Q+4m(L-1-Q)))`$. Start with the upper bound $`T'`$ for $`T`$ obtained by rounding the two logarithms up as described below. Increase it, if necessary, to the sum of the rounded-up terms $`1/(m(i-Q))`$ from $`L`$ to $`P`$.
* For $`\log v`$, write $`v=2^b u`$ with $`1\le u<2`$ and put $`r=(u-1)/(u+1)`$. An upper bound is $`25b/36+2r+2r^3/(3(1-r^2))`$. Indeed the power series for $`\log((1+r)/(1-r))`$ has positive terms, with all denominators after the first at least 3. The same bound at $`r=1/3`$ gives $`\log 2\le25/36`$.
* Round the summands on the left of (7) down, and the terms used to increase $`T'`$ up, to multiples of $`10^{-10}`$. Use exact rational comparisons otherwise.

This excludes every first deviation. By Section 1 the maximizing vector is unique. ∎

## 7. Equality for infinite sequences

In fact $`q`$ is also the unique infinite maximizer among **nondecreasing positive real sequences** satisfying (1) at every index. In particular there is no other maximizing $`\kappa`$-sequence. Strictness at each finite length alone would not give this.

Suppose there is equality. By the finite theorem and passage to the limit, the sequence maximizes even among feasible infinite sequences without an order constraint. At a first difference $`m`$ the same proof now applies. To justify the perturbations, any fixed finite group of indices can have contacts at only finitely many later indices. The unchanged line from a larger index eventually exceeds all their lines, even after decreasing the chosen entries by any amounts up to 1. For the repairs of Section 2 take this larger slope also above the new line, so that only finitely many coordinates cost anything. In the other perturbations one can first choose the larger index beyond the block, then increase the finitely many contacts as before. Increasing a contact relaxes its own line, and for indices beyond the finite cutoff the old entries still dominate the perturbed lines. Thus all derivatives used are finite sums. In (5) one sums all the blocks, and in Section 5 one uses the case $`N\ge P`$. The same strict contradiction follows. ∎
