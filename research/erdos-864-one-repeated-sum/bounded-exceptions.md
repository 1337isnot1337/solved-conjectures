# A bounded exceptional set for fourfold sums of dense Sidon sets

[Tracking issue #1120](https://github.com/1337isnot1337/solved-conjectures/issues/1120#issuecomment-7649069331) · [Earlier exceptional-shift estimate](fourfold-exceptional-shifts.md) · [Finite checks](check-bounded-exceptions.py)

**Partial theorem toward [Erdős 864](https://www.erdosproblems.com/864), 12 December 2026.** For any fixed accuracy, the number of exceptions in the fourfold representation law below is bounded independently of the interval length. The four sets may differ. In particular, for a nearly maximal Sidon set only boundedly many interior reflection parameters can evade the four-term obstruction, even with small deletions chosen separately for each parameter.

A single exceptional parameter might still suffice for a counterexample. The theorem gives no answer for all sets in [Erdős's question, pp. 39–40](https://hrj.episciences.org/125/pdf#page=6).

## Statement

Write $`[M]=\{1,\ldots,M\}`$. In a Sidon set every unordered sum, including each diagonal sum, has a unique representation. Equivalently, every nonzero ordered difference has at most one representation. Define the tent and the fourfold density by

```math
p(v)=\max(0,1-|v-1|),\qquad
F(v)=\int_0^1\int_0^1 p(v-u-w)\,du\,dw.
```

Thus $`F`$ is continuous, 1-Lipschitz and positive on $`(0,4)`$. For example, taking each of four summands close to $`v/4`$ shows positivity there.

**Theorem.** Let $`0\lt\epsilon\le1`$. For all sufficiently large $`M`$, let $`B_1,B_2,B_3,B_4\subseteq[M]`$ be Sidon sets, each of size at least $`(1-10^{-6}\epsilon^2)\sqrt M`$. For each integer $`s`$ put

```math
R(s)=\#\{(x_1,x_2,x_3,x_4)\in B_1\times B_2\times B_3\times B_4:
          x_1+x_2+x_3+x_4=s\}.
```

With an absolute implied constant,

```math
\#\{s\in\mathbb Z: |R(s)/M-F(s/M)|\gt\epsilon\}
=O(\epsilon^{-6}). \tag{1}
```

One can negate any $`j`$ of the four variables by reflecting their sets in $`M+1`$ and replacing the target by $`s+j(M+1)`$. This includes all sign choices with the corresponding change in the argument of $`F`$.

The starting point is the elementary second-moment inequality behind the Erdős–Turán bound. The useful choice of shifts is the **difference of the set of exceptional targets and a short piece of the second Sidon set**, counted with multiplicity. If there are many targets in one short interval, this difference supplies enough shifts to force an almost constant density on a translate of the first interval. Summing over the pieces recovers the tent.

## Two finite estimates

For a Sidon set $`B`$ and a nonnegative finitely supported function $`w`$ on the integers, with counting-measure convolution,

```math
\sum_z (1_B*w)(z)^2\le
\left(\sum_z w(z)\right)^2+|B|\sum_z w(z)^2 . \tag{2}
```

Indeed a pair of distinct shifts contributes at most once, and equal shifts contribute $`|B|`$ times. In particular for any two Sidon sets $`B,C`$,

```math
\sum_z (1_B*1_C)(z)^2\le 2|B||C| . \tag{3}
```

For (3) the diagonal contributes $`|B||C|`$, and the off-diagonal contribution is at most the smaller of $`|B|(|B|-1)`$ and $`|C|(|C|-1)`$.

Put $`a_i=|B_i|/\sqrt M`$ and $`\eta=10^{-6}\epsilon^2`$. We need $`a_i\le2`$, immediate by counting positive differences, and the following interval estimate, with $`I`$ ranging over intervals in $`[0,1]`$ with any choice of endpoints.

```math
D_i=\sup_I\left|
\frac{\#\{x\in B_i:x/M\in I\}}{\sqrt M}-|I|
\right|\le\sqrt{2\eta}+o(1). \tag{4}
```

Here $`|I|`$ means length. To see this, let $`r=\lceil M^{3/4}\rceil`$ and $`v=1_{B_i}*1_{[r]}`$. By (2),

```math
\frac1M\sum_{z=1}^{M+r}
 \left(\frac{\sqrt M}{r}v(z)-1\right)^2
 \le 2(1-a_i)+|B_i|/r+r/M .
```

Consequently the normalized mass $`\sum_{z\in J}v(z)/(r\sqrt M)`$ in any subinterval $`J`$ of $`[M+r]`$ differs from $`\#J/M`$ by at most $`\sqrt{2\eta}+o(1)`$ by Cauchy–Schwarz. Enlarging and shrinking the desired interval of indices by $`r`$ at its ends sandwiches the unsmoothed mass, at a length cost $`O((r+1)/M)`$. This proves (4), uniformly over the sets.

## Averaging arbitrary nearby targets

Let $`L`$ be a positive integer, $`h=1/L`$, and let $`T`$ be any $`m\ge1`$ distinct integers with $`s/M\in[t,t+h]`$ for every $`s\in T`$. Write

```math
P(z)=\frac1m\sum_{s\in T}(1_{B_1}*1_{B_2})(s-z),
\qquad
\|g\|_{2,M}^2=M^{-1}\sum_{z\in\mathbb Z}|g(z)|^2 .
```

For $`1\le j\le L`$ take $`I_j=((j-1)h,jh]`$ and let $`X_j`$ consist of $`x\in B_2`$ with $`x/M\in I_j`$. Write $`b_j=|X_j|/\sqrt M`$ and let $`P_j`$ be the part of $`P`$ coming from $`X_j`$. Put $`w_j=1_T*1_{-X_j}`$. Then $`mP_j=1_{-B_1}*w_j`$. We have

```math
\sum_z w_j(z)=m|X_j|,\qquad
\sum_z w_j(z)^2\le m|X_j|+m(m-1).
```

The second inequality follows by fixing the two targets. For different targets there is at most one matching difference in $`X_j`$. Applying (2) gives

```math
\|P_j\|_{2,M}^2\le b_j^2+a_1 b_j/m+a_1/\sqrt M .
```

The support of $`P_j`$ lies where $`z/M`$ belongs to

```math
J_j=[t-jh-1,\ t+h-(j-1)h].
```

Let $`U_j(z)=1_{J_j}(z/M)`$. The normalized total mass of $`P_j`$ is $`a_1 b_j`$, and $`\|U_j\|_{2,M}^2\le1+2h+1/M`$. Expanding the square therefore gives

```math
\|P_j-b_jU_j\|_{2,M}^2
 \le b_j^2(2h+1/M+2\eta)+a_1 b_j/m+a_1/\sqrt M .
```

With $`W=\sum_j b_jU_j`$, the triangle inequality and $`\sum_j\sqrt{b_j}\le\sqrt{L a_2}`$ now give

```math
\|P-W\|_{2,M}\le
 a_2\sqrt{2h+1/M+2\eta}+
 \sqrt{a_1a_2 L/m}+
 L\sqrt{a_1} M^{-1/4}. \tag{5}
```

For each $`z`$, the bins $`I_j`$ for which $`U_j(z)=1`$ are consecutive. Their union contains the part of $`(0,1]`$ where $`0\le t-z/M-u\le1`$ and is contained in the part where $`-2h\le t-z/M-u\le1+h`$. This follows by substituting the endpoints of $`J_j`$. The inner interval has length $`p(t-z/M)`$ and the added length is at most $`3h`$. Applying (4) once to this union gives

```math
\left|W(z)-p(t-z/M)\right|\le D_2+3h . \tag{6}
```

## Completion of the count

Write $`V=1_{B_3}*1_{B_4}`$. Then $`\|V\|_{2,M}\le\sqrt{2a_3a_4}`$ by (3) and its normalized total mass is $`a_3a_4`$. The average of $`R(s)/M`$ over $`T`$ is $`M^{-1}\sum_z P(z)V(z)`$. Replacing $`P`$ by $`W`$ costs at most $`\sqrt{2a_3a_4}`$ times (5). Replacing $`W`$ by the tent then costs at most $`a_3a_4(D_2+3h)`$ by (6).

Integrating the superlevel intervals of the tent, first in $`x_4/M`$ and then in $`x_3/M`$, shows that replacing the last two empirical measures by Lebesgue measure costs at most $`a_3D_4+D_3`$. The resulting value is $`F(t)`$, within $`h`$ of each $`F(s/M)`$. Hence

```math
\begin{aligned}
\left|\frac1m\sum_{s\in T}\big(R(s)/M-F(s/M)\big)\right|
&\le\sqrt{2a_3a_4}\left(
 a_2\sqrt{2h+1/M+2\eta}+
 \sqrt{a_1a_2 L/m}+
 L\sqrt{a_1} M^{-1/4}\right) \\{}
&\quad +a_3a_4(D_2+3h)+a_3D_4+D_3+h .
\end{aligned} \tag{7}
```

Choose $`L=\lceil10^4/\epsilon^2\rceil`$. For sufficiently large $`M`$ we have $`D_i\le\epsilon/100`$. If $`m\ge10^4 L/\epsilon^2`$, the right side of (7) is strictly below $`\epsilon`$. Indeed, using $`a_i\le2`$, the first two terms within the parentheses contribute together less than $`0.15\epsilon`$ after multiplication by $`\sqrt{2a_3a_4}`$ for sufficiently large $`M`$, and the last term there tends to zero. The terms on the second line total less than $`0.08\epsilon`$.

All possible exceptions are in $`[0,4M]`$. Partition the normalized range into $`4L`$ intervals of length $`h`$, including the last right endpoint. In each interval separate the two signs of the deviation. Each sign has fewer than $`10^4 L/\epsilon^2`$ exceptions, since otherwise that set of targets contradicts (7). This proves (1).

## Three summands and sharpness of the exception counts

There is a corresponding three-variable estimate. With the same size assumptions on $`B_1,B_3,B_4`$, let $`R_3`$ count their ordered sums and put

```math
F_3(v)=\int_0^1\int_0^1 1_{[0,1]}(v-u-w)\,du\,dw.
```

For fixed $`\epsilon`$ there are at most $`O(\epsilon^{-4}\sqrt M)`$ integers with $`|R_3(s)/\sqrt M-F_3(s/M)|\gt\epsilon`$.

Indeed for the same $`T`$ and $`h`$ as in (7), put $`P_0=\sqrt M\,1_{-B_1}*1_T/m`$ and $`U_0(z)=1_{[t-1,t+h]}(z/M)`$. This time (2) applies directly. We have

```math
\|P_0\|_{2,M}^2\le 1+|B_1|/m,\qquad
\|P_0-U_0\|_{2,M}^2\le h+1/M+2\eta+|B_1|/m.
```

The second bound uses the support and the normalized mass $`a_1`$. Pairing with $`V`$ as before costs at most $`\sqrt{2a_3a_4}`$ times the square root of the latter bound. The remaining sum against $`U_0`$ differs by at most $`a_3D_4+D_3`$ from the area in the unit square where $`t-1\le u+w\le t+h`$. For every $`s\in T`$ that area differs from $`F_3(s/M)`$ by at most $`h`$, since the density of $`u+w`$ is at most one. For $`m\ge10^4\sqrt M/\epsilon^2`$ the total error is below $`\epsilon`$. Separating signs in $`3L`$ bins proves the estimate.

For general choices of the sets the two orders in $`M`$ cannot be improved. Take one Sidon set $`B`$ with $`k=|B|\sim\sqrt M`$ and its reflection as needed. Such sets are given, for example, by the [Ruzsa construction](ruzsa-reflections.md) in intervals of length $`p(p-1)`$ for primes $`p`$, translating by one. For each $`a\in B`$, the equation $`x+y-z=a`$ has exactly $`2k-1`$ solutions in $`B`$, by Sidon uniqueness. Also $`x+y-z-w=0`$ has exactly $`2k^2-k`$ solutions. The two continuous densities are at most one. Thus for any fixed sufficiently small error the triple estimate needs at least $`k`$ exceptions, and (1) needs at least one. These examples concern the representation laws. They do not produce a missing reflection parameter.

## A single dense set and a variable restriction

In fact only $`B_1`$ needs to be nearly maximal if we retain the other three empirical measures. Take any Sidon sets $`B_2,B_3,B_4\subseteq[M]`$. Outside a set of $`O(\epsilon^{-6})`$ integers $`s`$, **every** subset $`X\subseteq B_2`$ satisfies

```math
\left|
 \frac{R_X(s)}M -
 \frac{1}{M^{3/2}}\sum_{x\in X,\ y\in B_3,\ z\in B_4}
 1_{[0,M]}(s-x-y-z)
\right|\le\epsilon ,
```

where $`R_X`$ uses $`X`$ in the second slot. Here the same set of exceptions works even if one chooses $`X`$ after seeing $`s`$.

To prove this, choose a witnessing $`X(s)`$ for each failure, and group targets of like sign in a bin. In the proof of (5), replace $`w_j`$ by the sum over $`s\in T`$ of the indicators of $`s-X_j(s)`$, where $`X_j(s)`$ is the part of $`X(s)`$ in bin $`j`$. Replace $`b_j`$ by the average of $`|X_j(s)|/\sqrt M`$. The diagonal in the square sum changes accordingly. Each pair of distinct targets still contributes at most one, by the Sidon property of $`B_2`$. Hence (5) holds unchanged as an upper bound, since the sum of the new $`b_j`$ is at most $`a_2`$.

At each $`z`$, the envelope $`W(z)`$ counts, with normalization $`1/(m\sqrt M)`$, all selected pairs $`(s,x)`$ for which $`0\le s-x-z\le M`$, and possibly some extra pairs. By the interval inclusions in (6), each extra $`x/M`$ lies in one of the two boundary intervals of width at most $`2h`$ for that target. Indeed $`(s-z-x)/M\in[-2h,1+2h]`$. Each such interval contains at most $`1+2\sqrt{hM}`$ elements of $`B_2`$ by counting positive differences. Thus the second line of (7) is replaced by at most $`a_3a_4(2/\sqrt M+4\sqrt h)`$. The same $`L`$ and bound on $`m`$ again make the total error less than $`\epsilon`$.

## Consequence for reflection

Fix $`0\lt\delta\lt1`$. For a Sidon set $`B\subseteq[M]`$ of size at least $`(1-c_\delta)\sqrt M`$, with $`c_\delta\gt0`$ sufficiently small, all but $`O_\delta(1)`$ integers $`s`$ in $`[(-1+\delta)M,(3-\delta)M]`$ have $`\gg_\delta M`$ representations

```math
x+y+z-w=s,\qquad x,y,z,w\in B .
```

Indeed, reflect the last coordinate and use (1) with $`\epsilon`$ less than half the positive minimum of $`F`$ on $`[\delta,4-\delta/2]`$. The same conclusion holds for $`x+y+z+w=s`$ on $`[\delta M,(4-\delta)M]`$. In each case the **same bounded exceptional set** works for all deletions of at most $`c'_\delta\sqrt M`$ elements, even if the deletion depends on $`s`$. Fixing any one mark in a prescribed slot leaves at most $`2|B|`$ completions, by fixing one more variable so that the two remaining signs agree and using Sidon uniqueness. Over the four slots this loses at most $`8|B|`$ tuples per deleted mark.

In particular, for $`2M+1\le s\le(3-\delta)M`$ the reflected set $`B'\cup(s-B')`$ with these deletions has another repeated sum besides $`s`$ outside the bounded exceptional set. Indeed $`x+y=(s-z)+w`$ uses two marks in the lower block on the left and one in each block on the right. The common value is at most $`2M`$. Likewise for $`2B'\cup(s-2B')`$ with $`s`$ odd, a representation $`x+y+z+w=s`$ causes an even-even versus odd-odd collision at an even sum. Here $`2B'`$ denotes dilation.

The [earlier estimate](fourfold-exceptional-shifts.md) allowed $`O_\delta(\Delta^2 M)`$ exceptional shifts, with $`\Delta=|1-|B|/\sqrt M|+M^{-1/4}`$. A bounded set may still contain precisely the shift a construction needs. Also, (1) assumes near-maximal density of the underlying Sidon sets. Neither point is resolved by this argument.

## Checks and attribution

Written proof by OpenAI Codex for Cinna Davis's collection, without independent review, external refereeing or Lean verification. Run `python3 -B check-bounded-exceptions.py` in this directory. It tests the finite estimates used in the proof of (1) on 1,152 target bins with exact arithmetic. The extensions are written deductions. The proof is independent of this calculation. The [issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1120) documents the source search. The [earlier proof](fourfold-exceptional-shifts.md) uses the Fourier uniformity theorem of Ortega and Prendiville. Here (2) suffices for the interval estimate and for the average over targets.
