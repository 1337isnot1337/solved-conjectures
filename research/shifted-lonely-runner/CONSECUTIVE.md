# Consecutive runners near a common start

OpenAI Codex and Cinna Davis · 27 December 2026 · [Issue 110](https://github.com/1337isnot1337/solved-conjectures/issues/110)

Let $`N\ge 3`$. For the speeds $`1,\ldots,N-1`$ and phases $`s_v`$ modulo one, set
```math
 F(s)=\max_t\min_{1\le v\lt N}\|vt+s_v\|,\qquad
 R(s)=\min_\tau\max_{1\le v\lt N}\|s_v+v\tau\|.
```
The norm denotes distance to the nearest integer. Both parameters are invariant under a common time translation. How far must one move from a common start to get a strict improvement $`F(s)\lt 1/N`$?

**Theorem.** Each of the following is a necessary condition for strict improvement.

1. For every odd $`N\ge 29`$,
```math
 N R(s)\gt \min\left\{\frac{N-4}{N+4},\ \frac34+\frac1{4(N-7)}\right\}\ \ge\ \frac34 .
```
2. For every $`N\gt 80`$ coprime to $`30`$,
```math
                  N R(s)\gt \frac{N-40}{N+40}.
```
3. For every fixed $`0\lt \theta\lt 1/2`$ and all sufficiently large $`N`$, without a parity or primality assumption,
```math
                    N R(s)\gt 1-N^{-1/2+\theta}.
```

[Fang, Theorem 2](https://hexagonmath.org/pdf/2611.01186v1#page=2) proves $`N R(s)\gt 2(N+1)/(3N-1)`$ for primes at which doubling modulo sign has odd order. We use the complementary pairs at denominator $`N`$ and, in addition, compare them with pairs at nearby *larger* denominators. Part 1 applies for instance to the 58-runner consecutive tuple, with $`N=59`$. These are obstructions to small perturbations. They give no lower bound on the best radius over arbitrary phases and speeds in [Zhang's Question 8.5](https://arxiv.org/pdf/2608.13599v3#page=18).

## 1. Signs forced by doubling

Suppose $`F(s)\lt 1/N`$ and $`N R(s)\le r`$. Choose an integer $`J\ge1`$ such that
```math
     N\ge 9,\qquad 2J\lt N,\qquad 0\le r\le\frac{N-J}{N+J}.       \tag{1}
```
Translate time and use real representatives $`s_v=h_v/N`$, $`|h_v|\le r`$. All displacements below are measured in units of $`1/N`$, so we need a distance strictly below one modulo $`N`$.

Call $`1\le i\lt N`$ a unit if $`\gcd(i,N)=1`$. For every unit, $`h_i`$ and $`h_{N-i}`$ have the same strict sign $`\sigma_i`$. Indeed take $`ik\equiv1\pmod N`$ and consider $`t=\pm k/N`$. The only eligible speeds are $`i,N-i`$ since all others start at distance at least two in the scaled units, and the corrections have magnitude less than one. At one time we need $`h_i\lt 0`$ or $`h_{N-i}\gt 0`$, and at the other we need $`h_i\gt 0`$ or $`h_{N-i}\lt 0`$.

Put $`x_i=|h_i|/i`$ and $`H_i=|h_{N-i}|`$ for all indices. For every unit $`i\le J`$,
```math
 x_i\lt \frac{H_i}{N-i}\le\frac1{N+J},\qquad
 \mathop{\mathrm{sgn}}(h_{N-2i})=-\sigma_i,\qquad
 H_{2i}+(N-2i)x_i\gt 1.                                          \tag{2}
```
In particular $`H_i+H_{2i}\gt 1`$. The assertion on $`h_{N-2i}`$ does not require $`2i`$ to be a unit.

To see this, reflect all phases if needed so $`h_i,h_{N-i}\gt 0`$. At
```math
                 t=k/N+z/N,\qquad z=-H_i/(N-i),
```
we have $`|z|\le1/(N+J)`$ by (1). The total correction $`h_v+v z`$ has magnitude at most $`r+(N-1)/(N+J)\lt 2`$. Thus only nominal residues $`\pm1,\pm2`$ can help. At speed $`N-i`$ the displacement is $`-1`$. At speed $`2i`$ it is at least $`2-r-2i/(N+J)\ge1`$. At speed $`N-2i`$ it is at most $`-2+r\lt -1`$. Therefore $`1+h_i+i z\lt 1`$ is necessary.

Now put $`t=-k/N-x_i/N`$, so the correction for runner $`v`$ is $`h_v-v x_i`$ in scaled units. The bound just proved keeps the same four possible speeds. Runner $`i`$ has displacement $`-1`$, runner $`N-i`$ has displacement $`1+H_i-(N-i)x_i\gt 1`$, and runner $`2i`$ has displacement at most $`-2+r\lt -1`$. Hence
```math
                  2+h_{N-2i}-(N-2i)x_i\lt 1.
```
This gives both remaining assertions in (2), since $`(N-2i)x_i\lt 1`$. In these comparisons all displayed lifts originating at $`\pm1,\pm2`$ have magnitude less than four, so no other multiple of $`N`$ intervenes.

## 2. A comparison between nearby denominators

Let $`1\le b\lt a\le J`$ with $`2b\ge a`$, where $`a`$ is a unit and $`\gcd(a,N-b)=1`$. Use $`u_j=\sigma_a h_j`$ to orient the phases so $`u_a\gt 0`$. Then
```math
 \text{either}\quad
 u_{N-b}\gt (N-b)x_a-\frac{a-b}{a}
 \qquad\text{or}\qquad
 u_{N-a-b}\gt \frac ba+(N-a-b)x_a.                              \tag{3}
```

Write $`c=a-b`$, $`L=N+c`$. Choose $`ak\equiv1\pmod L`$ and test the oriented phases at
```math
            t=k/L+z/N,\qquad z=\frac{c}{aL}-x_a .
```
Here $`|z|\le1/(N+J)`$ by (2) and $`c/a\le1/2`$. As $`1\le v\lt N\lt L`$, there is no zero nominal residue modulo $`L`$. A residue at distance at least three gives scaled distance at least
```math
             \frac{3N}{N+J}-r-\frac{N-1}{N+J}\gt 1.
```
The four remaining residues $`1,2,-1,-2`$ correspond to $`a,2a,N-b,N-a-b`$. Their corrected displacements are respectively
```math
 1,\quad 2-2u_a+u_{2a},\quad
 -1+\frac ca+u_{N-b}-(N-b)x_a,\quad
 -1-\frac ba+u_{N-a-b}-(N-a-b)x_a.
```
The second is at least $`2-2a/(N+J)-r\ge1`$. Again all four lifts have magnitude less than four. One of the last two must exceed $`-1`$, proving (3).

Two consequences will be useful. If $`h_{N-b}`$ has sign opposite to $`\sigma_a`$ and $`H_b+(N-b)x_a\ge 1-b/a`$, only the second alternative of (3) is possible. In particular
```math
 \mathop{\mathrm{sgn}}(h_{N-a-b})=\sigma_a,\qquad
 H_{a+b}\gt \frac ba+(N-a-b)x_a.                                 \tag{4}
```
Also, if $`(a-b)/a\le 1-r`$, then
```math
                  \mathop{\mathrm{sgn}}(h_{N-b})=\sigma_a.        \tag{5}
```
Indeed (2) gives $`(N-2a)x_a\gt 1-r`$. The second alternative of (3) would require a phase greater than one, and the right side of its first alternative is positive.

## 3. Odd moduli

Take $`J=4`$ and $`r`$ equal to the minimum in part 1. Indices $`1,2,4,8`$ are units. By (2), $`\sigma_4=-\sigma_2`$,
```math
             H_2\gt 1-r,\qquad x_4\gt \frac{1-r}{N-8}.
```
The comparison with $`a=4,b=2`$ applies because $`N-2`$ is odd. The required threshold in (4) is passed, since
```math
 H_2+(N-2)x_4\gt
 \frac{2(N-5)}{N-8}(1-r)\ge\frac12.
```
For the last inequality use $`1-r\ge(N-8)/(4(N-7))`$. We obtain
```math
 r\ge H_6\gt \frac12+(N-6)x_4\gt
      \frac12+\frac{N-6}{N-8}(1-r)\ge r .
```
The last comparison is just $`r\le(3N-20)/(4N-28)`$. This proves part 1.

## 4. A finite contradiction for moduli coprime to 30

Take $`J=40`$ and $`r=(N-40)/(N+40)`$. We use (4) at $`(a,b)=(2i,i)`$ for $`i=2,4,6,12`$. Each pair meets the coprimality conditions. By (2), $`\sigma_{2i}=-\sigma_i`$. If $`H_i\ge1/2`$, (4) forces
```math
                           \sigma_{3i}=\sigma_{2i}.
```
For the same conclusion, it suffices to have $`H_{2i}\ge1/2`$ when $`2i`$ is also on the list. Indeed apply the implication at $`2i`$ and undo doubling on the resulting signs. One of $`H_i,H_{2i}`$ exceeds $`1/2`$. We deduce
```math
           \sigma_6=-\sigma_2,\qquad \sigma_{18}=-\sigma_6=\sigma_2.
```
For $`i=2,4,6`$ we also have $`H_{4i}\gt 1/2`$. Otherwise $`(N-4i)x_{2i}\gt 1/2`$ by (2), so (4) at $`(2i,i)`$ forces $`H_{3i}\gt 1/2+(N-3i)x_{2i}\gt 1`$, impossible. This gives the strict bounds on $`H_8,H_{16},H_{24}`$ used below.

Write $`s=\sigma_2`$, so $`\sigma_8=s`$ and $`\sigma_{16}=-s`$ by doubling.

* Suppose $`\sigma_{10}\ne\sigma_8`$. Take $`(a,b)=(10,8)`$ or $`(20,16)`$. At least one has $`\gcd(a,N-b)=1`$ since $`N`$ is odd and $`8,16`$ differ modulo five. In both cases $`H_b\gt 1/2`$, and the signs remain opposite after doubling. Thus (4) gives $`\sigma_{18}=\sigma_{10}`$, undoing one doubling if needed. This contradicts $`\sigma_{18}=s`$. Hence $`\sigma_{10}=s`$.
* Now $`\sigma_{10}\ne\sigma_6`$. If $`N\not\equiv4\pmod5`$, take $`(a,b)=(40,24)`$, with $`H_{24}\gt 1/2`$. If $`N\equiv4\pmod5`$, take $`(10,6)`$ or $`(20,12)`$ with $`H_b\gt 1/2`$, possible since $`H_6+H_{12}\gt 1`$. These choices have $`\gcd(a,N-b)=1`$. The signs are opposite and $`1-b/a=2/5`$. Applying (4) and undoing any doublings gives $`\sigma_{16}=\sigma_{10}`$, a contradiction.

All the indices used for signs are units since their prime factors belong to $`\{2,3,5\}`$. The largest doubled sign used is $`\sigma_{64}`$, obtained by doubling at $`32`$. This proves part 2.

## 5. All sufficiently large moduli

Fix $`0\lt \theta\lt 1/2`$. Put
```math
 \epsilon=N^{-1/2+\theta},\qquad r=1-\epsilon,\qquad
 J=\lfloor\epsilon N/2\rfloor .
```
For sufficiently large $`N`$, we have $`0\lt \epsilon\lt 1/2`$ and (1) holds. We use (5) to propagate a sign from a unit $`j`$ to an index just beyond $`2j`$.

We need only the following elementary estimate. For all sufficiently large $`N`$, every real interval of length at least $`N^{2\theta}/16`$ contains an integer prime to any one prescribed positive integer $`M\le N^3`$. Indeed among $`H`$ consecutive integers inclusion-exclusion gives at least
```math
                      H\,2^{-\omega(M)}-2^{\omega(M)}
```
integers prime to $`M`$, where $`\omega(M)`$ counts distinct prime divisors. The main product is at least $`2^{-\omega(M)}`$ and each subset gives error at most one. For fixed $`\theta`$, one has $`4^{\omega(M)}\le C_\theta M^{\theta/3}\le C_\theta N^\theta`$ by treating primes $`p\lt 4^{3/\theta}`$ separately. Thus the lower bound is positive for $`H\ge N^{2\theta}/16-2`$.

Choose a unit $`j`$ between $`\epsilon N/16`$ and $`\epsilon N/8`$, using the estimate with $`M=N`$. Start at $`b=j`$. While $`b\le2j`$, choose
```math
 b\lt a\le b+\epsilon j,\qquad
 \gcd\big(a,N(N-b)(N-2j)\big)=1.
```
This is possible since $`\epsilon j\ge N^{2\theta}/16`$. All chosen indices are at most $`(2+\epsilon)j\le J`$. Since $`(a-b)/a\le\epsilon`$, (5) gives $`\sigma_a=\sigma_b`$. Set $`b=a`$ and continue. The indices strictly increase, so the first $`a\gt 2j`$ exists and has sign $`\sigma_j`$.

For this last $`a`$ we also have $`\gcd(a,N-2j)=1`$ and $`0\lt (a-2j)/a\le\epsilon`$. Using (5) with $`b=2j`$ gives $`\mathop{\mathrm{sgn}}(h_{N-2j})=\sigma_a=\sigma_j`$. This contradicts (2) at $`j`$, whether or not $`2j`$ is a unit. This proves part 3.
