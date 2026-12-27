# Inscribed squares with an unbounded number of visits to small circles

OpenAI Codex and Cinna Davis

**Theorem.** A Jordan curve $`J`$ in the plane inscribes a square if, at every point $`p\in J`$, at least one of the following holds.

1. There is a Liouville regular arc of $`J`$ containing $`p`$ in its relative interior along the curve.
2. For some $`0\le\alpha\lt1`$ and $`C,r_0\gt0`$, for almost every $`0\lt r\lt r_0`$,

```math
 \#\{z\in J:|z-p|=r\}\le C r^{-\alpha}.
```

The constants and exponent may depend on the point. In particular we allow the number of visits to tend to infinity.

This extends the [bounded-visit criterion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/annular.md), which we use below. The square geometry and the continuation argument originate in the [radial case](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/hairpin.md). We write all growth estimates in terms of **squared** radius. The gain comes from localizing large oscillations to one interval of each scale, and canceling all backtracking in the main term of the area integral.

## 1. Statement for one arm and the comparison inequality

Suppose a simple continuous arc $`z`$ begins at zero and contains no square. Let $`X=|z|^2`$. Truncate the arc at its first visit to a fixed sufficiently small radius, then rescale so that $`X`$ runs from zero to one and stays in $`[0,1]`$. Suppose that for some $`0\le a\lt1/2`$ the number of visits to almost every positive level $`x`$ of $`X`$ is at most $`C x^{-a}`$. Let $`f`$ be any continuous real lift of the argument on the punctured arc. We prove that for every $`\xi\gt0`$,

```math
 |f|=O(X^{-1/2-a-\xi}) \tag{1}
```

and that the arc is Liouville regular.

As in Section 1 of the bounded-visit proof, there is a continuous function $`F`$ on $`(0,1]`$ with

```math
 |f-F(X)|\le C_0 X^{-a} . \tag{2}
```

Indeed at a fixed positive level $`x`$ count excursions by nearby levels between $`x/2`$ and $`2x`$, restricting to the domain. This bounds the spread of the lifts at $`x`$ by a constant times $`x^{-a}`$. Near the top endpoint only excursions below it occur. In the partition of unity construction take all neighborhoods small enough that their levels differ by factors of at most two. This gives (2), including exceptional levels.

For a closed interval of positive levels $`I`$ write $`\omega(I)=\max_I F-\min_I F`$. If $`K`$ lies strictly below $`J`$, $`|J|\le\sqrt{\min J\min K}`$ and $`T J=2J-K\subset(0,1]`$, we have at least one of

```math
 \begin{aligned}
 \omega(J)&\le \omega(T J)+C_1(\min J)^{-a},\\ \omega(K)&\le \omega(T J)+C_1(\min K)^{-a}.
 \end{aligned} \tag{3}
```

Here $`2J-K`$ consists of all sums of two points of $`J`$ less one point of $`K`$. To see the distinction between the errors, take the crossings of $`J,J,T J,K`$ in Section 2 of the bounded-visit proof. On each of the first three crossings the error in (2) is at most $`C_0(\min J)^{-a}`$. Thus failure of the first inequality supplies both angular face conditions for the middle vertices. The matched continuum projects onto the entire crossing of $`K`$. Comparing the extreme lifted angles on that crossing with the angles on $`T J`$ gives the second inequality, using (2) twice on each interval and the fixed angular allowance. It suffices to take $`C_1=4C_0+10\pi`$.

Fix parameters $`b\gt2`$, $`p\gt1/2`$ and an integer $`m\ge2`$. Write $`q=m/(m-1)`$. We can and do choose them so that

```math
 q(p+a\log_2 b)\lt \tfrac12+a+\xi .
```

Throughout, constants in estimates may depend on these choices and on the arc, but not on the small scale.

## 2. The cost of the last narrow interval

We work now in rescaled levels up to 2. Suppose on $`[1/2,2]`$ the visit count is at most $`N`$ almost everywhere and the error in (2) is at most $`E`$, where $`E\ge1`$. We only need the comparison of oscillations here with additive constant $`4E+10\pi`$, as in the bounded-visit proof. Choose an integer $`d\ge1`$ with $`b^d\ge1000`$, and set

```math
 k=\lceil\log_2(16(N+1))\rceil,\qquad
 \epsilon=10^{-50}b^{-k-md},\qquad
 H_0=100(1+1/(b-2))(1+E)+\omega([1,2]).
```

Then

```math
 \omega([1-\epsilon,2])\le C_2 (b^k H_0)^q . \tag{4}
```

Here and in this section put the base $`b`$ in place of the factor 1000 in the oscillation levels of Section 3 of the bounded-visit proof. We detail the changes, since using a large fixed base at every step would give a much smaller range of exponents.

Use $`u_0=1`$, $`H_j=b^jH_0`$. Move the left endpoint of $`[1,2]`$ down toward $`1-\epsilon`$ and record the first level $`u_j`$ where the oscillation reaches $`H_j`$ for each $`j\ge1`$ attained. Write $`n`$ for the last index, zero if none. The total oscillation is below $`H_0 b^{n+1}`$. We can assume $`n\ge k+5+d`$, since otherwise (4) already holds.

Set $`D_j=u_j-u_{n-1}`$ for $`0\le j\le n-1`$. For $`0\le j\le n-2`$,

```math
 D_{j+1}\lt D_j/2 .
```

Indeed $`[u_{j+1},u_j]`$ has oscillation at least $`(b-1)H_j`$, and with lower interval $`[1/2,2u_{j+1}-u_j]`$ the complementary interval has oscillation at most $`H_j`$. By the choice of $`H_0`$, $`(b-2)H_j\gt4E+10\pi`$. The lower interval cannot contain $`[u_n,u_{n-1}]`$, whose oscillation is at least $`(b-1)H_{n-1}`$. Hence $`u_{n-1}\gt 2u_{j+1}-u_j`$, as desired.

For $`k+4\le j\le n-d-1`$, set

```math
 U=u_j,\qquad V=u_{j+d},\qquad W=U-V,\qquad
 a_*=u_{j-k},\qquad H=H_j .
```

Now $`a_*-U\ge(2^k-1)W`$. We claim

```math
 WH\ge1/400,\qquad D_{j+d}\le b^{-md}D_j . \tag{5}
```

For clarity we specify how the four sets of matches in Section 3 of the bounded-visit proof apply.

* Between $`U`$ and $`V`$ take the first levels $`v,w`$ at which oscillation up to 2 reaches $`10H,100H`$. The interval $`[w,v]`$ has oscillation at least $`90H`$. Comparison with the lower interval $`[1/2,2w-v]`$ bounds the lower oscillation by $`10H+4E+10\pi`$, excluding $`[u_n,u_{n-1}]`$ there since $`n-1\ge j+d`$. Thus $`D_{j+d}\lt g=v-w`$. The two middle intervals $`[V,w]`$ and $`[v,U]`$ each have oscillation at least $`9H`$.
* Take two disjoint subintervals of oscillation at least $`3H`$ in each middle interval and use their crossings in both orders. The first-hit selection at the lower end of the outer vertex interval uses $`a_*-U\ge(2^k-1)W`$. The last-hit selection at the upper end uses $`(N+1)W\le(N+1)\epsilon\lt10^{-10}`$. All counted visits there are at levels in $`[1/2,2]`$. The passage to the origin only uses continuity of the arc there. Consequently the same four connected sets of matches are available, with the switch from one to any other at the identical inner-diagonal parameter whenever the outer squared radius is between $`a_*`$ and $`1.15`$ on the selected segment.
* Their integer spread $`L`$ satisfies $`L\ge1`$ and $`L-1\le400WH`$ for $`L\ge2`$, by the repeated switches starting at $`1.1`$ in that proof. A switch from the inner to the outer middle interval increases the outer squared radius by an amount $`h`$ between $`2g`$ and $`2W`$. For either chosen sign of the lifted angle of the outer vertex, the loss is at most $`2h`$ if $`L=1`$ and at most $`4000WH`$ otherwise. These estimates use only the two middle intervals, the bound $`H+2E\le2H`$ on the outer angular oscillation and the common parameter property.

Start these outward steps at a level in $`[a_*,2]`$ where the difference from $`F(1)`$ is at least $`H_{j-k}/2`$ in absolute value. This level is below 1. Choose an actual point there and the sign preserving that deviation. At the first step ending at or above 1 the required total drop is at least

```math
 H_{j-k}/2-H_0-2E\ge H/(3b^k)
```

because $`j-k\ge4`$. The total radial increment in squared levels is at most $`3\epsilon`$. This rules out $`L=1`$, giving the first part of (5). With at most $`2\epsilon/g`$ steps we obtain

```math
 D_{j+d}\lt g\le24000\,b^k\epsilon W\le b^{-md}D_j,
```

as claimed. In particular no visit bound below the level $`1/2`$ entered (5).

Use (5) with $`j=n-d-1`$ and apply its contraction backwards in steps of $`d`$ as long as the starting index is at least $`k+4`$. Since each $`D_i\le1`$, this gives

```math
 1/400\le H_j D_j\le H_0 b^{j-m(j-k-4-d)} .
```

Solving for $`b^j`$ and using $`n=j+d+1`$ gives (4).

## 3. Separated intervals cannot both have large oscillation

Return to the original scale. Let $`s\gt0`$ be sufficiently small. Put $`N=\lceil C(s/2)^{-a}\rceil`$ and use $`k,\epsilon`$ from Section 2, with $`\eta=\epsilon/100`$. Then $`\log(1/\eta)=O(1+|\log s|)`$. Fix $`K=[t,\bar t]\subset[s,2s]`$ with $`|K|\ge\eta s`$.

There is a constant $`C_3`$ independent of $`s,K`$ such that if $`\omega(K)\gt C_3 s^{-p}`$, then

```math
 \begin{split}
 \omega([r,r+h]) &\le C_3 s^{-p} \qquad\text{whenever}\\ r&\le5s,\qquad r-\bar t\ge4|K|,\qquad
 0\lt h\le(r-\bar t)/4 .
 \end{split} \tag{6}
```

We prove this by propagating upper bounds down from larger scales using (3). The constants are chosen in the order of the proof, with $`C_3`$ larger than all thresholds needed to exclude the second alternative. In particular there is no dependence on a record value of the oscillation.

### Above a fixed multiple of the scale

Choose a positive integer $`d'`$ so large that the following choices satisfy the indicated inequality

```math
 \lambda=2^{d'-1},\qquad M=\lceil 2^{d'+1}/\sqrt{\lambda}\rceil,
 \qquad M\lambda^{-p}\lt1 .
```

Here $`d'`$ is unrelated to the number $`d`$ of steps in (5). Set $`c=2^{-d'}`$ and fix $`Q\ge 100/c^2`$. For all intervals $`J=[r,r+h]\subset[s,1]`$ with $`r\ge Qs`$ and $`h\le c\sqrt{rs}`$ we claim

```math
 \omega(J)\le C_4 r^{-p}. \tag{7}
```

It suffices to take $`\omega(K)\gt (C_4+C_1+1)s^{-p}`$ for this claim. If $`r\ge 2^{-d'-2}`$ use boundedness on this fixed compact interval. Otherwise the successive left endpoints and widths under $`T`$ are

```math
 r_i=\bar t+2^i(r-\bar t),\qquad
 h_i=2^ih+(2^i-1)|K| .
```

For $`i\lt d'`$ we have $`h_i\le2^{i+1}c\sqrt{rs}\le\sqrt{r_i t}`$. All intervals through step $`d'`$ stay in the domain, since $`r_i\le2^i r`$ and $`h_i\le 2^i r`$ there. Also $`r_{d'}\ge\lambda r`$. Split the final interval into $`M`$ equal parts. Each starts at some $`r'\ge\lambda r`$ with length at most $`c\sqrt{r's}`$. Induction from the larger scales bounds their total oscillation by $`M C_4(\lambda r)^{-p}`$.

Propagate this bound back through the $`d'`$ steps. At most $`d'C_1 r^{-a}`$ is added on the first alternatives in (3). Choose $`C_4`$ large enough for the compact region and so that

```math
 M C_4\lambda^{-p}+d'C_1\le C_4 .
```

Every intermediate upper bound is then at most $`C_4 r^{-p}`$ since $`p\gt a`$. At each backwards step the second alternative would imply $`\omega(K)\le C_4 r^{-p}+C_1 s^{-a}`$ and is excluded. This proves (7). The induction is finite since the new left endpoints grow by a factor at least $`\lambda\gt1`$.

### The intervening range

For $`r-\bar t\ge s`$, $`r\lt Qs`$ and $`h\le s`$, apply $`T`$ and split into three equal pieces of length at most $`s`$. The distance of each new left endpoint from $`\bar t`$ at least doubles. The number of steps before reaching $`Qs`$ is bounded in terms of $`Q`$ alone, and all intervals lie below 1 for small $`s`$. At the end $`s\le c\sqrt{rs}`$ so (7) applies. This finite tree, adding $`C_1s^{-a}`$ at each node, gives a bound $`C_5s^{-p}`$ on every node. As in the preceding argument take the threshold on $`\omega(K)`$ larger than $`(C_5+C_1)s^{-p}`$ so that only the first alternatives are needed.

Finally, for the intervals in (6) with $`D=r-\bar t\lt s`$, apply $`T`$ repeatedly without subdivision until $`2^iD\ge s`$. The widths are at most $`2^i D/2`$ since $`h,|K|\le D/4`$. They are at most $`s`$ up to and including the stopping time. Each comparison is legitimate since $`\sqrt{r_i t}\ge s`$. There are $`O(1+\log(1/\eta))`$ steps, and the total added error is

```math
 O((1+\log(1/\eta))s^{-a})=O(s^{-p}).
```

The previous bound at the stopping time and a single increase of the threshold constant now prove (6).

## 4. One exceptional band suffices

Write $`H=C_3 s^{-p}`$. Partition $`[s,2s]`$ into twenty equal parts. Call a part large if its oscillation exceeds $`H`$. As long as the length of a part is at least $`\eta s`$, all large parts must belong to a block of at most five consecutive parts. Indeed a pair with four full parts between them contradicts (6) with the left one as $`K`$.

If there are no large parts we can bound the entire oscillation by adding the bounds on the parts. Otherwise retain the interval from the beginning of the first large part to the end of the last one, paying at most $`20H`$ for the rest by subadditivity. Repeat on that interval while the next part length is at least $`\eta s`$. Each retained interval has length at most one quarter that of its parent. Thus we pay $`O(H(1+\log(1/\eta)))`$ in all, and at most one interval $`K`$ remains, necessarily with

```math
 \eta s\le |K|\lt20\eta s,\qquad \omega(K)\gt H .
```

If such an interval remains, set $`u=\bar t+4|K|`$, where $`\bar t=\max K`$. Cover $`[u,2u]`$ by intervals starting at $`r`$ with length $`(r-\bar t)/4`$, shortening the last as necessary. The distances to $`\bar t`$ grow by the factor $`5/4`$ and $`2u\le5s`$. By (6),

```math
 \omega([u,2u])\le C_6 H(1+\log(1/\eta)).
```

Rescale levels by $`u`$. The hypotheses of (4) hold with the chosen $`N`$ and $`E=1+C_0(s/2)^{-a}`$ since $`u/2\ge s/2`$. Also $`K\subset[(1-\epsilon)u,2u]`$ because $`5|K|\le100\eta s=\epsilon s`$. We get

```math
 \begin{aligned}
 \omega([s,2s])
 &\le C_7\big(b^k s^{-p}(1+|\log s|)\big)^q\\ &\le C_8\big(s^{-p-a\log_2 b}(1+|\log s|)\big)^q
 =O(s^{-1/2-a-\xi}).
 \end{aligned} \tag{8}
```

The first bound works also when no exceptional interval remains. The second uses $`b^k=O((N+1)^{\log_2 b})`$ and the last estimate uses the strict choice of exponents in Section 1. Summing (8) over successive dyadic intervals from a small level to a fixed compact region bounds $`|F(x)|`$ by $`O(x^{-1/2-a-\xi})`$. This proves (1) by (2).

## 5. Backtracking in the area integral

Choose $`\xi`$ so small that $`1/2+a+\xi\lt1`$. The variation argument by counting level crossings in Section 4 of the bounded-visit proof gives

```math
 X_\#|dX|\le C x^{-a}\,dx .
```

In particular $`X`$ has bounded variation. A direct absolute estimate on the integral of $`f`$ against this measure would lose another factor of $`x^{-a}`$ on the main term. Instead set

```math
 P(t)=\int_0^{X(t)} F(x)\,dx+
       \int_0^t \big(f(v)-F(X(v))\big)\,dX(v).
```

The first integral converges absolutely by (8). For the second the integral of the absolute value against variation is bounded by

```math
 C C_0\int_0^1 x^{-2a}\,dx\lt\infty
```

by (2). The integrand at the initial point is irrelevant since the variation measure has no atom there. Hence $`P`$ is continuous, $`P(0)=0`$ and on each closed subinterval away from the origin its increments are the integrals of $`f\,dX`$, by the chain rule for continuous functions of bounded variation applied to the primitive of $`F`$.

For Cartesian coordinates $`z=z_1+iz_2`$ we therefore obtain the continuous running area primitive

```math
 \tfrac12(z_1z_2-X f+P)
```

with value zero at the initial point, since $`Xf\to0`$. To check Liouville regularity use the approximation in Section 4 of the bounded-visit proof. On each compact interval away from zero it needs only bounded variation of $`X`$ and continuity of the lift. Join the initial point by a radius to the last visit at level $`h`$ and approximate the rest keeping its levels strictly above $`h`$ after the join. The omitted intervals shrink to the initial point and the error of their running integrals tends to zero by continuity of the primitive just proved. Loop erasure and rounding on each fixed remaining interval apply unchanged. No absolute integrability of $`f`$ against the variation on the full arm is needed.

For a square-free $`J`$ both arms at a point of the second kind have just been proved Liouville regular with $`a=\alpha/2`$. Concatenation, compactness and [Asano and Ike, Proposition 2.6 and Corollary 2.8](https://arxiv.org/pdf/2609.11598#page=7) give a square. This contradiction proves the theorem.

The [stronger bound via paired returns](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/square-peg-arms/return.md) extends this range for the [square peg problem](https://github.com/1337isnot1337/solved-conjectures/issues/3045). The argument does not cover an arbitrary Jordan curve. In particular, at linear growth in the reciprocal radius, the two integrability checks in this proof cease to follow from these estimates.
