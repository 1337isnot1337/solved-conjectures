# How many powers have few digit changes?

Let $b,c\ge2$ be integers with $`\log_b c`$ irrational. Write $D_b(N)$ for the number of adjacent unequal digits in the ordinary base $b$ expansion of a positive integer $N$.

**Theorem.** For every $`\epsilon\gt0`$ and every positive integer $m$,
```math
 \sum_{n=1}^m \frac{1}{1+D_b(c^n)}
      \ll_{b,c,\epsilon} m^\epsilon .
 \tag{1}
```

In particular at most $`O_{b,c,\epsilon}((L+1)m^\epsilon)`$ of the first $m$ exponents have at most $L$ changes. The same count bound holds for at most $L$ nonzero digits, or digit sum at most $L$, since each change meets a nonzero digit and each digit meets at most two changes. For fixed $`0\lt\alpha\lt1`$ the number with at most $`m^\alpha`$ changes is therefore
```math
 m^{\alpha+o(1)} .
```
For the lower bound, all the first $`\lfloor c_0 m^\alpha\rfloor`$ exponents qualify by the lengths of the expansions, for sufficiently small positive $c_0$ depending on $b,c$. The same reasoning gives this exponent for nonzero digits and digit sums. Thus the exponent is sharp for these initial segments. There is no assertion that many such exceptions occur near $m$.

This strengthens the [density-one theorem](bases.md), which gave $o(m)$ exceptions at these thresholds. The constants are ineffective. The estimate does not give a positive density of changes, or answer [Erdős problem 1146](https://www.erdosproblems.com/1146). See the [sources and checks](reciprocal-audit.md).

## A uniform residue estimate

We first assume that some prime dividing $b$ does not divide $c$. Take any positive integer $a$ with $`b\nmid ac^j`$ for all $j\ge0$. Put $`\theta=\log_b c`$, $`\kappa=4bc`$, and let
```math
 F_j=\#\left\{1\le h\le m:
       \left\|\frac{ac^j}{b^h}\right\|\ge\frac1{\kappa bc}\right\},
       \qquad 0\le j\lt m ,
```
where the norm denotes distance to the nearest integer. We will show, uniformly in $a$, that
```math
 \sum_{j=0}^{m-1}\frac1{F_j}\ll_{b,c,\epsilon}m^\epsilon .
 \tag{2}
```
In particular $F_j\ge1$ by $h=1$. For $b=2$, $c=3$ and odd $a$, let $T_m(N)$ count changes within the lowest $m$ binary places, padding above by zero and inserting a zero below the units place. Equation (2) gives
```math
 \sum_{j=0}^{m-1}\frac1{T_m(a3^j)}\ll_\epsilon m^\epsilon .
 \tag{3}
```
Indeed, for $h\ge8$, if the eight bits in positions $h-8$ through $h-1$ are equal, the distance is at most $`2^{-8}\lt1/144`$. Thus $`F_j\le 7+8T_m(a3^j)\le15T_m(a3^j)`$.

### Intervals and the quantity to estimate

Use the construction in [Sections 1–3 of the proof for general bases](bases.md#2-constructing-the-intervals). We recall the facts we need. In the rectangle $`1\le h\le m`$, $`0\le j\lt m`$, whenever the distance is strictly below $1/\kappa$, let $k$ be the nearest integer and record $`\xi=kb^h/c^j`$. Keep each record once. For primes $p\mid bc$ write $`\nu_p`$ for the valuation, with $`\nu_p(0)=+\infty`$. Set
```math
 \begin{aligned}
 w_p&=\nu_p(b)\log_b p,\qquad q_p=\nu_p(c)\log_c p,
 \\ \alpha_p&=\max\{-\nu_p(\xi)\log_b p,-mw_p\},\qquad
 C=\log_b(\kappa|a-\xi|).
 \end{aligned}
```
Each system of weights sums to one. We have $`\xi\ne a`$ by nondivisibility. Let
```math
 \begin{aligned}
 \beta&=\max\left(\{0\}\cup\{\alpha_p/q_p:w_p=0\}\right),
 \\ L(y)&=\max_{w_p\gt0}(\alpha_p-q_p y)/w_p,\qquad
 R(y)=-C-y,\qquad \lambda(y)=R(y)-L(y).
 \end{aligned}
```
At time $y\ge\beta$ use the interval $[L,R]$ when $\lambda\gt0$. These intervals have disjoint interiors in $[-m,0]$, with $`R\le-\log_b\kappa`$. The lengths are piecewise linear after $\beta$, with a bounded number of pieces. Their slopes belong to the fixed finite set $`\{q_p/w_p-1:w_p\gt0\}`$, which excludes zero by irrationality. Fix $B\ge1$ bounding their absolute values. The prime slacks are
```math
 d_p=w_p L+q_p y-\alpha_p\ge0,\qquad d=\sum_p d_p .
```

For $0\lt t\le m$ put
```math
 M_y(t)=m-\sum_i(\lambda_i-t)_+,\qquad
 s_y(t)=\frac{t}{M_y(t)}\#\{i:\lambda_i\gt t\}.
```
Here $i$ ranges over intervals present at $y$. Thus $M_y(t)$ counts the uncovered length plus all lengths clipped at $t$. We have $`t\le M_y(t)\le m`$, $`0\le s_y(t)\le1`$ and
```math
 \log\frac{m}{M_y(1)}=\int_1^m s_y(t)\,\frac{dt}{t}
 \tag{4}
```
by differentiating in $t$. On $`j\theta\le y\lt(j+1)\theta`$ we have $`M_y(1)\le4F_j`$ by [Section 5 of the general-bases proof](bases.md#5-from-the-two-limits-to-the-count). In brief, each noncontributing grid position covers its unit cell, leaving at most $F_j$ uncovered. Rounding left endpoints and using the next row identifies distinct records. At most $F_j$ come from contributing positions, and each run of remaining positions gives at most one further record.

We will bound the mean of $m/M_y(1)$ over $`0\le y\lt Y=m\theta`$ by $`O_{b,c,\epsilon}(m^\epsilon)`$. This suffices for (2). The key changes from the logarithmic-mean argument are an interval estimate allowing arbitrarily long end intervals and a count in nested time intervals that controls the exponential of (4).

## Using the inside endpoints

We may append one auxiliary interval at a fixed time $y$. Use the record $`\xi=a`$ with its usual prime data, left endpoint $L_a$ and artificial right endpoint $1$, setting $`C_a=-1-y`$. It is ready since $`\beta_a=0`$. Some prime dividing $b$ and missing from $c$ satisfies $`\nu_p(a)\lt\nu_p(b)`$ by nondivisibility for all $j$. Thus $`-1\lt L_a\le0`$, so this interval lies strictly to the right of every ordinary one. The estimate $`\kappa|a-\xi|\le b^{C}`$ still holds. This interval is used only for the following lemma and is never counted in $M_y$.

**Lemma.** Fix $`D,K\ge1`$ and $`\rho\gt0`$. For all sufficiently large $t$, consider intervals ordered from left to right, with at least two members. Assume their lengths are at least $t/K$, except that the last may be the auxiliary interval. Suppose
```math
 L_{\rm last}-R_1\le Dt.
```
Let $G$ be the total length of the gaps between consecutive members. Then
```math
 \sum_p\left(\sum_i d_{i,p}
       -\max_i\{d_{i,p}-w_p(L_i-L_1)\}\right)
       \le G+\rho t .
 \tag{5}
```

**Proof.** There are at most $DK+2$ members. Suppose there are failures for $`t\to\infty`$. Pass to fixed dimension and fixed choices of minimizing indices below. Set
```math
 P=-\min_i C_i-\sum_p\min_i\alpha_{i,p}.
```
Since $`-C_i-\sum_p\alpha_{i,p}=\lambda_i+\sum_p d_{i,p}`$, we have
```math
 P-\sum_i\left(\lambda_i+\sum_p d_{i,p}\right)
 = G-\sum_p\left(\sum_i d_{i,p}
       -\max_i\{d_{i,p}-w_p(L_i-L_1)\}\right)
 \lt-\rho t.
```

Use the difference vector $`(\xi_i-\xi_1)_{i\ge2}`$ as in the [earlier interval lemma](bases.md#3-an-interval-estimate-at-a-fixed-time). At each prime $p\mid bc$ take differences from the record minimizing $\alpha_{i,p}$, and at infinity use the one minimizing $C_i$. Each list, omitting the zero difference, is an invertible linear change of coordinates. At $p$ the differences have absolute values at most $`b^{\alpha_{i,p}}`$ for the nonomitted indices. At infinity they are at most $`b^{C_i}`$ since $\kappa\ge2$. Thus the product over the lists is below $`b^{-\rho t}`$.

Scale the vector by $`\prod_p p^{\max_i\alpha_{i,p}/\log_b p}`$. This clears denominators, preserving the product. Removing the gcd only decreases it or leaves it unchanged. The height of the resulting primitive integer vector is at most
```math
 b^{\max_i C_i+\sum_p\max_i\alpha_{i,p}}
   \le b^{L_{\rm last}-R_1}\le b^{Dt}.
```
Indeed $`\max_i C_i=-y-R_1`$ and $`\max_i\alpha_{i,p}\le w_p L_{\rm last}+q_p y`$. This is why the lengths of the two end intervals cost nothing in the height bound.

With just two records the product formula contradicts the product bound. Otherwise apply [Schlickewei's S-adic Subspace Theorem, Evertse's Theorem 1.1](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-padicsubspace.pdf) with saving $\rho/D$. A subsequence gives a fixed integer relation $`\sum e_i\xi_i=0`$ with $`\sum e_i=0`$, not all coefficients zero. Take the last nonzero coefficient, at index $l\ge2$, and pass to a fixed prime attaining the maximum in $L_l$. Then $w_p\gt0$ and for all $i\lt l$,
```math
 \alpha_{l,p}-\alpha_{i,p}\ge w_p(L_l-L_i)\ge w_p t/K .
```
In particular the cutoff $-mw_p$ is inactive for index $l$, so the last term has strictly smaller valuation than all other nonzero terms eventually. This contradiction proves the lemma.

## Scales at which many intervals are long

Fix $`0\lt\delta\lt1/10`$. Let $H$ be a large integer, put $`\eta=1/H`$, and later take $K$ large depending on $H,\delta$. Call an ordinary interval long when $`\lambda\gt t`$. In this section suppose
```math
 s_y(t)\gt\delta,\qquad M_y(t/K)\le\eta^2 M_y(t).
 \tag{6}
```
Write $M=M_y(t)$. Choose $`D=10/\delta`$ in (5). We show that for all sufficiently large $t$, at least $`\delta M/(4t)`$ long intervals are close to specified times, with one exception described below.

### A prime of $c$ outside $b$

Fix such a prime $p$. Call an interval recent when $`y-\beta\lt\eta t`$. For any other interval, $`d_p\ge q_p\eta t`$. After the last long interval place the auxiliary one. If there is any nonrecent long interval then $`y\ge\eta t`$ and the auxiliary one is also nonrecent.

For each pair of consecutive long intervals including this final pairing, consider the distance from the first right endpoint to the next left endpoint. These distances total at most $M$. Thus at most $`M/(Dt)`$ pairs have distance above $Dt$. For each closer pair of nonrecent intervals insert all ordinary intervals between them of lengths at least $t/K$. Apply (5) with $`\rho=q_p\eta/2`$. The term at $p$ on the left is at least $`q_p\eta t`$ since even after removing one maximum at least one endpoint contributes. Every other term is nonnegative. Hence the gaps in this group total at least $`q_p\eta t/2`$. The different groups charge disjoint gaps, of total length at most $M_y(t/K)$ since they contain only uncovered parts and intervals shorter than $t/K$. At most $`2\eta M/(q_p t)`$ such pairs are possible.

Every remaining pair has a recent ordinary endpoint, provided there is a nonrecent long interval. Each recent endpoint serves at most two pairs. By (6) there are more than $`\delta M/t`$ long intervals. For large $H$ the claimed count of recent long intervals follows, also immediately if all are recent.

### All primes of $c$ divide $b$

Here every $\beta$ is zero. Call a long interval special if $`d\lt\eta t`$. Pair each long interval except the first with its preceding long interval. Use the same distance bound and insert the same intermediate intervals. If the last member of this group is not special, the left side of (5) is at least
```math
 \sum_{p\mid b}\min(d_{{\rm last},p},w_p t)\ge\eta t ,
```
for $`\eta\le\min_{p\mid b} w_p`$. For each prime, either the maximum is subtracted at another member, or the last member pays at least $`w_p(L_{\rm last}-L_1)`$. Taking $`\rho=\eta/2`$, the number of nonspecial long intervals is at most
```math
 1+ M/(Dt) + 2\eta M/t .
```
Consequently if fewer than $`\delta M/(4t)`$ are special, the first long interval must be the only long interval. In fact for large $H$ the number of long intervals would be less than one plus half that number. In this case
```math
 M\lt t/\delta,\qquad \lambda_{\rm first}\gt m-t/\delta .
 \tag{7}
```
This is the exception.

For a special interval $y$ is within $`C_0\eta t`$ of a crossing time of two of the lines defining $L$. Indeed each such line is within $`\eta t/\min_{p\mid b} w_p`$ of the maximum. There are two distinct slopes, since at least one prime of $b$ is missing from $c$ and at least one divides $c$. The number of crossing times per record and the constant $C_0$ depend only on $b,c$.

## Counting in nested time intervals

Extend the definitions to all real times, using no intervals for $y\lt0$. At scale $t$ let $A_t$ be the set of $`0\le y\lt Y`$ where at least $`\delta M_y(t)/(4t)`$ long intervals are recent in the first case, or special in the second. In the second case include also all times satisfying (7). We will prove that for any $`\zeta\gt0`$, by choosing $H$ large enough,
```math
 \frac1Y\int_0^Y
 \exp\left(\int_T^m 1_{A_t}(y)\,\frac{dt}{t}\right)dy
 \ll_{b,c,\delta,H,T} m^\zeta .
 \tag{8}
```
Here $T\ge1$ can be any fixed lower cutoff and we take $m\ge T$. All sets and integrals are measurable by the finite piecewise linear descriptions.

Use first a geometric sequence of scales $`t_0,t_1,\ldots,t_{l-1}`$ starting in $`(m/H,m]`$ with successive ratio $1/H$, stopping before $T$. Tile the time line by half-open intervals of length $t_0$ starting at multiples of $t_0$, and subdivide each interval into $H$ equal children at every step. At scale $t$ the parents have length $t$. Mark a child if it contains any time in $A_t$. Thus the indicator of its mark dominates $`1_{A_t}`$ on that child. For every sequence of this form we will show
```math
 \frac1Y\int_0^Y H^{\sum_i 1_{A_{t_i}}(y)}dy
 \le C_{\delta,H,b,c}(1+l)
       \big(C_{\delta,b,c}(1+\log H)\big)^l .
 \tag{9}
```
The constant inside the power is independent of $H$.

### Weights for recent intervals

Assume a prime of $c$ is missing from $b$. Write $`P_t(y)=M_y(t/2)`$. Between appearances it has derivative at most $`2BP_t(y)/t`$, since only lengths above $t/2$ contribute. At a time $\beta$ it can jump down. Thus
```math
 d\mu_t(y)=\frac{2B}{t}\,dy-d\log P_t(y)
```
is a positive measure, including the logarithmic jumps. Use right-continuous values at appearances.

If $`y\in A_t`$, let $`n=\#\{i:\lambda_i\gt t,\ y-\beta_i\lt t/H\}`$. Then $`nt\ge\delta M_y(t)/4`$. At their starts each had length at least $`(1-B/H)t\ge3t/4`$. They therefore caused drops totaling at least $nt/4$ in $P_t$, before accounting for any recovery. Apply this to the nonincreasing function $`e^{-2By/t}P_t(y)`$. We get
```math
 e^{2B/H}P_t(y-t/H)\ge P_t(y)+nt/4,\qquad
 \mu_t((y-t/H,y])\ge \log(1+\delta/16).
```

For an interval $I$ let $I^+$ be its union with the interval of the same length immediately to the left. Assign a parent $I$ the weight $`W(I)=1+\mu_t(I^+)`$. For its children $J$, the sets $J^+$ have multiplicity at most two and lie in $I^+$. Each marked child has $`\mu_t(J^+)\ge \log(1+\delta/16)`$. Consequently at most $`C_\delta W(I)`$ children are marked. The child weights use the next scale $t'=t/H$. Since
```math
 1\le P_t(y)/P_{t'}(y)\le H
```
by clipping the lengths, on each $J^+$ we have
```math
 \mu_{t'}(J^+)\le \mu_t(J^+)+4B+\log H.
```
This follows by subtracting the two endpoint formulas for the measures, using left limits at the half-open endpoints. In particular
```math
 \sum_{J\text{ child of }I} H^{1_{\{J\text{ marked}\}}} W(J)
 \le C_{\delta,b,c} H(1+\log H) W(I).
 \tag{10}
```
Indeed the $\mu_t$ terms sum to at most $`2H\mu_t(I^+)`$, and the constant terms are paid for once on all children and at most $H$ more times on the marked ones.

The starting weights are bounded by $`1+4B+\log(2H)`$ since $`t_0/2\le P_{t_0}\le m`$. The starting intervals meeting $[0,Y)$ have total length at most $Y+2m$. Iterating (10), dividing by $H$ for the ratio of child to parent lengths and using $W\ge1$ at the leaves proves (9) in this case.

### Counts for special intervals

Now suppose all primes of $c$ divide $b$. First ignore (7). In a parent $I$ meeting $[0,Y)$ there are no jumps in its interior since $\beta=0$ and the partitions start at zero. On $I$ the ratio of any two values of $M_y(t)$ is bounded by $e^B$ by the absolute derivative estimate $`|\partial_y M_y(t)|\le B M_y(t)/t`$ almost everywhere. The corresponding bound for $P_t$ is $e^{2B}$.

Write $`M_*=\inf_{y\in I} M_y(t)`$. At most $`O_{b,c}(M_*/t)`$ records have length above $t$ anywhere in $I$. Indeed each such record stays above $t/2$ on a subinterval of length at least $t/(2B)$, while at any time at most $`2P_t(y)/t\le 2e^B M_*/t`$ records are that long. Each of these records can be special and long in only $`O_{b,c}(1)`$ children, by the crossing-time bound and child length $t/H$. A mark requires at least $`\delta M_* /(4t)`$ records. Thus each parent has at most $`C_{\delta,b,c}`$ marked children. This proves (10) with all weights one, and gives the corresponding estimate on any subtree.

It remains to include (7). At each scale only $`O_{\delta,b,c}(1)`$ **parents on the entire time interval** can meet that exception. This is immediate for $`t\ge\delta m/2`$. At smaller scales the exceptional length exceeds $m/2$. Only a bounded number of records ever exceed $m/2$ in $[0,Y)$, since each then exceeds $m/4$ for a time of order $m$ in $[0,Y+m]$ by the slope bound, and at most four do so simultaneously. For each record the length lies between $m-t/\delta$ and $m$ on a bounded number of intervals of total duration $`O_{\delta,b,c}(t)`$, because the finitely many slopes exclude zero. This proves the assertion about parents.

For a time with exceptions, take its last exceptional scale $t_i$. Each of the boundedly many possible parents has length $`t_0/H^i`$. Up to and including that scale the integrand in (9) is bounded by $`H^{i+1}`$ times the product of the remaining factors. On the selected times the latter use only the ordinary marks for special intervals. Their integral over each child is bounded using (10) in its subtree. After division by $Y$, each choice of $i$ therefore costs at most $`O_{\delta,b,c}(H)(C_{\delta,b,c}(1+\log H))^{l}`$. Including the times with no exception proves (9).

### Passing to continuous scales

Choose $`t_0=m H^{-u}`$ with $u$ uniform on $[0,1)$. For each $y$,
```math
 \int_T^m 1_{A_t}(y)\,\frac{dt}{t}
 =(\log H)\,\mathbb E_u\sum_{i:t_i\ge T}1_{A_{t_i}}(y).
```
Apply Jensen's inequality to the exponential and use (9), with $`l\le1+\log m/\log H`$. The exponent $`\log(C_{\delta,b,c}(1+\log H))/\log H`$ tends to zero as $H$ increases. Taking it below $\zeta/2$ and absorbing $1+l$ proves (8).

## Finishing the proof

Choose $\delta$ small and $H$ large so that the scale implications above hold and (8) holds with $`\zeta=\epsilon/3`$. For fixed $y$ the contribution to (4) from scales with
```math
 M_y(t/K)\gt\eta^2 M_y(t)
```
is at most $`2\log H(1+\log m/\log K)`$. Indeed, on a block $`[K^i,K^{i+1}]`$ any such scale has $`M_y(t)\lt H^2 M_y(K^i)`$. Integrate the logarithmic derivative up to the supremum of these scales in the block, using continuity. Take $K$ large enough that $`2\log H/\log K\lt\epsilon/3`$, and then $T$ large enough for (5). With $`\delta\lt\epsilon/3`$, all remaining scales above $T$ contribute at most
```math
 \delta\log m+\int_T^m 1_{A_t}(y)\,\frac{dt}{t}
```
by (6) and the two counts following it. Scales below $T$ cost at most $\log T$. Exponentiating (4), then averaging with (8), proves (2).

Finally use the [removal of trailing zeros](bases.md#6-removing-trailing-zeros). For the original bases let $r/s$ in lowest terms be the least of $`\nu_p(c)/\nu_p(b)`$ over $p\mid b$. Write
```math
 c_1=c^s/b^r,\quad a_v=c^v/b^{\lfloor vr/s\rfloor},
 \qquad
 c^{sj+v}=b^{rj+\lfloor vr/s\rfloor} a_v c_1^j
 \quad(0\le v\lt s).
```
The integer $c_1\gt1$ has irrational base $b$ logarithm and misses a minimizing prime of $b$. At this prime the valuation of $a_v$ is below that of $b$. Apply (2) to $b,c_1$ and the multiplier $`(b-1)a_v`$, using $m+1$ in place of $m$. A sufficiently long fixed run of identical digits ending at position $h-1$ of $`a_v c_1^j`$ makes the residue of $`(b-1)a_v c_1^j/b^h`$ too small to count. More precisely, $l$ identical digits give distance at most $`(b-1)b^{-l}`$. After padding on the left we obtain $`F_j\ll_{b,c}1+D_b(a_v c_1^j)`$ by charging each other window to one of its changes, with at most $l$ charges per change and at most $l$ initial positions. Appending zeros cannot decrease the count of changes. Sum over the $s$ classes to get (1).
