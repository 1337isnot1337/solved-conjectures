# Strict local maxima below a larger value

**Obstacle for the weighted approach to [Xie–Xu, Conjecture 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p9/pdf#page=18).** Fix an integer $`t\ge4`$. For all sufficiently large $`m=2^h-1`$ there is a pure additive 2-matroid on $`tm+1`$ points with rank $`k+1=2t+2`$ having the following properties.

* As a function of positive product weights, $`R=I_{k-1}I_{k+1}/I_k^2`$ has a strict local maximum modulo common scaling, with negative definite log Hessian off the scaling direction.
* At this maximum, just one inclusion probability decreases with size. This point occurs even on the upper level. The [strict marginal bounds and cross ratio test](../marginals.md), the [oriented pair tests (3)](../two-markers.md#an-extra-test-on-pairs) and the [high-rank exchange obstruction](README.md) all hold. Every pair lies in an upper set.
* Here $`R\lt 3/5`$, while at some other positive weights in the same system $`R\gt 3/5`$.

Thus even the joint second-order test together with these structural tests allows spurious optima. This does **not** give a violation of ultra-log-concavity. The construction modifies the [grouped examples](../groups.md) by using a Steiner triple system to spread the marked top sets uniformly over ordinary pairs within each group.

## Feasible sets

The construction and local analysis also work for $`t=3`$. Take $t$ groups of $m$ ordinary points and an extra point $i$, the marker. In each group identify the points with the nonzero vectors of $`\mathbb F_2^h`$. Call a triple a block if its sum is zero. Every pair has a unique completion to a block, and the linear group is transitive on ordered pairs of distinct points.

For group sizes $s_g$ inside a set, put
```math
 B=\sum_g \min(s_g,2),\qquad E=\sum_g (s_g-2)_+ .
```
Unmarked sets are allowed for $`E\le2`$. Marked sets are allowed for $E=0$, or for $E=1$ when the exceptional triple is a block.

These rules give a downset. If $`|T|\ge |S|+2`$ and $`B(T)\gt B(S)`$, some group underfilled in $S$ has more points in $T$. Adding a new point there works. Otherwise, since the difference between size and $B$ ranges from zero to two, $S$ must be unmarked with no excess and the two $B$ values agree. Any new ordinary point works, and there is one since the size gap is at least two. This proves 2-augmentation. Fill each group to at least two, then add ordinary points up to excess two if unmarked or complete one pair to a block if marked with no excess. All maximal sets have size $k+1$. In particular every pair extends to this size.

For an ordinary point $j$, take $S$ containing $i$, two points per group except for a singleton $`q\ne j`$ in the group of $j$. Take $T$ by removing $i$, adding $j$ and adding two more ordinary points in one other group, avoiding the completing point of the original pair there. This works for $`m\ge7`$. Only $j$ from $`T\setminus S`$ can extend $S$, and $T$ has size $k+1$. Forbidding the pair $i,j$ therefore destroys augmentation.

## A critical point

Give each ordinary point weight one and the marker weight $mz$. Divide the three level totals $`I_{2t+j}`$ by $`\binom m2^t m^j`$ for $j=0,1,2$, respectively. This leaves $R$ unchanged. Each normalized total is affine in $z$. As $m$ increases they converge coefficientwise to
```math
 a+2tz,\qquad b+z,\qquad c .
```
To see this, the factor of a group of size $s$ is $`\binom ms m^{2-s}/\binom m2`$. For sizes zero through four the limits are $`2,2,1,1/3,1/12`$. In a marked set the triple factor is instead $`1/(3m)`$ since there are $`\binom m2/3`$ blocks. The extra factor for the marker is $z$.

For $r$ groups the total factor for two units of excess without deficits is
```math
 H_r=Q_r+\frac{\binom r2}{9}=\frac{r(2r+1)}{36},
 \qquad Q_r=\frac r{12},
```
where $Q_r$ counts a single quartet. For unmarked sets on the lower level, no deficit contributes one. A single missing point needs a triple elsewhere. Two missing points can leave an empty group or two singletons and require two units of excess elsewhere. The middle level allows either one triple or one singleton and two units of excess. The upper level allows no deficit. Thus
```math
 \begin{aligned}
 a&=1+2t(t-1)/3+2tH_{t-1}+2t(t-1)H_{t-2},
 \\ b&=t/3+2tH_{t-1},\qquad c=H_t .
 \end{aligned}
```
In the marked contribution, only one singleton on the lower level and all pairs on the middle level survive in the limit.

The limiting ratio is $`(a+2tz)c/(b+z)^2`$. Its derivative has a simple zero with negative slope at
```math
 u=b-a/t=\frac{4t^3-15t^2+17t-18}{18t}\gt0 .
```
The numerator becomes $`4x^3+21x^2+35x+6`$ with $x=t-3$. Even at finite $m$ the derivative times the cube of the normalized middle total is affine. Hence for all large $m$ there is a positive critical point $`z_m\to u`$ with strictly negative second derivative. The derivative in the marker log weight vanishes there. All other log derivatives agree by transitivity and sum to zero by scale invariance. This gives full stationarity.

Write $`P_-,P_0,P_+`$ for the probability laws proportional to weight on these levels. The inclusion probabilities of each point $j$ now form an arithmetic progression $`b_j-\delta_j,b_j,b_j+\delta_j`$ by stationarity of the log ratio. For the marker let $`b_i=p_m,\ \delta_i=-d_m`$. Since $`a+2tu=t(b+u)`$ we have
```math
 p_m,d_m\longrightarrow p=\frac{u}{b+u}
 =\frac{4t^3-15t^2+17t-18}{D},
 \qquad D=2t^4+t^3-8t^2+17t-18.
```
In particular $`p\gt0`$, and $`p_m-d_m\gt0`$ at finite $m$ by the block rule. With $`n=tm+1`$, this gives the marker inequality $`|\delta_i|\gt\max(b_i/k,(1-b_i)/(n-k))`$ for large $m$. Each ordinary point has $`b_j=(k-p_m)/(tm)`$ and $`\delta_j=(1+d_m)/(tm)`$. Both lower bounds for it are strictly less than $`1/(tm)`$. In the notation of the [marginal test](../marginals.md), the marker also has
```math
 X_i\longrightarrow \frac{2tc}{b}
 =\frac{t(2t+1)}{2t^2-3t+7}\gt1.
```

## Definiteness in all directions

Let $M$ be the matrix of second differences $`P_-(ij)+P_+(ij)-2P_0(ij)`$ of joint inclusion probabilities, with $ii$ meaning inclusion of $i$. Its diagonal vanishes and its row sums are $`2\delta`$ by the fixed sizes. The [log Hessian](README.md#a-joint-second-order-constraint) is $`M-2\delta\delta^{\mathsf T}`$. Each marker–ordinary entry of $M$ is $`-2d_m/(tm)`$. By the transitivity on pairs, ordinary off-diagonal entries have just two values $A$ in the same group and $C$ in different groups.

Use the polynomial convention $`\binom y2=y(y-1)/2`$ even at negative arguments, and set
```math
 F=\sum_g\binom{s_g-2}2,\qquad
 e_m=\mathbb E_- F+\mathbb E_+F-2\mathbb E_0F .
```
The total within-group pair count differs from $F$ by $`\sum_g(2s_g-3)`$, whose expectation has zero second difference. Thus the pair count and ordinary row sums give
```math
 t\binom m2 A=e_m,\qquad
 (m-1)A+(t-1)m C=\frac{2(1+2d_m)}{tm}.
```

The group contributions to $F$ for sizes zero through four are $`3,1,0,0,1`$. In particular an empty group contributes three, two singletons contribute two and a quartet contributes one in addition to the deficit terms. Weighting the same counts as before by $F$, the limiting normalized totals are
```math
 \begin{aligned}
 f_-&=2t(t-1)/3+2t(3H_{t-1}+Q_{t-1})
    \\ &\quad+2t(t-1)(2H_{t-2}+Q_{t-2})+2tu,
 \\ f_0&=2t(H_{t-1}+Q_{t-1}),\qquad f_+=Q_t.
 \end{aligned}
```
Substitution gives
```math
 \begin{aligned}
 e=\lim e_m
 &=\frac{f_-}{a+2tu}-\frac{2f_0}{b+u}+\frac{f_+}{c}
 =\frac{4t^4-4t^3+5t^2-5t-90}{(2t+1)D}\gt0,
 \\ 1+2p-te&=\frac{3(t-1)(8t^3-16t^2+7t+18)}{(2t+1)D}\gt0 .
 \end{aligned}
```
Both numerators have positive coefficients in $t-3$. Consequently $`0\lt te_m\lt1+2d_m`$ for large $m$, equivalently $`0\lt(m-1)A\lt m C`$.

The Hessian acts by $-A$ on contrasts inside individual groups and by $`(m-1)A-mC`$ on contrasts of group constants with zero sum. These subspaces are orthogonal to $`\delta`$. On the remaining plane of a marker weight and a common ordinary weight, scaling lies in the kernel while varying just the marker gives strictly negative curvature as shown above. Thus the local maximum is strict modulo scaling.

## Further pair tests and comparison

The strict signs of $A,C$ and the marker–ordinary entries already give the strict second differences for oriented joint presence and oriented joint absence. For an ordinary pair within one group, the upper minus middle expected **total** within-group pair count tends to
```math
 2(1+p)+Q_t/c-f_0/(b+u).
```
This lies strictly between zero and five since $`f_0/b\lt 2`$ and $`Q_t/c\lt1`$. The corresponding difference counting all ordinary pairs tends to $`k+(k-1)p`$, since at size $r$ the count is $`\binom r2-(r-1)\mathbf 1_i`$. Hence the expected count across different groups increases as well. By symmetry both ordinary pair types increase in joint inclusion. The lower minus middle probability of joint absence is positive because it equals $`2(1+d_m)/(tm)`$ plus a difference of pair probabilities of order $`O(m^{-2})`$. For mixed pairs, with orientation reversed at the marker, the probabilities to compare at level $r$ are
```math
 \frac{r(1-p_r')}{tm},\qquad
 \frac{(tm-r+1)p_r'}{tm},
```
where $`p_r'`$ is the inclusion probability of the marker there. The first increases and the second decreases.

Finally the limiting value of the ratio at this critical point is
```math
 \frac{t^3(2t+1)}{2D}.
```
It equals $63/100$ at $t=3$ and is strictly below $3/5$ at every integer $`t\ge4`$. Indeed $`6D-5t^3(2t+1)`$ has positive coefficients in $t-4$. To beat this local maximum in the **same** system, take the weights just constructed for three groups, including their marker weight, and in each remaining group give two fixed points weight $L$ and the others $`L^{-1}`$. Divide every total by $`L^{2(t-3)}`$ and let $L$ grow. Only the sets containing exactly the two fixed points in each remaining group survive. They leave exactly the three levels of the three-group system since fixed pairs cost no excess. For sufficiently large $m$ and then finite sufficiently large $L$ this yields a value above $3/5$, as claimed.

## Checks and scope

[Exact count](stationary.py) uses integer occupancy counts for the two marker states, counts within-group pairs directly and solves for the rational critical weight. Run `python3 -B stationary.py` here. It checks $`3\le t\le16`$ for each $`m=2^{12}-1,2^{20}-1,2^{32}-1`$. For $`m=4095`$ the values at four and three groups are approximately 0.578275 and 0.629974. These finite checks illustrate the argument. The proof for fixed $t$ uses the strict limiting inequalities.

The remaining question in [issue 206](https://github.com/1337isnot1337/solved-conjectures/issues/206) concerns the size of the ratio compared with its ultra-log-concavity threshold. Neither the local maximum nor the comparison just given exceeds that threshold for large $m$. The [source search](https://github.com/1337isnot1337/solved-conjectures/issues/206#issuecomment-7655729253) concerns the original conjecture. Author checks only, without independent review or Lean verification.
