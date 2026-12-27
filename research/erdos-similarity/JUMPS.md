# Single changes of a covering count

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/532>

We strengthen the finite lower bound in the companion paper at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-similarity/COVER.md>. There is an absolute $`c>0`$ such that the conclusion there holds with $`2+c`$ in place of $`2`$. Thus for arbitrarily rapidly decreasing rational sequences chosen as in that paper, meeting almost every affine copy of **any** $`m`$ selected terms in the given rectangle costs at least $`(2+c-o(1))/m`$ in length. Here and below the hypothesis allows a proportion of missed copies tending to zero.

This still leaves the infinite similarity question at <https://www.erdosproblems.com/120> open. The improvement concerns a bound which tends to zero.

## 1. The obstruction

Use normalized length on the circle $`\mathbb T`$. Let $`x\in\mathbb T`$ and $`t\in[1,2]`$ be independent and uniform. Take $`m`$ slopes in descending order, possibly different for each $`m`$, satisfying

```math
0\lt a_1<1/16,\qquad 0\lt a_{i+1}\le a_i^2 .
\tag{1}
```

For a measurable set of length $`p`$ with indicator $`f`$ put

```math
y_i=x+a_i t,\quad Z=\sum_i f(y_i),\quad
h_i(x)=\int_1^2 f(x+a_i t)\,dt,\quad H=\sum_i h_i .
```

**Single-change theorem.** Suppose $`mp\to\lambda\in(0,\infty)`$ and $`H\to\lambda`$ in $`L^1`$. There cannot be sets of integers $`D_m`$ with no consecutive members such that $`\Pr(Z\in D_m)\to1`$. This applies also along any subsequence with $`m\to\infty`$.

The idea is to shift the center by a small random amount. If just one of the $`m`$ indicators changes, the two counts cannot both belong to $`D_m`$. We choose the size of the shift separately on small cells of centers and divide the time interval into bins. In a bin of low activity with quiet neighbors, an isolated change is much more likely than a pair of changes. To show that such bins cannot all be missing we study the first shift sizes at which the bins become active. A long ordered list of these sizes would let one predict the time from a single labelled point using a monotone rule. Section 5 rules this out.

### Deduction of the improved bound

The slopes chosen in (8) of the companion paper, including all subsequences, satisfy (1). Suppose the hit probability tends to one and $`mp\to2`$ in the circle problem. By (15)–(16) there, for every fixed $`L>3`$,

```math
-C/L-o(1)\le \mathbb E (Z_v-1)Y^2
 \le 4(mp-2)-\int \left(4(H-2)-J(H)\right)\,dx+o(1).
```

The continuous function $`4(z-2)-J(z)`$ vanishes only at two, is positive elsewhere on the nonnegative axis and grows at least linearly at infinity. This follows from the four formulas at the end of that proof. Letting $`L`$ grow gives $`H\to2`$ in $`L^1`$. Now for fixed $`L>3`$, with probability tending to one, $`Z_v=Z`$ and $`Z_w=Z`$. By (12) there, $`Y-(Z-4)\to0`$ in probability. Also the negative part of $`(Z_v-1)Y^2`$ tends to zero in $`L^1`$, by Hölder and the bounded third moment of $`Y`$, since $`\Pr(Z=0)+\Pr(H>L)\to0`$. The displayed upper bound forces the positive part to tend to zero as well. Hence $`Z\in\{1,4\}`$ with probability tending to one. This contradicts the single-change theorem.

The estimates in the companion paper are uniform in the choices of the slopes made there. In particular the summable errors in (8)–(9), the disjoint frequency bands and the bounds for any fixed number of initial terms are uniform. If no absolute improvement existed, one could take examples with $`m\to\infty`$, missed proportion tending to zero and $`mp\le2+o(1)`$. The earlier lower bound would give $`mp\to2`$ along these examples. The contradiction just obtained proves the improvement. Projection to the circle gives the same statement on the real line.

## 2. Preparing a fine density bound

Assume for contradiction the hypotheses of the theorem and $`\Pr(Z\in D_m)\to1`$. All limits below are as $`m\to\infty`$ unless indicated otherwise. Constants may depend on $`\lambda`$. We first trim a negligible fraction of indices and points to ensure uniform upper bounds on very short intervals.

For $`2\le i\le m`$ choose a dyadic length $`d_i`$ between $`a_{i-1}^{3/2}`$ and $`2a_{i-1}^{3/2}`$. Put $`d_1=1`$. Write $`E_i`$ for conditional expectation on the partition into standard dyadic intervals of length $`d_i`$, and $`F_i=E_i f`$. Then

```math
\max_{i\le m}
\left\|\sum_{j\lt i} F_j + (m-i+1)F_i-mp\right\|_1=o(1).
\tag{2}
```

Here are details. For $`j<i`$, $`\|E_i h_j-h_j\|_\infty\le 2d_i/a_j`$ by the moving average formula. For $`j\ge i`$, $`\|E_i h_j-F_i\|_\infty\le 4a_j/d_i`$ by the two endpoints of an interval. Thus $`E_i H`$ differs from $`\sum_{j<i}h_j+(m-i+1)F_i`$ in $`L^1`$ by $`o(1)`$ uniformly. Indeed the bounds sum for each $`i>1`$ to at most $`C\sqrt{a_{i-1}}`$, tending uniformly to zero in the tail. For bounded $`i`$, each individual difference is at most $`2p`$ in $`L^1`$, and the tail over $`j\ge i`$ is summable uniformly by (1). At $`i=1`$ the formula is exact.

We can replace $`h_j`$ by $`F_j`$ in these prefixes. The sum of the $`L^1`$ errors in replacing $`h_j-F_j`$ by $`E_{j+1}h_j-E_jh_j`$, $`j<m`$, tends to zero by the same summable bounds and the $`2p`$ estimate. The latter differences are orthogonal and the sum of their squared norms is at most

```math
\sum_j\int h_j^2\le\int H\max_j h_j=o(1).
```

In fact $`H\to\lambda`$ in $`L^1`$, and $`\max_j h_j\to0`$ in probability since it is bounded by twice the Hardy–Littlewood maximal function of $`f`$. This proves (2).

Let $`U_i=\sum_{j<i}(F_j-p)`$, $`N_i=m-i+1`$ and $`e_i=U_i+N_i(F_i-p)`$. Then

```math
U_{i+1}=(1-1/N_i)U_i+e_i/N_i .
```

Since $`U_1=0`$, (2) gives $`\max_i\|U_i\|_1=o(1)`$ and hence $`e=\max_i N_i\|F_i-p\|_1=o(1)`$. Choose $`m-n=\lceil m\sqrt{e+1/m}\rceil`$. Then $`n=m-o(m)`$ and $`\|F_{n+1}-p\|_1=o(p)`$.

Delete from $`f`$ the cells where $`F_{n+1}>2p`$, losing at most $`2\|F_{n+1}-p\|_1=o(p)`$ in length. Keep indices $`\lfloor\sqrt m\rfloor<i\le n`$. Neither change affects the count except on a set of probability $`o(1)`$. We keep the notation $`f,Z,h_i`$ for the trimmed objects, $`p`$ for the **original** density, and use just the retained indices. We have, for every interval $`I`$,

```math
\int_I f\le 2p(|I|+2d),\qquad d=d_{n+1}\le 2 a_n^{3/2}.
\tag{3}
```

Also $`\max_{i>j}a_i/a_j=o(1)`$ on the retained list.

For each fixed positive integer $`M`$, split $`[1,2]`$ into $`M`$ equal bins $`T_b`$ of length $`l=1/M`$. For each bin,

```math
\sum_i \frac1l\int_{T_b} f(x+a_i t)\,dt\longrightarrow\lambda
\quad\text{in }L^1(dx).
\tag{4}
```

Indeed the prefix replacement just proved applies also to the original bin averages, with constants depending on $`M`$. Their sum is bounded by $`M H`$ before trimming and their maximum tends to zero in probability. Thus the squared norm estimate works as before. The total of the $`F_i`$ differs from $`mp`$ by $`o(1)`$ in $`L^1`$ by (2) with $`i=m`$, and trimming costs $`o(1)`$ in $`L^1`$.


## 3. Measuring the first change near a point

Take $`s_0=a_n/m^5`$. For $`0<s\le s_0`$ define

```math
q_s(y)=\frac1{2s}\int_{-s}^s |f(y)-f(y+u)|\,du,\qquad
R(y)=\inf\{0\lt s\le s_0:q_s(y)\ge1/4\},
```

with infinity for the empty set. Use $`q_0=0`$. Almost every point is a Lebesgue point and $`q_s(y)`$ is continuous in $`s`$ there, including at zero, so the first crossing, when finite, is attained. All these functions are measurable, by taking suprema over rational radii on compact intervals and using continuity. Null sets in this definition are immaterial.

If $`|u|\le s`$ and the values at $`y,y+u`$ differ, then $`R\le s`$ at one of these points. Indeed the two intervals of radius $`s`$ overlap in at least half their lengths. For every interval $`I`$ we have

```math
\int_I q_s\le 2|\{R\le s\}\cap I|+2s,\qquad
|\{R\le s\}\cap I|\le C\int_I q_s+C s .
\tag{5}
```

The first inequality follows by averaging the endpoint observation. For the second, if $`q_s(y)<1/16`$ and $`R(y)\le s`$, at least a quarter of the points in the interval of radius $`R(y)`$ have the other color. At each such point $`z`$, $`q_s(z)\ge 7/16`$ by overlap of the two radius-$`s`$ intervals. Hence the maximal function of $`q_s`$ restricted to $`I+[-s,s]`$ is bounded below by an absolute positive constant at almost every point of $`I`$ with $`R\le s`$. Apply the weak maximal inequality.

Write $`w=1_{\{R\le s_0\}}`$. By (3), (5) and $`q_{s_0}\le f+\mathop{\mathrm{av}}_{[-s_0,s_0]} f(\cdot+u)`$,

```math
\int_I w\le C p|I|+C s_0+Cpd .
\tag{6}
```

In particular the average of $`w`$ is at most $`Cp`$ on any interval of length at least $`a_n/(100M)`$, for fixed $`M`$ and sufficiently large $`m`$. Also $`q_{s_0}\ge(1-O(p))f`$ because $`d=o(s_0)`$.

Partition the circle of centers into equal cells $`J`$ of length $`d'`$ between $`a_n/m^2`$ and $`2a_n/m^2`$. Let

```math
k_{i,b}(x,s)=\frac1l\int_{T_b}q_s(x+a_i t)\,dt,\qquad
K_b(J,s)=\frac1{|J|}\int_J\sum_i k_{i,b}(x,s)\,dx .
```

The latter is the expected number of indicators changing at a random center in $`J`$ and time in $`T_b`$, under the independent uniform shift $`u\in[-s,s]`$. It is continuous in $`s`$ by dominated convergence. We often write $`K_b(x,s)`$ for this cell average at the cell of $`x`$. Each $`k_{i,b}`$ varies by at most $`2d'/(a_i l)=o(p)`$ over a cell, uniformly in the radius and retained index. The sum varies by $`o(1)`$. By (4) and the lower bound for $`q_{s_0}`$, on cells of total length $`1-o(1)`$ all the bins have $`K_b(J,s_0)>\lambda/2`$.

## 4. A quiet bin and its neighbors

For $`1<b<M`$ put $`K_*=K_{b-1}+K_b+K_{b+1}`$, evaluated at the same cell and radius. We claim that for each fixed $`u>0`$,

```math
\int_{\mathbb T}\sup_{\{0\le s\le s_0:K_*(x,s)\le u\}}
 K_b(x,s)\,dx \le C u^2+o(1).
\tag{7}
```

The constant is independent of $`M,b,u`$. Throughout the proof errors tending to zero may depend on these fixed parameters.

Choose a maximizing radius $`s_J`$ on each cell. Take $`x`$ uniform on the whole circle, $`t`$ uniform on $`T_b`$ and $`z`$ uniform on $`[-1,1]`$, independently. Set $`v=z s_J`$ for $`x\in J`$. For fixed $`z`$ the new center $`x+v`$ has density at most three, since each cell translates by less than its length. Both counts therefore belong to $`D_m`$ except with probability $`o(1)`$. The number $`N`$ of changed indicators cannot equal one when both counts do so. In particular

```math
\mathbb E N\le o(1)+\mathbb E[N(N-1)].
```

We bound the pairs. Fix an absolute constant $`A`$ to be chosen large, and put $`r=A u`$. In a cell call an index frequent if its cell average of $`k_{i,b-1}+k_{i,b}+k_{i,b+1}`$ at $`s_J`$ exceeds $`r p`$. There are at most $`u/(r p)`$ frequent indices in a cell.

### Pairs containing a frequent index

For any distinct $`i,j`$, conditional on a cell and fixed $`z`$, let $`C_i=|f(y_i)-f(y_i+v)|`$. We have

```math
\mathbb E_{J,T_b} C_i C_j
 \le 4p\,\mathbb E_{J,T_b} C_i+o(p^2).
\tag{8}
```

Indeed use $`y_i,t`$ as coordinates with $`x`$ lifted to its cell in the real line. At fixed $`y_i`$ the allowed times form an interval. The integral of $`C_j`$ over it is at most four times $`p`$ times its length plus $`8p d/|a_i-a_j|`$, by (3) applied to the two endpoint indicators. Over the full range $`J+a_i T_b`$ the integral of $`C_i`$ is at most $`C p a_i l`$ by (3). After dividing by $`d'l`$, the error is $`O(p^2 d/d')=o(p^2)`$, since $`|a_i-a_j|\ge a_i/2`$. The estimates are uniform over cells, indices and shifts.

Sum (8) with $`j`$ frequent and $`i`$ arbitrary, allowing both orders. The cost of these pairs is at most $`(8/A)\mathbb E N+o(1)`$ since $`m p`$ stays bounded.

### Pairs of the remaining indices

For each retained $`i`$ use a fixed equal-cell grid on the circle with cell length between $`a_i l/4`$ and $`a_i l/2`$. Define a set $`U_i`$, independent of $`x,t,z`$, by keeping the points $`y`$ with finite $`R(y)`$ for which

```math
\frac{|\{z'\in I:R(z')\le R(y)\}|}{|I|}\le C_0 r p
\quad\text{in the grid cell }I\text{ containing }y .
```

This has density at most $`C_0 r p`$ in each cell by the definition of a quantile, including when there are ties.

If $`i`$ is not frequent in $`J`$ and changes, either $`y_i`$ or $`y_i+v`$ belongs to $`U_i`$ for a sufficiently large absolute $`C_0`$. In fact one of these points has $`R\le s_J`$. Its grid cell lies inside the three-bin interval $`x+a_i(T_{b-1}\cup T_b\cup T_{b+1})`$. The integral of $`q_{s_J}`$ on that interval is at most $`a_i l(r p+o(p))`$ by the cell variation bound. Now apply (5), using $`s_0/(a_i l)=o(p)`$.

For distinct $`i,j`$ we bound the probability that the selected endpoints belong to $`U_i,U_j`$, allowing each choice of two endpoints. For fixed $`z`$, on each cell of centers the two equations

```math
x'+a_i t'=y_i+\alpha v,\qquad x'+a_j t'=y_j+\beta v
\quad(\alpha,\beta\in\{0,1\})
```

define a translation in the parameter plane. Its time displacement is at most $`s_0/|a_i-a_j|=o(l)`$, and its center displacement at most $`3s_0`$. The images thus overlap at most three times and stay within the three bins. Suppose $`a_i>a_j`$. In the variables $`x'+a_i t', x'+a_j t'`$ the density is at most $`3/(l|a_i-a_j|)`$ on a circular strip. For a fixed second coordinate the allowed first coordinate lies in an interval of length $`3l|a_i-a_j|`$, comparable to $`a_i l`$. Its intersection with $`U_i`$ has length at most $`C r p a_i l`$ by covering with grid cells. Since $`|U_j|\le C_0 r p`$, the pair probability is at most $`C r^2 p^2`$. Summation over the four choices and all pairs costs $`O(r^2)`$.

Choose $`A=32`$, absorb the frequent terms, and recall that $`\mathbb E N`$ is the left side of (7). This proves (7).


## 5. A monotone prediction is inaccurate

We will need the following estimate for the same marks $`R`$ and $`w=1_{\{R\le s_0\}}`$. For any $`\gamma>0`$ there is $`\eta>0`$ such that for all sufficiently large $`m`$,

```math
\sum_i\int_{\mathbb T}\int_1^2
 w(y_i)\,1_{\{|t-P_x(R(y_i))|\le\eta\}}\,dt\,dx<\gamma .
\tag{9}
```

Here $`P_x`$ is an arbitrary measurable family of monotone functions from the extended half-line to $`[1,2]`$. The orientation may depend on $`x`$. Only the local upper density bound (6), $`mp=O(1)`$ and separation $`\max_{i>j}a_i/a_j=o(1)`$ will be used.

At a given $`x`$, sample an index and a time with measure

```math
d\mu_x(i,t)=w(x+a_i t)\,dt,\qquad t\in[1,2],
```

using counting measure on indices. Its mass $`B(x)`$ is bounded by an absolute constant depending on the bound on $`mp`$, by (6) with $`M=1`$. A given index has mass at most $`Cp`$. If (9) fails, on a set of centers of measure bounded below we have $`B(x)\ge\gamma/2`$ and the normalized law $`\mu_x/B(x)`$ has a success probability bounded below by some fixed $`2\alpha>0`$. All these lower bounds can be chosen using only $`\gamma`$ and the mass bound. Take $`k`$ independent samples from this normalized law. For fixed sufficiently large $`k`$, with probability at least a half at least $`\lceil\alpha k\rceil`$ are successful, by the elementary variance bound for binomial variables. For fixed $`k`$ the chance of a repeated index is $`o(1)`$ on these centers.

We give an upper bound for the existence of $`r=\lceil\alpha k\rceil`$ such samples. Fix one choice of $`r`$ samples, order by increasing index and first take the increasing orientation for $`P_x`$. Within this list write $`t_j`$ and $`R_j`$ for the times and marks. Let $`T_j=P_x(R_j)`$. If all are successful, $`|T_j-t_j|\le\eta`$. Insert the marks in this order, breaking ties by order of arrival. At each step consider the two earlier marks immediately bracketing the new one, using boundary values 1 and 2 when needed. The predicted times are in the same weak order. The sum of squared gaps between successive predicted times, including the two boundary gaps, starts at one and never increases. An insertion at distance at least $`\eta`$ from **both** neighboring predictions reduces it by at least $`2\eta^2`$. Hence, with at most $`1/(2\eta^2)`$ exceptions, the new **actual** time lies within $`3\eta`$ of an actual time of one of its two neighbors or the corresponding boundary. The identities of those neighbors depend only on the marks up to this step. For the decreasing orientation reverse the order of the marks.

For fixed ordered distinct indices $`i_1<\cdots<i_r`$, suppose we require this neighbor condition at a specified set of $`q`$ steps. The integral with respect to

```math
 dx\,\prod_{j=1}^r w(x+a_{i_j} t_j)\,dt_j
```

of those conditions is at most

```math
(Cp)^r (20\eta)^q
\tag{10}
```

for fixed $`r,\eta`$ and sufficiently large $`m`$. To see this, eliminate the last time $`t_r`$. Introduce a dummy variable $`u`$ uniform on $`[1,2]`$. Holding $`t_r,u`$ fixed, change variables by

```math
 x'=x+a_{i_r}(t_r-u),\qquad
 t'_j=t_j-\frac{a_{i_r}}{a_{i_j}}(t_r-u)\quad(j\lt r).
```

All sampled points, and thus all marks, are now independent of the old integration variable $`t_r`$ in the formulas, with last point $`x'+a_{i_r}u`$. The earlier times change by $`o(1)`$ uniformly. Enlarge their intervals of integration and the tolerances in their conditions by $`o(1)`$ to remove this dependence. If required, the last condition now permits $`t_r`$ in two intervals of total length at most $`12\eta+o(1)`$. Otherwise its integration costs at most $`1+o(1)`$. Drop this condition after integration. The previous conditions no longer involve the last mark. Integrating $`w(x'+a_{i_r}u)`$ over $`u`$ costs at most $`Cp`$ by (6). Repeat backward. The total enlargements are $`o(1)`$ since $`r`$ is fixed. This proves (10). In particular no regularity of the mark or the predictor was assumed in the change of variables.

For the chosen subset of samples, summing (10) over the original ordered assignments of distinct indices costs at most $`m^r`$ possibilities, each sorted as just described. Normalization on the centers under consideration costs at most $`(2/\gamma)^r`$. There are at most $`2^r`$ choices of exceptional steps and two orientations. Summing over subsets of samples, the integrated probability of finding at least $`r`$ successes with distinct indices is bounded by

```math
2^{k+1} C_\gamma^r
  (20\eta)^{r-1/(2\eta^2)}
\tag{11}
```

when $`20\eta<1`$, with the constant independent of $`k,\eta`$. Choose $`\eta`$ sufficiently small in terms of $`\gamma,\alpha`$ and the mass bound, then $`k`$ sufficiently large and finally $`m`$ large. The bound contradicts the fixed positive lower bound from independent sampling. This proves (9).

## 6. The first crossings force such a prediction

We apply (7) at several activity levels. If $`v>0`$, the implication

```math
K_b(x,s)\ge v\quad\Longrightarrow\quad
K_*(x,s)>v^{2/3}\quad\text{for all such }s
\tag{12}
```

fails on a set of centers of measure at most $`C v^{1/3}+o(1)`$, by (7) with $`u=v^{2/3}`$ and Markov's inequality. Indeed a failure makes the supremum there at least $`v`$. The constant is independent of $`M,b,v`$.

Fix a small $`\delta>0`$ depending only on the constants and $`\lambda`$. Take $`M`$ sufficiently large and let

```math
v_0=M^{-10},\qquad v_{j+1}=v_j^{2/3}/3 .
```

Stop at the first $`L`$ with $`v_L\ge\delta`$. For small enough $`\delta`$ the levels increase at least geometrically up to this step, $`v_L<\lambda/2`$, $`v_L\le\delta^{2/3}/3`$ and $`L=O_\delta(1+\log\log M)`$ by the recurrence for the logarithms. In particular

```math
\sum_{j\lt L}v_j^{1/3}\le C\delta^{1/3}.
```

Work on centers where every bin reaches level $`v_L`$ and (12) holds at level $`v_0`$ for every interior bin. This costs at most $`CM v_0^{1/3}+o(1)`$ in measure. All the following crossing times are defined on these centers. Let $`s_b(v)`$ be the first radius at which $`K_b(x,s)`$ reaches $`v`$, suppressing $`x`$ from the notation. These times exist by continuity. Write $`s_b=s_b(v_0)`$.

For each interior bin there is a neighbor with strictly smaller $`s_b`$. Indeed at $`s_b`$ the three-bin sum exceeds $`v_0^{2/3}>3v_0`$. Consequently the list of $`s_b`$ increases strictly up to its maximum and decreases strictly afterwards, allowing a tie of length two at the maximum and allowing either side to be empty. This follows because a nonincreasing step forces the next step to be strictly decreasing. Choose the longer strict segment, reversing bin order if necessary so that its times strictly increase. Its length is at least $`M/2`$. Both the segment and its orientation may depend on $`x`$. In the reversed case interpret bin subscripts below in the reversed order.

Take a bin $`b`$ in this segment with $`b+L+1`$ still in the segment. Starting at $`b+L`$, go backwards one bin at a time and use (12) at level $`v_j`$ in bin $`b+L-j`$, $`0\le j<L`$. Provided none fails,

```math
s_b(v_L)\lt s_{b+L}.
\tag{13}
```

Indeed at the first crossing in the current bin at level $`v_j`$, the next bin in the segment has not yet reached its preceding level, $`v_{j-1}`$ for $`j>0`$, or $`v_0`$ at the first step. This is true initially by the strict ordering and is preserved by the strict inequality at each step. Its activity is thus at most $`v_j`$. By (12) the previous bin has activity greater than $`v_j^{2/3}-2v_j\ge v_{j+1}`$. Its first crossing at the latter level is strictly earlier. This proves (13) without assuming that activity itself increases with radius.

In the product of uniform center measure and uniform bin measure the proportion of starting pairs $`(x,b)`$ lost to failures in these backward steps is at most

```math
2C\sum_{j\lt L} v_j^{1/3}+o(1).
```

For each step and either possible orientation this follows by shifting the bin index in the average of the exceptional measures in (12). We lose also at most $`(L+1)/M`$ at the ends of the chosen segment. Thus for sufficiently small fixed $`\delta`$, sufficiently large fixed $`M`$ and then large $`m`$, (13) holds on at least a quarter of the original product space of centers and bins.

On every such pair the mark interval

```math
s_b < R(y_i)\le s_{b+L}
\tag{14}
```

captures mass at least $`\delta/4`$ in the sum over indices with $`t`$ uniform in bin $`b`$. For the upper cutoff use (13), the first inequality of (5) at $`s_b(v_L)`$ and the activity $`v_L\ge\delta`$. For the lower cutoff subtract at most $`C v_0+o(1)`$ by the second inequality of (5) at $`s_b`$. Here the variation from cell averages is $`o(1)`$ and the summed boundary errors are at most $`C m s_0/(a_n l)=o(1)`$.

Invert the ordered list of thresholds on the chosen segment. For a mark between two thresholds return the center time of the bin at the upper threshold, extending by the extreme bin centers outside the range. This defines a monotone $`P_x`$ in the appropriate orientation, with any monotone choice on unused centers. The choice is measurable since it can be made cell by cell. For (14) the prediction error is at most $`(L+1)/M`$. Integrating over the good pairs, the left side of (9) with this tolerance is at least $`\delta/16`$. But (9) with $`\gamma=\delta/32`$ applies for a fixed positive tolerance, and $`(L+1)/M`$ is smaller than that tolerance for sufficiently large $`M`$. This is the promised contradiction and proves the single-change theorem.

The proof is a written argument, with no claim of formal verification or of a resolution of the infinite problem.
