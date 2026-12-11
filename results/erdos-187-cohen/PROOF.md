# One coloring below the logarithmic scale in Cohen's problem

**Theorem.** There is a two-coloring of the integers for which the longest monochromatic arithmetic progression of positive common difference $`d`$ has length

```math
L(d)=O\left(\frac{\log d}{\log\log d}\right)
\qquad(d\to\infty).
```

In particular no positive constant times $`\log d`$ is guaranteed infinitely often. The theorem concerns the [specific rate question in Erdős 187](README.md). Section 8 also gives a version with many points of each color. The best general lower bound remains a separate question.

## Outline and attribution

[OpenAI, *Quantitative Superexponential Bounds for van der Waerden Numbers*, Sections 2–6](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026) uses circle coordinates, a dilation by small periods, a mesh refined towards a cut, random label colors and sparse changes indexed by a box and a squared-norm band. We use those ideas and give the details needed here. A periodic extension of one finite construction has no control at multiples of its period.

We work with arbitrarily many dyadic lengths at once. Each level supplies a label and a sparse bit. We give one outer color to the **whole tuple** of labels and add the sparse bits modulo two. Four facts make it possible to handle very different lengths in the same coloring.

1. Rounding to nested input grids makes the far higher levels constant on a suitable subprogression.
2. A sparse bit can recur often on another scale. Within the visits to a box we can bound the number of runs of ones by the number of **distinct** positive keys times an absolute constant.
3. The shortest gap $`h`$ between equal full labels gives a block of $`h`$ distinct labels. When $`h`$ is large, an extra scalar coordinate forces the sparse bits from levels much larger than $`h`$ to have few changes on some such block.
4. When $`h`$ is small, the squared-norm words have short descriptions. The random perturbation deals with few distinct labels. When there are many distinct labels, the outer coloring deals with the prescribed perturbation words.

All probability spaces in the construction are finite. We use natural logarithms unless the base is specified.

## 1. Parameters and coordinates

Choose a sufficiently small absolute constant $`\eta\in(0,1/8)`$, then a sufficiently small $`c>0`$ depending on $`\eta`$. Put $`\alpha=10^4c`$. We specify the smallness requirements below. Use levels $`j_0\le j\le J`$, where $`j_0`$ is sufficiently large in terms of these constants and $`J\ge j_0`$ is arbitrary. Write $`K_j=2^j`$ and

```math
A_j=2^{\lceil c K_j \log_2 K_j\rceil},\qquad B_j=A_{j-1}.
```

Define $`A_j`$ also just outside this range whenever needed. In the definitions at one level suppress the subscript $`j`$, writing $`K,A,B`$. Put

```math
D=\lceil K^{1/10}\rceil,\quad
q=2^{\lceil 3c K\log_2 K/D\rceil},\quad
P=A q^D,\quad R=A/B,\quad U=K^{12}.
```

For all sufficiently large $`K`$ we have

```math
K A_{j+1}\lt P/2,\qquad
\log P\le 5c K\log K,\qquad
\log q=O(K^{9/10}\log K).
\tag{1}
```

Moreover $`R`$ is an even integer and $`R/q^b`$ exceeds every fixed power of $`K`$ for every fixed $`b>0`$, by comparing logarithms.

At the integer $`n`$ use the rounded input $`n'=B\lfloor n/B\rfloor`$. Let

```math
y_r(n)=\frac{n'}{A q^r}\pmod 1
\quad(1\le r\le D),\qquad y(n)=(y_1(n),\ldots,y_D(n)).
```

Choose representatives in $`[-1/2,1/2)`$. A box records which of $`U`$ equal half-open intervals contains each coordinate, using this centered interval. The **key** at level $`j`$ is

```math
F_j(n)=\left(\mathrm{box}(y(n)),\ \left\lfloor q^2|y(n)|^2\right\rfloor\right).
```

Here $`|\cdot|`$ is Euclidean length. This key is periodic of period $`P`$ since $`B`$ divides $`P`$.

### Labels

Write $`\Lambda(s)=\mathop{\mathrm{lcm}}(1,\ldots,\lfloor s\rfloor)`$,
$`M=\Lambda(K^{1/2})`$ and $`L=\Lambda(\eta K)`$. We use $`\log\Lambda(s)=O(s)`$ with an absolute constant. Indeed $`\Lambda(2m)/\Lambda(m)`$ divides $`\binom{2m}{m}`$. Each new prime power between $`m`$ and $`2m`$ contributes its prime to the binomial by the factorial valuation formula, and there is at most one such power per prime. Iterate on powers of two and round up.

The level label records the following scalar interval indices.

- For each $`r`$, record a refined interval for $`y_r`$. In either half of the centered interval measure distance $`\rho`$ from the nearer cut point $`-1/2`$ or $`1/2`$. Record the half, distinguish distance zero, divide each dyadic band of positive distances $`[2^{-b-1},2^{-b})`$ up to $`1/2`$ into $`U`$ equal parts, and distinguish the endpoint $`1/2`$. Only distances at least $`\Delta_r=B/(A q^r)`$ can occur when positive, as the cut is on that grid. Thus only $`K^{O(1)}`$ intervals are needed per coordinate by (1). Two values in one interval differ by at most $`\rho/U`$ where $`\rho`$ is the smaller distance. All boundary rules are fixed.
- For each $`r`$, record the interval of $`n'/(M A q^r)\bmod 1`$ among $`M U`$ equal intervals of $`[0,1)`$.
- Record the interval of $`n'/(L P)\bmod 1`$ among $`L U`$ equal intervals of $`[0,1)`$.

Write $`W(n)`$ for the tuple of all level labels. We seek a coloring of the form

```math
C(n)=\xi(W(n))+\sum_{j=j_0}^J b_j(F_j(n))\pmod 2 .
\tag{2}
```

The functions $`b_j`$ will be chosen first and $`\xi`$ last.

### The words we must control

Consider $`k=K_i`$, $`j_0\le i\le J`$, and any progression

```math
n_t=a+td,\qquad 0\le t\lt k,\qquad A_i\le d\lt A_{i+1}.
\tag{3}
```

It suffices to treat words (3) whose rounded inputs are constant at all levels $`j\ge i+3`$ in the construction. Indeed, the span of a progression with $`2k`$ terms in this range is less than $`A_{i+2}=B_{i+3}`$. All further grids are coarser and nested. Splitting at the possible single boundary leaves at least $`k`$ consecutive indices on one side. Henceforth take only these words (3), calling levels $`j\le i+2`$ present in the construction active. Their lengths $`K_j`$ are at most $`4k`$. Higher levels add only a constant to the perturbation and fixed entries to the full label.

## 2. Runs within a box

Here we work at **any** one level, with **any** integer progression $`a+td`$ of length $`m\le K^4`$. There is no restriction on the magnitude of the step. We abbreviate the snapped representatives by $`y_t=y(n_t)`$ and put

```math
\delta_t=\{n_t/B\},\qquad w_t=y_t+\delta_t\Delta,\qquad
\Delta=(\Delta_1,\ldots,\Delta_D).
```

Thus $`w_{t,r}\equiv n_t/(A q^r)\pmod 1`$. We keep these actual lifts even if they just exceed the centered interval.

**Box lemma.** On the subsequence of visits to any one box, each key occurs in at most 20 intervals of visits. If no two different visits to the box have $`|w_t-w_s|_\infty<1/(3q)`$, each key occurs at most 20 times.

**Proof.** On the visit set the range of each coordinate of $`w`$ has length at most $`1/U+\Delta_1`$. The lifts are affine in the index on this set. Indeed, for three visit indices $`s,t,u`$ the vector

```math
(t-s)(w_u-w_s)-(u-s)(w_t-w_s)
```

is integral in each coordinate and its sup norm is at most $`2m(1/U+\Delta_1)<1`$. Sets of one or two visits need no such test.

First suppose the separation in the lemma holds. We have

```math
\left|q^2|w_t|^2-q^2|y_t|^2\right|=O(Dq/R)<1
```

by the bound on $`R`$. Hence for a single key the squared norms of the points $`q w_t`$ on a line lie in an interval of length three. In a unit-speed parameter measured from the closest point of that line to the origin, the squared norm is a constant plus the square of the parameter. Each half-line thus contributes an interval of length at most $`\sqrt 3`$. The separation is at least $`1/3`$, giving at most 20 visits.

Now take a close pair $`s,t`$. For $`r<D`$ the number

```math
q(w_{t,r+1}-w_{s,r+1})-(w_{t,r}-w_{s,r})
```

is integral with modulus less than one. Therefore the vector difference $`w_t-w_s`$ is parallel to $`\Delta`$, possibly zero. In particular

```math
\|(t-s)d/P\|\le |w_{t,D}-w_{s,D}|<1/(3q^D),
\tag{4}
```

where $`\|\cdot\|`$ denotes distance to the nearest integer. By affinity all visits satisfy $`w_u=w_s+z_u\Delta`$ with $`z_u`$ affine in $`u`$, taking $`z_u=0`$ for the constant case. The last coordinate gives

```math
z_u\equiv(n_u-n_s)/B\pmod{P/B}.
```

Since $`P/B`$ is integral, $`\delta_u=\{\delta_s+z_u\}`$. Subtracting the rounding term yields

```math
y_u=y_s+\lfloor \delta_s+z_u\rfloor\Delta .
```

These points move monotonically along a line, allowing stays. A squared-norm band meets a line in at most two intervals, so its visits form at most two runs. This proves the lemma.

At level $`i`$ of (3), (4) is impossible, since $`A_i\le |t-s|d<P_i/2`$ and $`A_i/P_i=q_i^{-D_i}`$. Thus the **active target level** has every key of multiplicity at most 20.

**Slow last coordinate.** Suppose $`\|d/P\|\le 2/U`$. For any bit assignment to the keys, let $`T`$ be the number of distinct keys assigned one along this progression. Its bit word has at most $`40T`$ adjacent changes.

Indeed if there is no close pair within any box then at most $`20T`$ positions are ones. If there is a close pair, let $`d_*`$ represent $`d`$ modulo $`P`$ with $`|d_*|\le 2P/U`$. As $`2m/U<1/2`$, (4) gives $`|d_*|< A/3`$. We may replace $`d`$ by $`d_*`$ throughout by periodicity. The snapped inputs on this progression are monotone and have total range at most $`m A/3+B`$. The resulting motion in each coordinate before reduction has length less than $`1/U`$ for large $`K`$. Thus each coordinate can change its box interval at most once, including a possible passage across the cut. Each box occurs on a contiguous interval of indices. Now the box lemma gives at most $`20T`$ runs of ones over the whole progression, proving the change bound.

## 3. Counting words of labels

We give the counting details, including the dependence on the number of levels. We use the elementary bound that the sign patterns of $`s`$ affine functions in a fixed number $`b`$ of real variables number at most $`O_b((s+1)^b)`$, including zeros. The regions avoiding the hyperplanes have this bound by induction on hyperplanes and dimension, since each new split is counted on the inserted hyperplane. For patterns with zeros, choose $`r`$ independent equations defining the common flat. Their $`O_b((s+1)^r)`$ choices times the region bound in dimension $`b-r`$ suffice.

At a single level, for $`m`$ positions, put

```math
f_t=\lfloor \{a/B\}+t\{d/B\}\rfloor .
```

This has $`m^{O(1)}`$ possibilities for $`m\ge2`$ by the two-variable bound with $`O(m^2)`$ comparisons. Given $`f`$, each scalar path before choosing representatives has the form

```math
u+t v+\gamma f_t\pmod 1,\qquad 0\le u,v\lt1 ,
\tag{5}
```

for some fixed $`0\le\gamma\le1`$, since $`n_t'/B=\lfloor a/B\rfloor+t\lfloor d/B\rfloor+f_t`$. A partition with $`N`$ intervals or singleton cells thus gives at most $`O((m^2 N+1)^2)`$ words using the lifted boundaries. In particular the box words have log count $`O(D\log(Km))`$. These bounds allow arbitrary shifts and steps.

For a uniform partition with $`N`$ cells, subtract the initial bin index modulo $`N`$. **If a pair of bin indices agrees**, the relative words number only $`m^{O(1)}`$ regardless of $`N`$. To see this, fix an equal pair with gap $`h`$. Then

```math
|h v+\gamma(f_{s+h}-f_s)-l|<1/N
```

for one of $`O(m)`$ integers $`l`$. On the resulting interval for $`v`$, write $`Nu`$ as an integer plus a fractional part. The varying real quantity inside the relative floor, $`\{Nu\}+Nt v+N\gamma f_t`$, has range of length at most $`1+2m/h`$ at any position. The two-variable comparison bound proves the assertion after summing over pairs and integers. A prescribed absolute bin at any one position then recovers the absolute word.

For a full label word in (3) let $`h`$ be the least gap between equal labels, and set $`h=k`$ if all labels are distinct. Two consequences will be used.

- For $`h<k`$, the logarithm of the number of words containing a **specified tuple**, and also of the number of equality patterns without specifying a tuple, is $`O(k^{1/10}\log k)`$. In each uniform coordinate use the relative bound. At a specified position the tuple restores absolute values. In the refined coordinates the total number of bins per coordinate is polynomial in $`k`$. Sum the bounds over $`\sum_{j\le i+2}D_j=O(k^{1/10})`$ coordinates up to a constant factor. The arbitrary higher tail is constant, hence irrelevant to equality and fixed by one tuple.
- For $`h=k`$, the log count through any given tuple is at most $`C_1\eta k+o(k)`$ for an absolute $`C_1`$. Use (5) directly. The large uniform labels cost at most a constant times

```math
\sum_{j\le i+2}\bigl(D_j\log M_j+\log L_j+(D_j+1)\log k\bigr)
=O(k^{3/5})+O(\eta k)+O(k^{1/10}\log k).
```

All level sums here and below are restricted to the levels present. All asymptotic bounds are uniform in $`J`$.

## 4. Short gaps and norm words

Suppose now that $`h\le k^{2/5}`$ in (3). We claim that the simultaneous words of **actual keys** at the active levels have log count

```math
O(k^{9/10}\log k).
\tag{6}
```

At levels $`K_j<k^{4/5}`$ we may count by $`P_j^2`$ since the entire key word depends only on the two residues of the start and step. The sum of these logarithmic costs is $`O(k^{4/5}\log k)`$.

At any higher active level use its unsubscripted parameters. Then $`h\le K^{1/2}`$, so $`h`$ divides $`M`$. Equality at a pair with gap $`h`$ of the uniform labels with $`M U`$ bins gives

```math
\left|\frac{hd}{Aq^r}-lM\right|\le 1/U+\Delta_r
```

for some integer $`l`$, since the difference of the two input rounding errors is at most $`B`$. Thus $`d/(Aq^r)`$ has a representative $`v_r`$ modulo one with $`|v_r|\le 2/U`$. Before centering we may use lifts

```math
a/(Aq^r)+t v_r-\delta_t\Delta_r.
\tag{7}
```

Their total range is at most $`k|v_r|+\Delta_r<1/4`$. Consider a coordinate requiring two different integer subtractions to center the lifts. The lifts must straddle a cut, including the possibility of equality. Each representative is within $`k|v_r|+\Delta_r`$ of the cut. At the pair of equal refined labels the distance is at most $`(k|v_r|+\Delta_r)/U`$. Their difference in (7) has modulus below $`1/2`$, so

```math
h|v_r|\le \Delta_r+(k|v_r|+\Delta_r)/U,\qquad |v_r|\le2\Delta_r.
```

The whole representative word in such a coordinate has only $`k^{O(1)}`$ possibilities. Indeed subtract the crossed half-integer from (7) and divide by $`\Delta_r`$. The result is an integer since $`1/\Delta_r`$ is even. It equals $`\lfloor a_*+t v_*\rfloor`$, where $`|a_*|\le 2k+2`$ and $`|v_*|\le2`$. This follows by restoring the fractional part $`\delta_t`$. The signed integers determine the centered values even at the cut. Count by affine comparisons.

Choose all crossing coordinates and their words at logarithmic cost $`O(D\log k)`$. In the remaining coordinates each representative is affine in $`1,t,f_t`$ since (7) uses one fixed integer subtraction and $`\delta_t=\{a/B\}+t\{d/B\}-f_t`$. Given the floor word and the crossing data, the scaled squared norms are therefore a known function of $`t`$ plus a linear combination of

```math
1,\quad t,\quad f_t,\quad t^2,\quad t f_t,\quad f_t^2.
```

Only the six coefficients vary. Taking floors requires at most $`O(k(Dq^2+1))`$ affine comparisons in these six variables. The log count of integer-band words is $`O(\log k+\log q)`$ besides the data already counted. The box words cost $`O(D\log k)`$. Sum over the dyadic levels through $`4k`$ and use (1) to obtain (6).

## 5. Choosing the sparse bits

Assign all $`b_j`$ independently across keys and levels, each bit at a level of length $`K`$ taking value one with probability $`p=K^{-1/32}`$. We seek two simultaneous properties.

**Few distinct positive keys.** At each level, along every progression of every length $`1\le m\le K^4`$, require that the number of distinct keys assigned one be at most

```math
T_K(m)=\alpha K+K^{-1/64}m .
\tag{8}
```

For any word there are at most $`m`$ distinct keys, and the probability of exceeding $`T=T_K(m)`$ is at most $`(e m p/T)^T`$ if $`T<m`$, by the binomial bound using the next integer. This is at most $`\exp(-T\log K/80)`$ for large $`K`$. The number of words is at most $`K^4 P^2`$. By (1) and $`\alpha=10^4c`$ the sum of failure bounds over levels tends to zero as $`j_0`$ tends to infinity.

**Short gaps with few labels.** For every word (3) with $`h\le k^{2/5}`$ and at most $`k^{15/16}`$ distinct full labels, require that (2) be nonconstant for **every** outer assignment. Condition on all bits outside the target level $`i`$. The higher constant tail may be absorbed into the target color. The equality patterns of labels, words of active keys, color choices on the distinct labels and the desired constant bit give at most

```math
\exp\bigl(O(k^{9/10}\log k)+O(k^{15/16})\bigr)
```

tests, by Sections 3 and 4. Each prescribes values for at least $`k/20`$ independent level-$`i`$ bits by the box lemma, or is inconsistent. Its probability is at most $`\exp(-k^{31/32}/20)`$. This bound on the union is uniform in the conditioning, so we may remove the conditioning and sum over $`i`$. The total tends to zero. These two arguments use the original product distribution separately. Their union bound gives an assignment satisfying both properties. Fix such bits for the rest of the proof.

## 6. Long gaps and words of perturbations

Let $`k^{2/5}<h\le k`$. Every block of $`h`$ consecutive positions has distinct labels. We show that **some** such block has its word of perturbations in a family of at most $`\exp(\varepsilon h)`$ words, common to all progressions with these parameters. Here $`\varepsilon>0`$ can be any sufficiently small fixed constant by choosing $`c`$ small in terms of $`\eta,\varepsilon`$ and then $`j_0`$ large. We can allow an arbitrary constant bit from the higher tail.

### Levels with $`K\le h/\eta`$

We count on **every** block of length $`h`$. For $`K<h^{1/2}`$ the total log count by periodicity is $`O(h^{1/2}\log h)`$. For $`h^{1/2}\le K\le h/\eta`$, first specify the box word, at log cost $`O(D\log h)`$ per level. The sum of these costs is $`o(h)`$ for fixed $`\eta`$. List the positions grouped by box in a fixed order, preserving the order inside each box. Since $`h\le K^4`$, by (8) and the box lemma the resulting bit word has at most $`20T_K(h)`$ runs of ones.

A binary word with at most $`r`$ runs of ones can be specified by at most $`2r`$ endpoints among $`h+1`$ gaps. By the binomial bound this costs at most $`O(T_K(h)\log(e h/T_K(h)))`$ in logarithmic count, with an absolute constant when $`T_K(h)/h`$ is sufficiently small. The specified box word restores the original order. The sum of these last costs divided by $`h`$ is at most

```math
O\left(\frac{\alpha}{\eta}\log\frac{e\eta}{\alpha}\right)+o(1).
\tag{9}
```

Indeed use subadditivity of $`x\log(e/x)`$ on positive arguments with sum at most one. The terms $`\alpha K/h`$ are bounded down the levels by $`(\alpha/\eta)2^{-l}`$ for $`l=0,1,\ldots`$, giving (9) by summation. The terms $`K^{-1/64}`$ start at $`K\ge h^{1/2}`$ and their total cost tends to zero.

### Levels with $`K>h/\eta`$

Such active levels are possible only when $`h<k`$, since $`K\le4k`$. Now $`h`$ divides $`L`$. The return of the uniform label with $`L U`$ bins gives

```math
\left|hd/P-lL\right|\le 1/U+B/P
```

for some integer $`l`$. Therefore $`\|d/P\|\le 2/U`$. Also $`k\le K^4`$ since $`h>k^{2/5}`$. Apply the slow last coordinate conclusion in Section 2 with $`m=k`$ and (8). The total number of changes in the sum modulo two of these levels' bit words is at most

```math
40\sum_{h/\eta\lt K\le4k} T_K(k)
\le (320\alpha+o(1))k.
```

The sum is over dyadic levels. Partition the first $`h\lfloor k/h\rfloor`$ positions into consecutive blocks of length $`h`$. Some block has at most $`(640\alpha+o(1))h`$ internal changes since $`\lfloor k/h\rfloor\ge k/(2h)`$. The bit words on that block can be described by the initial bit and these change positions. Their log count is $`O(\alpha\log(e/\alpha))h+o(h)`$. The same conclusion holds if this group of levels is empty.

Adding (9) proves the claimed bound for the sum of all levels. In particular the choice of a good block at the higher levels is compatible with the counts at the lower levels.

## 7. One outer assignment for all levels

Use independent fair bits $`\xi(W)`$ for the full tuples. Create a finite family of bad events, retaining only distinct tests. The integer progressions may be infinite in number, but the lengths, alphabets and prescribed bit strings are finite for fixed $`J`$. Each test prescribes values on $`r`$ distinct outer variables, so has probability $`2^{-r}`$.

- If $`h\le k^{2/5}`$ and there are more than $`k^{15/16}`$ distinct labels, forbid a constant final color on the entire word for the chosen perturbation. Take each possible constant. Ignore inconsistent prescriptions. Here $`r>k^{15/16}`$. Through any one specified tuple the log count at length $`k`$ is $`O(k^{9/10}\log k)`$ by the anchored count in Section 3 and the active key count (6), allowing both possible constant tails.
- If $`k^{2/5}<h\le k`$, for each full label word use all the disjoint length-$`h`$ blocks of Section 6. On each, forbid constant final color for each member of the common perturbation family there. Here $`r=h`$. Through a specified tuple, for each $`k,h`$ the log count is at most $`\varepsilon h+o(h)`$ when $`h<k`$ and $`(\varepsilon+C_1\eta)h+o(h)`$ when $`h=k`$. This follows from Section 3 since the block lies in a word through that tuple, and choosing the block and constant costs only $`O(\log k)`$.

Take $`\varepsilon<1/32`$ and choose $`\eta`$ with $`C_1\eta<1/32`$, then choose $`c`$ for Section 6. Assign an event with $`r`$ variables weight $`z_E=\exp(-r/4)`$. Through a fixed variable the sum of weights is $`o(1)`$ as $`j_0\to\infty`$, uniformly in the final level. For example the second family contributes at most $`\sum_{k\ge K_{j_0}} k\exp(-k^{2/5}/8)`$ for large enough $`j_0`$, even summing over all integer lengths.

Join events sharing any variable. The sum of neighboring weights for an event on $`r`$ variables is at most $`r/16`$ for sufficiently large $`j_0`$. Since each weight is then below one half,

```math
z_E\prod_{F\sim E}(1-z_F)\ge e^{-r/4-r/8}\ge 2^{-r}.
```

The finite asymmetric Lovász local lemma now gives positive probability of avoiding every event. See [the finite version, Lemma 4.1 of the September paper](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026). Its independence condition holds by disjointness of the underlying variables from the union of the nonneighbors' variable sets.

The short-gap cases with at most $`k^{15/16}`$ labels were already covered by Section 5. In the long-gap case at least one of the tested blocks has its actual perturbation word in the prescribed family. We conclude that all required words (3) are nonconstant.

## 8. Passing to one coloring

For each $`J`$ we have a coloring avoiding monochromatic progressions of length $`2K_i`$ whenever $`j_0\le i\le J`$ and $`A_i\le d<A_{i+1}`$. The constant $`c`$ and the starting level are independent of $`J`$. As $`J`$ increases take a subsequence converging pointwise on the integers. Each forbidden progression is a finite set with a fixed step, so its prohibition survives in the limit. In its band we have $`\log d\ge cK_i\log K_i`$ and $`\log\log d=O(\log K_i)`$ by the upper endpoint. This gives the claimed bound for the single limiting coloring.

**Stability under sparse changes.** In fact in every progression of length $`2K_i`$ in the same band one can guarantee more than $`\lfloor K_i^{9/10}\rfloor`$ terms of each color. To check this, allow an arbitrary error word of at most $`\lfloor k^{9/10}\rfloor`$ ones to be added modulo two on the selected length-$`k`$ subprogression before testing constancy. For both short-gap arguments the number of prescriptions gains at most a factor $`\exp(O(k^{9/10}\log k))`$, absorbed by the same strict exponent inequalities. In the long-gap argument add the error word to the contribution of levels $`K>h/\eta`$, including when there are none. This adds at most $`2k^{9/10}=o(k)`$ changes to the whole word before selecting a block. The count in Section 6 is unchanged to first order. Thus the same argument prevents a constant word after any such errors. If either color appeared at most the error budget in the longer progression, changing that color on the selected subprogression would contradict the guarantee.
