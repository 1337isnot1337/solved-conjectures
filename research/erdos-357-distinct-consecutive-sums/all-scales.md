# An infinite convex Sidon sequence below the cubic scale

[Overview](README.md) · [Finite lower bound](lower.md) · [Geometric estimates used below](windows.md) · [Issue 1349](https://github.com/1337isnot1337/solved-conjectures/issues/1349)

**Theorem.** There is a strictly increasing infinite sequence of positive integers with all nonempty consecutive sums distinct and

```math
a_n\ll \frac{n^2\log\log n}{\log n}.
```

This holds at **every** sufficiently large index. Any fixed valid finite beginning can be prescribed, allowing the implied constant to depend on it.

The partial sums are Sidon marks with strictly increasing gaps. In the construction we start at an arbitrary first mark and take successive gaps. Distinct positive differences of marks are equivalent to distinct consecutive sums. The terms are chosen freely. The [least-choice problem](greedy.md) and the density and reciprocal-sum questions remain open.

## 1. Why the finite construction needs extra work

We will build the marks in geometrically growing blocks. A new mark can collide with three already fixed marks, making a particular choice unusable. Moreover, two possible marks can have many of the **same** forbidden partners, which can prevent the application of a matching theorem. Two mechanisms address these difficulties.

- Each block has a residue. The last few blocks have residues that exclude a collision with just one new mark. Earlier blocks have few enough marks for a counting estimate.
- We randomly thin the lists before each matching. This ensures that **every** successful choice gives a difference set with little overlap with any of its nonzero translates. We will use this property at the next step.

The [window estimates](windows.md) are part of the proof. They only involve the centers of the lists, before thinning.

## 2. Scales, residues and lists

Use natural logarithms. Fix $`R=10^4`$. Block $`b`$ has $`s=R^b`$ positions, starting at an arbitrarily large block $`b_0`$. Define

```math
\begin{aligned}
B_b&=\lceil 10\log b\rceil,\qquad
P_b=2^{\lceil\log_2(100B_b)\rceil},\qquad Q_b=3P_b,
\\ L_s&=\left\lceil\frac{A s}{\log s}\right\rceil,\qquad
d_s=Q_b L_s .
\end{aligned}
```

Here $`A\ge1`$ is a sufficiently large absolute constant to be fixed later. Thus $`Q_b\asymp\log\log s`$. Constants in the estimates leading to the choice of $`A`$ are uniform for fixed $`A\ge1`$ once $`b_0`$ is large enough. In particular if $`p=s/R`$ is the previous scale then $`R/2\le d_s/d_p\le4R`$.

Use the unique residue $`0\le\rho_b\lt Q_b`$ with

```math
\rho_b\equiv b-2\lfloor b/2\rfloor\pmod 3,\qquad
\rho_b\equiv (-1)^b\lfloor b/2\rfloor\pmod{P_b}.
```

In the first congruence the right side is the parity bit, either zero or one. A useful property is that the difference between this block and its predecessor cannot equal a difference of two marks in blocks indexed from $`b-B_b`$ through $`b-1`$. Indeed, modulo 3 the ordered pair of parities would have to be exactly the ordered pair for $`b,b-1`$. Modulo $`P_{b-B_b}`$, which divides all the relevant moduli, the absolute sums of the two half-indices would have to agree modulo that power of two. For the newest pair this sum is

```math
\lfloor b/2\rfloor+\lfloor(b-1)/2\rfloor=b-1.
```

For the older pair the sum is strictly smaller, since the member of parity $`b\bmod 2`$ has index at most $`b-2`$ and the other at most $`b-1`$. The deficit is at most $`2B_b+2\lt P_{b-B_b}`$ for large $`b`$. This proves the property, including across a change of modulus.

For the centers within a block use the following independent random perturbations. All variables $`U_{br},V_{br}`$ are independent uniform on $`[0,1]`$. With $`P=\lceil\sqrt s\rceil`$ and $`\phi(v)=\max(1-v^2,0)^2`$ put

```math
\begin{aligned}
G_s(t)&=1000st+100t^2,
\\ F_b(t)&=G_s(t)+P^2\sum_{r=0}^{\lceil s/P\rceil}
\phi(t/P-r)\big(U_{br}+(t/P-r)V_{br}\big).
\end{aligned}
```

Let $`E_{b_0-1}=0`$. Choose $`H_b`$ as the largest multiple of $`Q_b`$ at most $`E_{b-1}-500s d_s`$. Put $`E_b=H_b+\rho_b+d_s G_s(s)`$. At $`1\le t\le s`$ the center and its choices are

```math
Y_{b,t}=H_b+\rho_b+d_s\lfloor F_b(t)\rfloor,\qquad
X_{b,t}=Y_{b,t}+Q_b w,\quad 0\le w\lt L_s,\quad w\in\mathbb Z.
```

The deterministic translations make the random variables in distinct blocks independent. In the estimates we write $`Y_x`$ for a center at a position $`x`$, and omit the block subscript on $`L_s`$ when the scale is clear.

**Spacing check.** The perturbation is bounded by $`4P^2\le16s`$. Its first derivative is $`O(P)`$. The bounds on $`\phi,\phi',\phi''`$ are 1, 4, 8, with the last used off the breakpoints. The second derivative of the perturbation has absolute value at most $`2(2\cdot8+2\cdot4)=48`$. The first derivative is continuous. As $`G_s''=200`$, integration and rounding give internal gaps in $`[900s d_s,1300s d_s]`$ and internal second differences at least $`140 d_s`$, even after choosing offsets. The last mark of the previous block differs from $`E_{b-1}`$ by at most $`18p d_p`$. Consequently the gap into this block is in $`[400s d_s,600s d_s]`$, larger than all preceding gaps. The bounds hold for the centers themselves as well. At a block transition the increase in the gap is at least $`100d_s`$. All marks through block $`b`$ are positive and at most $`2000s^2 d_s`$, by summing a geometric series.

## 3. Estimates for the centers

Use the term *window* for a condition that a signed linear combination of distinct centers is within $`W_s=10^3 R d_s`$ of a specified integer. We need the following facts simultaneously, with failure probability $`O(s^{-10})`$ at scale $`s`$. They are proved in [Window estimates](windows.md). All positions are in the blocks through $`b`$.

1. For two positions and coefficients in $`\{1,-1,2,-2\}`$, every window contains at most $`s^{0.90}`$ ordered pairs.
2. For three positions with coefficients $`\pm1`$, suppose the second and third positions are in earlier blocks and the first is in block $`b`$ in a given interval of at most $`20\lceil\sqrt s\rceil`$ indices. There are at most $`s^{0.98}`$ triples in any window.
3. For three such positions, the first in block $`b`$, suppose that **within block $`b`$** positions of opposite sign are more than $`4\lceil\sqrt s\rceil`$ apart. There are $`O(s)`$ triples in any window. If a specified one of the other positions must be among the first $`T`$ positions of the entire sequence, the bound is $`O(T+s^{0.99})`$.

The estimates are uniform in the window location. They do not require conditioning on the earlier choices of offsets. In particular, we will apply them with window locations depending on the realized centers. If the estimate from the previous block is used, $`W_p\ge 250d_s`$ covers all the rounding and list widths in a collision with earlier blocks.

## 4. Building one more block

Assume that all previously selected marks form a Sidon set $`S`$. For its signed nonzero differences write

```math
\Delta(S)=\{x-y:x,y\in S,\ x\ne y\}.
```

Our additional induction hypothesis, vacuous for the first block, is

```math
\lvert\Delta(S)\cap(\Delta(S)+h)\rvert\le p^{1.95}
\quad\text{for every nonzero integer }h. \tag{1}
```

Take all the lists for the new block. Every equality between two distinct positive differences reduces by cancellation to

```math
X_j+X_k=X_i+X_l,\qquad i\lt j\le k\lt l, \tag{2}
```

where a letter can also denote an old position with its already chosen mark. We use only equalities involving new marks. Because all new marks follow all old ones, $`l`$ is new. The corresponding equation for centers has error at most $`4d_s`$.

### One new position

If $`l`$ alone is new, $`k`$ must be in the immediately preceding block. Indeed, if there were two or more old blocks and $`k`$ were earlier, then $`2X_k`$ would be less than the last mark of block $`b-1`$, by the geometric growth and the spacing check. By the residue property the first index $`i`$ must then belong to a block before $`b-B_b`$. There are

```math
T\le 2s R^{-B_b}=O(s/(\log s)^4)
```

such positions. If none exist this case is empty. Otherwise use estimate 3 at scale $`p`$, for the three old positions in $`X_k+X_j-X_i`$ near the center of $`l`$. The negative position is outside block $`b-1`$. If $`j=k`$ use estimate 1 instead. Each old triple forbids at most one choice at $`l`$. Thus only $`O(T+p^{0.99}+p^{0.90})=o(L)`$ choices have to be removed per list.

### Configurations on the remaining lists

Represent each new position by a star with one edge per remaining choice and private leaves. Each set of choices yielding (2) with at least two distinct new positions is a forbidden configuration. These are matchings of sizes 2 through 4. A repeated middle uses a single choice. Repeated copies of a forbidden set are counted just once.

For $`2\le r\le4`$ write $`\Delta_r`$ for the maximum number of size-$`r`$ configurations through one prescribed choice and $`\Delta_{r,q}`$ for the corresponding maximum through $`q`$ prescribed choices. Before thinning we claim

```math
\Delta_r\le C s L^{r-2},\qquad
\Delta_{r,2}\le C s^{0.90} L^{r-3}\quad(r=3,4),\qquad
\Delta_{4,3}\le C . \tag{3}
```

Here and below constants are independent of the old choices. To check the first estimate, fix one new choice. We show that at most $`O(s)`$ index patterns can occur. Once the indices are given we can choose all but one of the remaining offsets, and the equation then determines the last one.

- With a repeated middle there are at most two other positions in the equation, so estimate 1 suffices.
- For four distinct positions, apply estimate 3 with the prescribed mark moved to the other side. There is at least one new position among the other three. We only need to consider separately a close opposite-sign pair among those **new** positions.
- When all four are new, a close opposite-sign pair implies that one of $`j-i,l-k`$ is $`O(\sqrt s)`$. Both lengths are then $`O(\sqrt s)`$ by the gap bounds. Specifying both lengths fixes the interval containing the prescribed position. The sum over the other interval of fixed length increases by at least $`140d_s`$ per step of its starting point. This gives $`O(s)`$ possibilities.
- If one position is old, it is $`i`$. A close opposite-sign pair among the two unspecified new positions consists of $`l`$ and one middle position. Write $`u`$ for their distance, at most $`4\lceil\sqrt s\rceil`$. The prescribed new mark differs from the old mark by $`O(u s d_s)`$. The old mark is therefore within this distance of the old maximum. For large $`s`$ this reaches only into the immediately preceding block, whose span is of order $`p^2 d_p`$. That block has gaps of order $`p d_p\asymp s d_s`$, so there are $`O(u)`$ old marks to consider. For each such mark the remaining interval of length $`u`$ has $`O(1)`$ possible starts by the second-difference bound. Summing over $`u`$ gives $`O(s)`$. With two old positions no pair of unspecified new positions remains.

For two prescribed choices the remaining positions, at most two, have $`O(s^{0.90})`$ possibilities by estimate 1 or by the spacing of the single remaining new position. With three choices prescribed in a configuration of size four only one new position remains. This proves (3).

### Size-two configurations

For a prescribed choice and a different star the number of forbidden partners at that star is $`O(s^{0.90})`$. For two old positions this is estimate 1 on the old difference. With a repeated middle one old mark must lie in a specified window, which gives the same bound by the spacing estimates in [the companion proof](windows.md). Even summed over *all* stars the repeated-middle partners of a fixed choice number $`O(s^{0.90})`$, by estimate 1 for the other new position and the old position.

We also require the number of common forbidden partners of two distinct choices to be small. We prove a bound of $`s^{0.995}`$ with an additional summable failure probability. By the preceding paragraph it suffices to consider common partners $`z`$ of two integer choices $`x\ne y`$ where both conflicts use two old marks. Then

```math
z\in (x+\Delta(S))\cap(y+\Delta(S)).
```

Condition on the past, including the marks selected there. For each fixed pair of integers $`x,y`$ the displayed set has size at most $`p^{1.95}`$ by (1). Each $`z`$ has $`O(1)`$ candidate new list indices even before the current perturbations are chosen, since the displacement is at most $`18s d_s`$ and the nominal spacing is at least $`1000s d_s`$. For each candidate the probability of membership in the list is $`O(1/s)`$ using the nearest bump's $`U`$ variable. There is no need to condition on $`x,y`$ being actual choices.

Use the [ordered-list estimate](windows.md) with $`h_0=\lceil100\log s\rceil`$ steps, requiring each index to be more than $`4\lceil\sqrt s\rceil`$ from all earlier indices in the list. The sum of the probability bounds is $`O(s^{0.95})`$. On the event of estimate 2, at any step at most $`O(h_0 s^{0.98})`$ successful candidates are blocked. Indeed for $`z=x+a-b`$, with $`a,b`$ old, the center at that new index and the two old centers give a triple in the window at $`x`$. Therefore the probability of more than $`s^{0.99}`$ such partners **and** the window estimates holding is at most $`2^{-h_0}`$ per pair. This bound uses the conditional expectation of the number of lists, without conditioning on the window estimates. A union bound over the $`O(s^8)`$ possible pairs of integers suffices, since all choices are below $`s^4`$ for large $`s`$. This proves the desired common-degree bound after including the repeated-middle partners.

## 5. Thinning the lists

Let $`K=s^{1/1000}`$, $`\theta=K/L`$ and $`D=\lfloor K/4\rfloor`$. Independently retain each remaining choice with probability $`\theta`$. All the estimates in this section are conditional on the old choices and current lists satisfying the preceding bounds.

We record the elementary moment argument used below. If $`Z`$ counts successful patterns, each requiring the retention of a specified set of choices, expand $`Z^{h_0}`$ as a sum over ordered patterns, allowing repeats. Suppose the expected number of patterns after forcing any set of at most $`4h_0`$ choices to survive is at most $`M`$. Then

```math
\mathbb E Z^{h_0}\le M^{h_0},\qquad
\Pr(Z>2M)\le2^{-h_0}.
```

Indeed the conditioning at each step forces only the choices in earlier patterns. If some choices were prescribed from the outset, ignore their retention indicators throughout, increasing the forcing allowance to $`4h_0+4`$.

### Matching hypotheses after thinning

We use [Delcourt and Postle, Theorem 1.16, version 4, p. 7](https://arxiv.org/pdf/2204.08981v4#page=7), with graph edge size 2, configuration size bound 4 and $`\beta=1/4`$. Let $`\alpha>0`$ be its constant. By a binomial lower-tail bound all stars have at least $`2D`$ surviving edges with probability tending to one, as each mean is $`(1-o(1))K`$.

For any one prescribed choice, the contribution to the forced expectation from size-$`r`$ configurations with no further forced choice is bounded by

```math
C s L^{r-2}\theta^{r-1}
=C(s/L)K^{r-1}\le (C/A)K^{r-1}\log s .
```

With a total of $`q\ge 2`$ fixed choices including the prescribed one, there are $`O((1+h_0)^4)`$ ways to specify which forced choices occur. For $`q\lt r`$ the contribution per specification is bounded using (3) by

```math
\Delta_{r,q}\theta^{r-q}
\ll s^{-0.10+o(1)}K^{r-q}.
```

For $`q=r`$ the bound per specification is one. Thus the additional contribution is $`O((1+h_0)^4)`$. The implied constant in the first display is independent of $`A`$. Since $`D\sim K/4`$ and $`\log D\sim(\log s)/1000`$, choose $`A`$ so large that twice the whole forced expectation is at most $`\alpha D^{r-1}\log D`$ for all three sizes and large $`s`$.

Starting instead with two or three prescribed choices and fewer than $`r`$, only the additional-contribution estimate is needed. Twice this bound is less than $`D^{r-q-1/4}`$, with $`q`$ now the number originally prescribed. For any choice and a different star, or any two distinct choices and their common size-two partners, the forced expectation of the number of surviving partners is at most

```math
O(h_0)+O(s^{0.995})\theta=O(1+h_0).
```

Twice this bound is less than $`D^{3/4}`$. These are precisely the two extra hypotheses on size-two configurations in Definitions 1.14 and 1.15 of the cited paper. The private leaves are covered by the star bound. All graph codegrees are at most one, and all leaves have degree at most one. The moment bound and a union bound over polynomially many choices give all the required estimates simultaneously with probability tending to one.

### Preparing the next block

We show that, also with probability tending to one, **any** successful matching of the thinned lists preserves (1) with $`s`$ in place of $`p`$. This step does not use any distributional assertion about the matching supplied by the theorem.

Fix a nonzero integer $`u`$. Count ordered patterns on **four distinct positions** satisfying

```math
X_1-X_2-X_3+X_4=u, \tag{4}
```

with at least one new position. Old marks are fixed. Count every choice of one retained value for each new position in the pattern. There are $`O(s^{2.90})`$ candidate position quadruples, by fixing two positions and using estimate 1 on the other two centers with the error bound $`4d_s`$.

After forcing at most $`4h_0`$ choices, first consider the patterns with $`v\ge1`$ unforced values. For each specification of forced values from this set there are at most $`L^{v-1}`$ assignments to the rest per position quadruple, since the equation determines the last choice. Retention of these distinct choices costs $`\theta^v`$. Their total contribution is at most

```math
O((1+h_0)^4 s^{2.90})\,K^4/L \le s^{1.91}
```

for sufficiently large $`s`$. When every new value in the pattern has been forced, fix one such value. Fixing one more position and applying estimate 1 to the remaining pair gives $`O(s^{1.90})`$ possible position quadruples. Old values are prescribed, and there are at most $`O((1+h_0)^4)`$ specifications of forced values. This also contributes at most $`s^{1.91}`$. The moment argument therefore bounds the count by $`s^{1.93}`$ for all $`u\ne0`$ simultaneously with probability tending to one. Only $`O(s^4)`$ integers can occur.

Choose a thinning with this and the matching properties. Delcourt–Postle supplies a configuration-free matching covering every star center. It extends the old Sidon set, by (2) and the deletion of the single-position conflicts. In the extended Sidon set every signed nonzero difference has a unique representation. Thus the overlap in (1) counts solutions of (4) with the two differences nonzero.

Solutions involving only old marks contribute at most $`p^{1.95}`$. Solutions on four distinct positions involving new marks contribute at most $`s^{1.93}`$. Solutions with a repeated position contribute only $`O(s)`$. Indeed, if two opposite signs cancel, the other two give a prescribed nonzero difference. If two equal signs coincide, fixing that position determines a sum of two marks, which has at most two ordered representations. Hence the total is at most

```math
p^{1.95}+s^{1.93}+O(s)\le s^{1.95}
```

for large $`s`$. This proves the induction step.

## 6. Obtaining an infinite sequence

Generate the independent center perturbations successively. After a successful step take the first satisfactory thinning and first satisfactory matching in fixed finite orders, so all past choices are functions of the variables seen so far. We can generate all center variables even on paths where a step fails.

At a given step the unconditional probability that a window bound fails is $`O(s^{-10})`$. By the common-partner estimate, the probability that past choices succeeded, the window bounds hold, and the extra common-degree bound fails is $`O(s^8\,2^{-h_0})`$. The conditional argument there needs only independence of current perturbations from the past. Thinning and matching then exist deterministically. The sum of the failure bounds over the geometric sequence of scales is less than one for large enough $`b_0`$. There is a realization on which every step succeeds.

The resulting gaps are strictly increasing positive integers and their consecutive sums are all distinct since any two intervals occur together at a finite stage. At a gap ending in block $`b>b_0`$, its sequence index $`n`$ is comparable to $`s`$, because the preceding block alone has $`s/R`$ marks. Thus

```math
a_n\ll s d_s\ll \frac{s^2\log\log s}{\log s}
\ll \frac{n^2\log\log n}{\log n}.
```

To prescribe a valid finite beginning, multiply a sufficiently late tail of the new gaps by an integer exceeding the sum of the prescribed terms. Append those scaled gaps. Reduction modulo the multiplier determines the contribution from the prescribed beginning uniquely whenever it is nonempty, and the sum of an initial part of the appended tail strictly increases with its length. Sums fully within the appended tail are distinct multiples of the multiplier. This proves the assertion for any fixed prefix.
