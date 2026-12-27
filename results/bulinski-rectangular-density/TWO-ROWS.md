# Two rows with the starts near the left edge

OpenAI Codex and Cinna Davis

We give a partial answer to [Bulinski's Question 7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=29) with no condition on the positions or row minima of the summands. The restriction here is on the starting set. We use the distribution of final sums reached from each start.

Use $`[m]=\{0,\ldots,m-1\}`$ and the convention that row $`0`$ is the bottom row. Write $`S_i`$ for the set of columns occupied by a set $`S`$ in row $`i`$. Fix a box $`[n]\times[2]`$. For any set of lattice points in the nonnegative quadrant put

```math
 \sigma(S)=\min_{1\le m\le n,\ j=1,2}
 \frac{|S\cap([m]\times[j])|}{mj}.
```

All sums are ordinary sums without wrapping. For positive integers $`r\lt k`$ let

```math
 q=\frac rk,\quad p=\frac{k-r}{r},\quad
 t=\frac12\,8^{-1/p},\qquad v=\frac t2\min(q,1-q).
```

**Theorem.** Suppose each row of $`A`$ has $`\ell\ge1`$ points, $`2\ell\le vn`$, every column in $`A_1`$ is less than $`vn`$, and

```math
 |A_0\cap[m]|\ge m/2\quad (1\le m\le2\ell).
 \tag{1}
```

Then for every $`B\subseteq[n]\times[2]`$ containing the origin,

```math
 \sigma(A+rB)\ge\sigma(A)^{1-q}\sigma(kB)^q.
 \tag{2}
```

For example one can take the even columns from $`0`$ to $`2\ell-2`$ in row zero and any $`\ell`$ columns below $`vn`$ in row one. The two rows can be separated by a gap of order $`n`$ for fixed $`r,k`$. We make no claim that the width fraction $`v`$ is best possible.

## 1. A density estimate for the starts

Write $`\alpha=\ell/n`$, $`\beta=\sigma(kB)`$, $`\eta=\alpha^{1-q}\beta^q`$, and $`C=A+rB`$. We have $`\sigma(A)=\alpha`$. In fact, up to width $`2\ell`$ use (1). After that, the bottom row alone contributes $`\ell`$ points, enough for both density tests up to width $`n/2`$. Beyond $`n/2`$ all $`2\ell`$ points are present and equality occurs at full width.

A lower set in the box consists of prefixes of lengths $`x,y`$ in the bottom and top rows with $`0\le y\le x\le n`$. On each such nonempty set $`D`$,

```math
 |A\cap D|\ge\frac{\alpha}{1+v}|D|.                         \tag{3}
```

For $`x\le 2\ell`$ this follows from (1) and $`\alpha\le v/2\le1/4`$. For $`x\gt 2\ell`$ we have all bottom points. If $`y\ge vn`$ all top points are present too. Otherwise $`|D|\le n(1+v)`$, which gives (3).

When $`\beta\le\alpha`$, (2) follows from $`A\subseteq C`$. For the rest let $`w=\beta/\alpha\gt1`$. If $`w\le1/v`$, use part 3 of [the path-cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7eaf5bd35e83475dad33c34bd60a7e4a5e2ad76d/research/bulinski-rectangular-density/LAYERS.md) with the minima of the two densities on lower sets. Both minima are at least $`\alpha/(1+v)`$ by (3) and $`A\subseteq C`$, and $`(1+1/w)/(1+v)\ge1`$.

Here is the cut calculation for clarity. In a test rectangle $`Q`$ of area $`V`$ let $`P=A\cap Q`$ and $`Z=Q\setminus C`$. For any $`X\subseteq P`$ let $`U`$ be its upper closure in $`Q`$ and $`D=Q\setminus U`$. In $`U`$ the translates of $`kB`$ from $`X`$ cover at least $`\beta|U|`$ points. Partition $`U`$ along columns, using the minimal points as the lower left corners of the strips. The starts in $`D`$ lie outside $`X`$. Therefore

```math
 \begin{aligned}
 w |P\setminus X|+|(X+kB)\cap Z|
 &\ge \beta V-|C\cap Q|+
       w|A\cap D|+|C\cap D|-\beta |D|
 \\ &\ge \beta V-|C\cap Q|.
 \end{aligned}
```

Equation (1) of the cited path argument counts new points on paths from $`P`$ to $`Z`$. All such paths stay in $`Q`$, so it gives

```math
 |C\cap Q|-\alpha V\ge
 \frac{w^q-1}{w-w^q}(\beta V-|C\cap Q|),
```

which rearranges to the desired bound.

## 2. The range of large ratios

Suppose $`w\gt1/v`$. Put $`z=w^q=\eta/\alpha`$ and $`a=\min(1,p)`$. Then

```math
 \eta\le\alpha^{1-q}\le(v/2)^{1-q}\le1/8.                     \tag{4}
```

Indeed $`v/2\le 8^{-1-1/p}`$ and $`1-q=p/(1+p)`$.

Fix a width $`m`$ and write $`u=m/n`$. Suppose one row $`A_i`$ lies entirely in columns below $`bn`$ for some $`b\lt u`$. Let $`s`$ count the elements in $`[m]`$ of $`A_i+rB_0`$ and put $`c=s/(\eta n)`$. We claim

```math
 u-b\ \le\ \frac{c^{1+p}+p z^{-a} c^{1+p-a}}{1+p}.          \tag{5}
```

Each of the $`\ell`$ starts $`x`$ has at least $`\beta(m-x)\ge\beta n(u-b)`$ ends in $`(x+kB_0)\cap[m]`$ by the bottom prefix test. Apply [the endpoint count inequality (2)](ENDPOINT-COUNTS.md) in one dimension with increments $`B_0`$, discarding positions outside $`[m]`$. In its integral $`N`$ is $`\ell`$ on an interval of length at least $`\beta n(u-b)`$. Divide by $`(\eta n)^{1+p}=\ell^p\beta n`$ to get (5).

For $`u\ge t`$ we show that each row supplies at least $`\eta m`$ points using only horizontal increments. We can take $`b=v`$ in (5). We need the inequality

```math
 v\le u\,\frac{p}{1+p}(1-z^{-a}).                           \tag{6}
```

If $`p\le1`$, then $`z^{-a}\le v^{p/(1+p)}\le 8^{-1/(1+p)}\le1/2`$. If $`p\ge1`$, then $`z^{-a}\le v^{1/(1+p)}`$. For $`0\le x\le1/2`$, concavity of $`1-v^x`$ gives $`1-v^x\ge2x(1-\sqrt v)\ge x`$, since $`v\le1/4`$. Take $`x=1/(1+p)\ge1/(2p)`$. These two bounds yield (6) by the definition of $`v`$. If $`c\lt u`$, the right side of (5) is strictly less than $`u(1+p z^{-a})/(1+p)`$ because $`1+p-a\ge1`$. This contradicts (6).

For $`u\lt t`$ the bottom row alone will supply at least $`2\eta m`$ points. If $`m\le2\ell`$ this follows from (1) and (4). For $`m\gt2\ell`$ the $`\ell`$ bottom starts suffice if $`2zu\le1`$. Otherwise $`z^{-1}\lt2u`$ and $`2\alpha\lt4\eta u\le u/2`$. Take $`b=2\alpha`$ in (5) on the bottom row, as all bottom starts lie in $`[2\ell]`$. If $`c\lt 2u`$ then (5) gives

```math
 u/2\lt u-2\alpha\lt (2u)^{1+p}
 \le 2u(2t)^p=u/4,
```

a contradiction. This proves (2) in the remaining range.

## 3. Why the additive structure matters

Here is a family with the same obstruction as in [the earlier analysis of endpoint budgets](https://github.com/1337isnot1337/solved-conjectures/blob/52e8a17595c1afc35c834da4381d1a0b20d197d9/research/bulinski-rectangular-density/IMBALANCE.md#5-why-the-weight-argument-alone-cannot-finish-question-73), but with sparse increments. Let $`k=2,r=1`$, so $`v=1/64`$. Take $`M\ge4096`$, $`n=2M^2+1`$, $`\ell=9`$ and let $`j`$ be the smallest odd integer at least $`n/128`$. Set

```math
 \begin{aligned}
 A_0&=\{2i:0\le i\le8\}, & A_1&=j+A_0,
 \\ B_0&=\{2i:0\le i\lt M\}\cup\{2Mi:0\le i\le M\},
 &B_1&=\{1+2Mi:0\le i\lt M\}.
 \end{aligned}
```

The starts meet (1) and $`j+16\lt n/64`$. In the box both $`2B`$ and $`A+2B`$ consist of every even column on the bottom and every odd column on top. This follows by division with remainder by $`M`$ and parity. Thus $`\beta=1/2`$, while the two separate prefix minima are $`1/2`$ and zero. Also $`\sigma(B)\le3M/(2n)\lt\eta`$, so containment of $`B`$ alone is insufficient.

The earlier path criterion using the two lower-set minima fails as well. For $`A`$ use the lower set of widths $`n,j`$, which contains just the nine bottom points. For $`C`$ use the full box and the trivial upper bound $`|C\cap([n]\times[2])|\le9(2|B_0|+|B_1|)=45M`$. The sum of the two minima divided by $`\alpha`$ and $`\beta`$ respectively is at most

```math
 \frac{n}{n+j}+\frac{45M}{n}
 \le\frac{128}{129}+\frac{45}{2M}\lt1.
```

Finally set $`c=\sqrt{1+1/n}`$ and $`e=\sqrt{1-1/n}`$. Give each start weight $`c`$ or $`e`$ on the bottom or top, respectively, and each end the reciprocal of its row's weight. Every incident start and end have weight product at least one. The row sums at the start are $`\alpha n c,\alpha n e`$ and those at the end are $`\beta n c,\beta n e`$. So the abstract endpoint budgets allow $`c+e\lt2`$. Estimate (5) constrains the intermediate positions using addition itself.

The proof leaves open the inequality for arbitrary starting sets in [Question 7.3](https://github.com/1337isnot1337/solved-conjectures/issues/1411).
