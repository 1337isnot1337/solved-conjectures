# An infinite sequence with quadratic terms

[Overview](README.md) · [The corresponding finite lower bound](lower.md)

**Theorem.** There is an absolute $`c>0`$ with the following property. Any finite strictly increasing list of positive integers with distinct nonempty consecutive sums extends to an infinite list with the same properties and

```math
a_n=c n^2+O(n^{3/2}).
```

The implied constant can depend on the prefix. The partial sums are thus an infinite Sidon sequence having strictly increasing gaps, with cubic growth of the marks. This is an existence result with free choices. It does not concern the rule of taking the smallest available term.

## 1. Planned marks

Take independent uniform random variables $`U_0,U_1,\ldots`$ on $`[0,1]`$ and put, for $`x\ge0`$,

```math
\phi(v)=\max(1-v^2,0)^2,\qquad
F(x)=100x^3+x^2\sum_{b\ge 0}U_b\phi(\sqrt x-b).
```

Write $`F_i=F(i)`$ and $`d_i=F_i-F_{i-1}`$. Uniformly in the random variables,

```math
\begin{aligned}
100i^3\le F_i&\le 100i^3+2i^2,
\\ 90i^2\le d_i&\le310i^2,\qquad d_i=300i^2+O(i^{3/2}),
\\ 500i\le d_{i+1}-d_i&\le700i\qquad(i\ge1).
\end{aligned}
```

Indeed, the first two crude bounds use only the sizes of the perturbations, and the derivative of the perturbation is $`O(x^{3/2})`$ on $`x\ge1`$. The second derivative of a summand without its random coefficient is

```math
2\phi(v)+\tfrac74\sqrt x\,\phi'(v)+\tfrac14 x\phi''(v),\qquad v=\sqrt x-b.
```

Its absolute value is at most $`11x`$ for $`x\ge1`$, using the bounds 1, 4 and 8 for the three functions. At most two terms are active, with continuous first derivatives across support boundaries. Integrating against the unit triangular kernel centered at $`i`$ proves the last estimate for $`i\ge2`$. At 1 use the size bound directly.

Call $`(i,j,k,m)`$ a hit if

```math
0\le i\lt j\le k\lt m,\qquad
|F_j+F_k-F_i-F_m|\le 8m. \tag{1}
```

We will prove that almost surely the number of hits ending at $`m`$ is at most $`C m`$ for all sufficiently large $`m`$, with an absolute $`C`$. Then $`O(m)`$ integer choices around a suitable multiple of $`F_m`$ will suffice to avoid **every** exact collision with earlier marks. The eventual threshold for $`m`$ need not be effective.

## 2. Deterministic estimates

Write $`a=j-i`$, $`b=m-k`$. For any hit and all sufficiently large $`m`$,

```math
k\ge m/2,\quad j\gg m^{2/3},\quad
a j^2\asymp b m^2. \tag{2}
```

Indeed $`2F_k\ge F_m-8m`$ gives the first inequality. The sum of $`a`$ consecutive gaps ending at $`j`$ lies between $`30aj^2`$ and $`310aj^2`$, by summing squares. The other sum has order $`bm^2`$, which absorbs the error and gives the remaining claims.

**Short first interval.** Take $`K=10^5`$. There are $`O(m)`$ hits with $`a\le K\sqrt m`$. In fact $`b\ll a`$, and for each choice of $`a,b`$ the first sum increases with $`j`$ in steps at least $`250aj`$, by the second-difference estimate. As $`aj\gg m\sqrt{ab}\gg m`$ in a hit, only $`O(1)`$ choices of $`j`$ are possible. This also covers adjacent intervals.

**Two short ranges of positions.** Suppose $`j,k`$ are restricted to arbitrary specified intervals of $`O(\sqrt m)`$ consecutive indices each. The number of hits is

```math
O(m^{23/24}). \tag{3}
```

The implied constant may depend on the two interval-length constants. For $`i\le m^{2/3}`$, fix $`j`$. Since $`F_i=O(m^2)`$ and $`k\ge m/2`$, only $`O(1)`$ values of $`k`$ are possible. For each such value there are $`O(m^{1/3})`$ choices of $`i`$, because the increase of $`F`$ over any $`u`$ consecutive steps is at least $`30u^3`$. This contributes $`O(m^{5/6})`$.

For $`i>m^{2/3}`$, fix $`j`$ and sort the solutions by $`k`$. The indices $`k`$ and $`i`$ both increase strictly since their gaps exceed $`16m`$ for large $`m`$. The range of $`k`$ has length $`O(\sqrt m)`$ and that of $`i`$ has length $`O(m^{5/6})`$, since the variation in $`F_k`$ is $`O(m^{5/2})`$. Set $`R=\lceil m^{1/24}\rceil`$. Except for the last solution for each $`j`$ and $`O(m/R)`$ exceptions summed over $`j`$, the next solution advances $`k,i`$ by positive steps $`p\le R`$, $`q\le m^{1/3}R`$, respectively. This follows by summing the step lengths. Then

```math
|(F_{k+p}-F_k)-(F_{i+q}-F_i)|\le16m.
```

For fixed $`k,p,q`$, this gives $`O(1+m^{1/3}/q)`$ possibilities for $`i`$ by the second-difference bound. The original equation then determines $`j`$ uniquely by (2) and its gap bound. Thus the nonexceptional solutions number at most

```math
O\!\left(\sqrt m\,R\,m^{1/3}(R+\log m)\right)=O(m^{11/12}).
```

Adding the exceptions proves (3).

**A fixed first position.** For fixed $`i,m`$ there are $`O(m^{2/3})`$ hits. In order of increasing $`j`$, the values of $`k`$ strictly decrease by (2) and the gap bounds. Apart from $`O(m^{2/3})`$ exceptions, consecutive pairs advance $`j`$ and decrease $`k`$ by positive steps $`p,q\le m^{1/3}`$. For fixed $`p,q`$,

```math
(F_{j+p}-F_j)-(F_k-F_{k-q})
```

must lie in $`[-16m,16m]`$. Along the ordered pairs this difference increases in steps of order at least $`m`$, since $`k\ge m/2`$ and $`q\le m^{1/3}`$. This gives $`O(1)`$ possibilities per pair of step lengths.

## 3. Long intervals

Now keep only $`a>K\sqrt m`$. Call $`j`$ large when $`j\ge m/4`$, and small otherwise. In the large case,

```math
310bm^2\ge 30aj^2-8m
```

gives $`b>10\sqrt m`$ for large $`m`$. Thus each of $`j`$ and $`k`$ is separated from **both** negative positions $`i,m`$ by more than $`4\sqrt m`$. In the small case $`k`$ is far from $`i`$, but could be close to $`m`$.

Here is the probability estimate used twice below. At position $`v`$ the variable with index nearest $`\sqrt v`$ has coefficient at least $`9v^2/16`$. No two positions at distance greater than $`4\sqrt m`$ in $`[0,m]`$ share an active variable. When $`v`$ is a positive position separated from the negative ones, any further contribution by this variable to (1) has the same sign. Conditioning on every other variable, the probability of (1) is at most $`C_1 m/v^2`$, since an affine function with slope at least $`9v^2/16`$ must land in an interval of length $`16m`$.

For ordered lists of candidates, call a permitted position fresh if it lies more than $`4\sqrt m`$ from $`m`$ and all positions in earlier candidates. If each candidate has such a position, the probability that all are hits is at most the product of the individual bounds. For a fixed list, choose one such position per candidate deterministically. Integrate its variable in the **last** candidate first. That variable is absent from all earlier events. Iterate backwards. The same argument works conditionally provided the variables used for these integrations have not been fixed.

### 3.1. When the last interval starts in a short range

For each specified interval $`J`$ of at most $`\lceil 10\sqrt m\rceil`$ indices, consider long hits with $`k\in J`$ and small $`j`$. We show that, except with summably small probability, their number in **every** such interval is at most $`m^{47/48}`$.

Condition on all variables active at positions at least $`m/2`$ up to $`m`$. This determines $`F_k,F_m`$ for the relevant positions but fixes no variable active at $`i,j\lt m/4`$ for large $`m`$. For each dyadic band $`r\le j\lt2r`$, $`r\gg m^{2/3}`$, a necessary test is

```math
|100j^3-100i^3+F_k-F_m|\le 8m+16r^2.
```

For fixed $`i,k`$ only $`O(1)`$ indices $`j`$ pass in the band, by spacing of the cubes. Hence there are $`O(\sqrt m\,r)`$ conditional candidates there. Only $`j`$ is permitted as a fresh position. It is separated from $`i`$ by the long-interval restriction. The sum of the probability bounds over all candidates is at most

```math
\sum_r O(\sqrt m\,r)\frac{C_1 m}{r^2}=O(m^{5/6}),
```

by the dyadic lower cutoff. Put $`h=\lceil20\log m\rceil`$. Conditionally the expected number of ordered lists of $`h`$ hits with a fresh $`j`$ at each step is at most $`(C_2 m^{5/6})^h`$ by the backwards integration.

At any step, hits lacking a fresh $`j`$ have $`j`$ in a union of $`O(h)`$ intervals of length $`O(\sqrt m)`$. Since $`k\in J`$, (3) bounds these hits by $`O(h m^{23/24})=o(m^{47/48})`$. Thus more than $`m^{47/48}`$ hits would give at least $`(m^{47/48}/2)^h`$ ordered lists. Markov's inequality bounds the probability by $`2^{-h}`$ for large $`m`$, uniformly in the conditioning. There are at most $`(m+1)^2`$ possible intervals, giving the promised summable bound.

### 3.2. All last intervals together

Without conditioning, a hit must have

```math
|100j^3+100k^3-100i^3-100m^3|\le8m+8m^2.
```

There are $`O(m^2)`$ candidates, since specifying $`i,j`$ leaves only $`O(1)`$ choices of $`k\ge m/2`$. Retain all deterministic restrictions above. Permit either $`j`$ or $`k`$ as a fresh position for large $`j`$, and only $`k`$ for small $`j`$. Any fresh position is now at least $`m/4`$ and separated from both negative positions. The expected number of ordered lists of $`h`$ hits with a fresh position at each step is at most $`(C_3m)^h`$.

On the event that the short-range bounds of Section 3.1 hold, hits lacking a fresh position at any step number at most

```math
O(h^2 m^{23/24}+h m^{47/48})=o(m).
```

Indeed for large $`j`$ both $`j,k`$ are blocked by the $`O(h)`$ short ranges, so use (3). For small $`j`$ only $`k`$ needs to be blocked, so use Section 3.1. If there are more than $`(2C_3+1)m`$ long hits and the short-range bounds hold, we can therefore form at least $`(2C_3m)^h`$ ordered lists. Markov's inequality with the **unconditional** expectation bounds the probability of this joint event by $`2^{-h}`$.

Both failure probabilities are summable over $`m`$. Almost surely only finitely many failures occur, by the first Borel–Cantelli lemma. Together with the short first intervals, this proves the desired $`Cm`$ bound.

## 4. Integer choices

Fix such a realization and an integer $`A>C+2`$. Translate the marks of a prescribed finite prefix so that its last mark is $`B_t=A\lfloor F_t\rfloor`$, for a sufficiently large starting index $`t`$. Use just this mark for an empty prefix. Take $`t`$ larger than the old span and beyond the last exceptional index above. Append, successively,

```math
B_m=A\lfloor F_m\rfloor+u_m,\qquad
u_m\in\{0,\ldots,Am-1\},\qquad m>t.
```

The gap and second-difference bounds ensure that every choice gives strictly increasing positive new gaps larger than the old span. In fact $`|B_m/A-F_m|\le m`$ for new marks, and the error for any old mark measured from $`F_t`$ is at most $`1+t/A`$.

Any first collision involving the last mark, after canceling overlap, has

```math
B_j+B_k=B_i+B_m,\qquad t\lt j\le k\lt m,
```

where $`B_i`$ may also denote an old mark. A wholly old interval cannot equal a sum involving the newest gap. Replacing any old index by $`t`$ yields a hit (1), by the error bounds. Each hit with its first mark specified rules out at most one offset. If there are $`s`$ old marks, there are at most

```math
Cm+O(s m^{2/3})
```

forbidden choices, using the fixed-first-position estimate for the multiplicity of old marks. Increasing $`t`$ in terms of $`s`$ makes this less than $`Am`$ for every $`m>t`$. We can continue forever. Every pair of intervals occurs at a finite stage.

Finally $`B_m-B_{m-1}=300A m^2+O_A(m^{3/2})`$. Reindexing by a fixed shift to follow the prescribed prefix proves the theorem with $`c=300A`$.
