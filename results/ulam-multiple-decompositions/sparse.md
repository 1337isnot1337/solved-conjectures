# Deletion estimates below the critical range

Use the [main proof's notation](README.md), with $`k\ge r\ge4`$. Here we bound the total number of steps starting with $`m\lt m_*/L^2`$. Write $`m=n^{r-z}`$ and
```math
 \alpha=\frac{r(r-1)(k-1)}{rk-1}\ge \frac{r(r-1)}{r+1}
 =r-2+\frac{2}{r+1}.
```
At each step the size of any unavoidable pattern at the current count m is a lower bound on the number of edges we can delete. Bounds on the cost m divided by the deletion size apply up to a factor of two in each dyadic interval, which can be split further at the finitely many thresholds below. In particular any uniform fixed power saving on $`n^\alpha`$ suffices over all $`O(\log n)`$ intervals.

## The range above n to the power r−1

For $`n^{r-1}\le m\lt m_*/L^2`$ the [dense unavoidable hypergraph theorem](https://github.com/1337isnot1337/solved-conjectures/tree/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs) gives a deletion of at least a constant times
```math
 \min\{n^{2-rz/(r-1)},m^{1/r}\}.
```
The cost corresponding to the first term is at most $`n^{r-2+1/(r-1)}`$, a fixed power saving since $`r\ge4`$. For the second term, summing the geometric series of costs gives
```math
 O\left((m_*/L^2)^{1-1/r}\right)
 =O\left(\frac{m_*}{t_* L}\right).
```

## The lower ranges

For $`r=4`$ use [Bucić, Draganić, Sudakov and Tran, Theorem 1.1(ii)](https://arxiv.org/pdf/2011.12944v2#page=2). For $`n^2\le m\le n^3`$ it gives a deletion of order at least
```math
 \min\{(m/n^2)^{3/4},(m/n)^{1/3}\}.
```
The two costs are at most $`n^{9/4}`$ and $`n^{7/3}`$, both below $`n^{12/5}`$ by a fixed power. From $`n^2`$ down we can delete single edges.

Suppose $`r\ge5`$. For $`1\le z\le1+1/r`$ we prove below that an unavoidable pattern has size
```math
 \gg n^{(r-2)(2-z)/(r-1)}.
 \tag{1}
```
The cost is at most $`n^{r-2+1/(r-1)}`$, as before. For $`z\ge1+1/r`$ use the sunflower with kernel size $`\lfloor(r-1)/2\rfloor`$. By [Bradač, Bucić and Sudakov, Theorem 1](https://arxiv.org/pdf/2110.11319v2#page=2) and the one-edge bound, there is such a common pattern with at least a constant times
```math
 n^{1-z/u},\qquad u=\lceil r/2\rceil ,
```
edges. The exponent of the cost is at most
```math
 r-1-(1+1/r)(1-1/u)
 \le r-2+1/r+2/r^2
 \lt r-2+2/(r+1)
```
for $`r\ge5`$. This suffices.

## A tree for the strip immediately below the dense range

We give the proof of (1), extending the [conditional point probability construction](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/embedding.md). Put
```math
 R=r-1,\quad b=(2-z)/R,\quad
 C=1/b-(R-1),\quad T=z/b=R+2(C-1).
```
Thus $`1\le C\le2`$ and $`R\ge4`$. Use the branching exponents
```math
 b_1=b_r=0,\qquad b_2=\cdots=b_R=b .
```
The tree, class selection, trimming of prefixes and pruning are exactly as in that construction. The corrected supermodular function F there now has $`F(V)=z\log n+O(1)`$, using the actual edge count without truncating z. Normalize it by $`W=TF/F(V)`$. Each increment of the original log density ratio is bounded above by the corresponding W increment times $`b\log n`$, up to an additive constant. We need an ordering with
```math
 W(x_j\mid S_i)+\#\{p:i\lt p\le j,\ 2\le p\le R\}\le 1/b=R-1+C
 \tag{2}
```
whenever the displayed count is positive. The sets $`S_i`$ are the prefixes of the order. For a zero count the original probability bound is trivial. Thus (2) gives exactly the conditional probability bound needed for the tree with the stated exponents. The number of edges after pruning has order $`n^{(R-1)b}`$.

### Large singleton

If some singleton has weight at least C, choose each next position to maximize its increment. As in the [dense ordering lemma](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/ordering.md), the increment for $`x_j`$ over $`S_i`$ is at most $`(T-W(S_i))/(j-i)`$. For i zero and $`2\le j\le R`$, use $`j(R+C-j)\ge T`$, by checking both endpoints of the concave quadratic. This also gives the bound for i zero and j equal to r since the interval count is the same as at R. For $`i\ge1,\ j\le R`$, use
```math
 d(R-1+C-d)\ge T-C=R-2+C\qquad(1\le d=j-i\le R-1),
```
again by the endpoints. For j equal to r and $`1\le i\le R-1`$ the numerator is unchanged and the denominator larger than at j equal to R. This proves (2).

### Small singletons

Otherwise all singletons have weight below C, which handles i zero. Call x exceptional if $`W(V\setminus\{x\})\lt C`$. The increments of all other positions are at most $`T-C=R-2+C`$. If two positions are exceptional put them last. Every required increment is then at most C because its defining enlarged set omits one of them.

When there is no exceptional position, choose the first position with at least two remaining positions of increment at most C over it. The directed-arc argument of the dense ordering lemma applies with threshold C, since $`RC\ge T`$. With a unique exceptional x, choose z different from x minimizing $`W(z\mid\{x\})`$. Its value is at most $`T/R\le C`$ by the sum of increments over x. Put z first and x second. The increment of x is at most $`2C\le R-2+C`$, and the other positions have increment below C over z, since the pair omits x.

At step p, starting at two, select a position y maximizing the score
```math
 \max_{1\le l\lt p}\{W(y\mid S_l)-(l-1)-C\}
```
if any score is positive. Otherwise choose arbitrarily. The prescribed second choice above is permissible.

A violation for $`1\le i\lt j\le R`$ requires $`d=j-i\ge2`$ by the increment bound after the first step. Put $`c=R-j`$. At each step i+1 through j, position $`x_j`$ would have score greater than c, so every selected increment would exceed $`C+c`$, with the last greater than $`C+c+i-1`$. Their sum exceeds
```math
 d(C+c)+i-1=R-1+(d-1)c+d(C-1).
```
If $`c\ge1`$ this is at least T. If c is zero the bound needs one additional unit. As in the dense lemma, for i equal to one a position of initial increment at most C must have been taken with positive score, hence with increment greater than $`C+1`$. For i at least two either a positive score was present at step two, giving a preceding increment greater than C, or the first of the d increments exceeds $`C+1`$ because its score comes from a prefix of length at least two. This again exceeds the total T. Finally, a violation for $`j=r`$ with $`1\le i\le R-1`$ would force a positive score at step R and hence a violation for $`j=R`$. This proves (2) and the strip estimate.
