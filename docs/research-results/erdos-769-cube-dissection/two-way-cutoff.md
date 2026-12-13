# Reaching cube counts from both directions modulo a prime

**Theorem.** Let $d\ge2$ and let $p=d+1$ be prime. Write $c(d)$ for the first integer from which every count occurs in a dissection of the unit $d$-cube into smaller homothetic cubes. Then

```math
 c(d) \lt \frac{39}{40}\, d^{d+1}.
```

[Erdős, 1974, `II, p. 199](https://users.renyi.hu/~p_erdos/1974-27.pdf) conjectured $c(d)>d^d$ under this prime condition. Our upper bound leaves a factor of order $d$ and does not decide his conjecture. [Connor and Marmorino](https://doi.org/10.1007/s00022-018-0424-4) give the bound $1.8d^{d+1}$ in these dimensions. [Prather, `2](https://arxiv.org/abs/1910.06206) proposes working modulo $d+1$. We use the [short-grid argument](residues.md) already in this project.

The gain comes from combining two geometric constructions. One saves tiles on a board of side $p$ by letting a small cube choose which corner it meets. The other direction uses one tile of side $p$ on a larger board. When $d$ is a power of two we need different constructions in both directions.

## From a pair of dissections to a cutoff

Replacing one tile by a scaled dissection of $N$ tiles adds $N-1$ to the total. We call this the increment. All our boards and tiles have integer sides before rescaling. Since $s^d$ is one modulo $p$ for $p\nmid s$, counting volume modulo $p$ gives the following two rules.

- On a board of side $p$ all proper integer tiles have side less than $p$. The increment is $-1$ modulo $p$.
- On a board of side coprime to $p$, with exactly one tile of side divisible by $p$, the increment is $+1$ modulo $p$.

Let $A$ and $B$ bound the respective increments from above. Given a desired increment congruent to $j$ with $0\le j\lt p$, we can reach its residue at cost at most

```math
 \min(jB,(p-j)A)\le\frac{pAB}{A+B}.
```

Indeed, the increasing and decreasing linear functions cross at $j=pA/(A+B)$. We may repeat either dissection inside a single tile as often as needed. Suppose every multiple of $p$ at least $T$ is obtainable by adding ordinary grids with parameters below $p$. Starting with one cube, we get

```math
 c(d)\le 1+T+\left\lfloor\frac{pAB}{A+B}\right\rfloor. \tag{1}
```

Each prescription for filling a rectangular box with cubes of side $s$ below uses intervals of lengths divisible by $s$ in **every** coordinate. We use half-open cells throughout. The number of nonunit tiles in a region of volume $V$ is at most $V/2^d$.

## An odd divisor gives room to choose a corner

Suppose $a>1$ is an odd divisor of $d$. Then $2a$ divides $d$. Split every axis of the board of side $p$ into a core of length $d-2a$ and an end of length $2a+1$. A zero core can be omitted. This partitions the board into boxes indexed by the coordinates that use an end. Work in one box with $k$ end coordinates and take coordinates local to each interval.

In an end use the left interval $[0,a)$ and the right interval $[a+1,2a+1)$. A choice of left or right in every end coordinate, with all the cores unrestricted, gives a corner box. Choose a residue $r$ modulo three. Leave open the corner boxes in which the number of right choices is $r$ modulo three. Fill all the other corner boxes with cubes of side $a$.

For a second packing, carve up each end into $(a-1)/2$ successive intervals of length two on the left, a middle interval of length three, and $(a-1)/2$ successive intervals of length two on the right. Use pairs throughout the cores. In the middle interval $[a-1,a+2)$ choose either $[a-1,a+1)$ or $[a,a+2)$. The first meets only the left corner interval and the second meets only the right one. A product of these choices meets exactly one corner box.

A tuple of slots with $h$ middle slots can therefore choose any of $h+1$ consecutive numbers of right choices. Place a side-two cube whenever one choice gives an open corner. Distinct tuples are disjoint whatever choices they make, since for each middle slot both options lie inside its own interval of length three. The second packing misses the first one. Fill the remainder with units.

Average over the three values of $r$. The first packing covers on average $2d^d/3$ across the board. The potential second packing has $d/2$ slots per axis, exactly one of which is middle. Each tuple is usable for $\min(h+1,3)$ of the three residues. Thus its average covered volume, divided by $d^d$, is

```math
 1-\frac{2\Pr(H=0)+\Pr(H=1)}{3},
 \qquad H\sim\mathop{\mathrm{Bin}}(d,2/d).
```

This counts volumes even when a box has no end coordinate. Choosing a residue with at least the average total coverage, and allowing for the nonunit tiles, gives the following valid bounds for (1).

```math
 \begin{aligned}
 A &=p^d-\frac{5d^d}{3}
       +\frac{2(d-2)^d+2d(d-2)^{d-1}}{3}+\frac{p^d}{2^d},
 \\ B &=(p+1)^d-p^d .
 \end{aligned} \tag{2}
```

For $B$, put one corner cube of side $p$ into a board of side $p+1$ and fill the rest with units.

## Powers of two

The small cases $d=2,4$ are treated below. If $d=2^m$ and $p$ is prime, $m$ is a power of two. An odd divisor $u>1$ of $m$ would give the factor $2^{m/u}+1$ of $p$. Hence for $d>4$ in this case, $d=16$, $d=256$ or $d\ge65536$. In all three cases $p\equiv17\pmod{30}$, since $m$ is a multiple of four and $2^4\equiv1\pmod{15}$.

### The negative increment

Partition the side $p$ into intervals of lengths $5$, $12$ and $d-16$. The last length is a multiple of $30$. In a product box with $k$ intervals of length five and $l$ of length twelve, first plan a side-two grid, dropping the last unit from each length five. This would cover volume $d^d$ summed over all boxes. In each box we can improve the plan in either of two ways.

- Fill the product using the **last three** of each five, all of each twelve and all of the cores with side-three cubes. Keep the side-two grid outside this product. Its overlap with that grid uses the last two of the four covered cells in each five, so the overlap is a union of whole grid tiles.
- Use **all five** of each five, the first ten of each twelve and all of the cores for side-five cubes. Again the overlap is a union of whole side-two tiles.

After removing the overlapping grid tiles, the two gains in volume covered by nonunit tiles are respectively

```math
 (d-16)^{d-k-l} X_{kl},\quad (d-16)^{d-k-l}Y_{kl},
 \qquad X_{kl}=(3^k-2^k)12^l,\quad Y_{kl}=(5^k-4^k)10^l .
```

All first gains sum to $(d-1)^d-(d-2)^d$ by the multinomial theorem. Take the better choice in every box and count the extra gain just for $1\le k\le9$ and $0\le l\le20$. With $z_+=\max(z,0)$ put

```math
 S_d=\sum_{\substack{1\le k\le9,\ 0\le l\le20\\ k+l\le d}}
 \binom dk\binom{d-k}l(d-16)^{d-k-l}(Y_{kl}-X_{kl})_+ .
```

As usual $0^0=1$ in this expression. Fill uncovered cells with units. We can take

```math
 A=p^d-d^d-(d-1)^d+(d-2)^d-S_d+\frac{p^d}{2^d}. \tag{3}
```

### The positive increment

Use a board of side $p+3$ with a marked cube $[0,p)^d$. Start with unit cells in $[0,p+1)^d$ outside the marked cube and a grid of side two in the rest of the board. Each coordinate consists of a core of length $p-5=d-4$, divisible by six, and an end of length eight. In local end coordinates the marked cube reaches five, and the region before the side-two grid reaches six.

In a box with one end coordinate, replace the interval $[5,8)$ times all the cores by side-three cubes. This saves one unit cell per unit of transverse volume. If there are $k\ge2$ end coordinates, take the first two. In those coordinates use the square $[0,8)^2$ outside $[0,5)^2$, times $[0,6)$ in every other end coordinate and the full cores. This does not touch the marked cube. Its outer part beyond $[0,6)^2$ consists of whole side-two tiles. In the square frame place

- three squares of side three with lower corners $(5,0),(0,5),(5,5)$,
- two squares of side two with lower corners $(5,3),(3,5)$,
- four remaining unit squares.

Extrude each square through the stated transverse intervals and subdivide into cubes of its side. The frame had $6^2-5^2=11$ unit squares per unit of transverse volume. It now has four. Changes in different product boxes are disjoint. Summing the savings gives

```math
 d(d-4)^{d-1}+7\sum_{k=2}^d\binom dk 6^{k-2}(d-4)^{d-k}
 =\frac7{36}\big((d+2)^d-(d-4)^d\big)-\frac16d(d-4)^{d-1}.
```

The marked cube is the only tile of side divisible by $p$. It cancels the one subtracted in the increment. Counting the other nonunit tiles by volume, we can take

```math
 B=(d+2)^d-p^d-\frac7{36}\big((d+2)^d-(d-4)^d\big)
      +\frac16d(d-4)^{d-1}+\frac{(d+4)^d}{2^d}. \tag{4}
```

## Estimating the cutoff

### Filling multiples of the prime

For $d\ge32$, the [short-grid lemma](residues.md) gives the following explicit choice of $T$. To recall the argument, put $b=\lceil2\sqrt d\rceil$ and let $D$ be the gcd of $s^d-1$ for $2\le s\le b$. The lemma proves that $D$ is the squarefree product of the primes $q>b$ with $q-1\mid d$. In particular $p\mid D$, while all other such $q$ are at most $d/2+1$. For a prescribed multiple of $p$, take at most $q-1$ copies of $q^d-1$ to match the desired residue modulo each of these other $q$. Each such increment vanishes modulo the remaining prime factors of $D$. The difference is now a multiple of $D$.

Modulo $2^d-1$ the short increments generate every multiple of $D$. A shortest sequence reaching a given residue in this subgroup uses fewer than $(2^d-1)/D$ terms, since it visits no residue twice. We can then add $2^d-1$ freely. Thus we may use the integer ceiling of

```math
 (4\sqrt d+2)^d + d^2(d/2+1)^d
```

as $T$. In particular

```math
 \frac{1+T}{d^{d+1}}
 \le\frac{2/d^d+0.77^d+d^2(17/32)^d}{d}\lt10^{-5}.
```

The last inequality holds at $32$ and all three terms decrease.

### An odd divisor, $d\ge32$

Put $\alpha=e-5/3+4e^{-2}/3$ and $\beta=e^2-e$. The quantity $(1-2/d)^{d-1}$ is at most $e^{-2}$, by taking the logarithm of $(1-x)/(1+x)$ at $x=1/(d-1)$. For $j=1,2$, the alternating series for the logarithm and $1-u\le e^{-u}\le1-u+u^2/2$ for $u\ge0$ give

```math
 e^j\left(1-\frac{j^2}{2d}\right)
 \le (1+j/d)^d
 \le e^j\left(1-\frac{j^2}{2d}+\frac{j^3/3+j^4/8}{d^2}\right).
```

Consequently (2) gives

```math
 \begin{aligned}
 A/d^d &\le\alpha-\frac{e}{2d}+\frac{e}{2d^2}+\frac e{2^d}
       \le\alpha-\frac{1.30}{d}\le\frac{d}{d+1}\alpha,
 \\ B/d^d &\le\beta-\frac{2e^2-e/2}{d}+\frac{5e^2}{d^2}
       \le\beta-\frac{10}{d}\le\frac{d}{d+1}\beta.
 \end{aligned}
```

With $2.7182818\lt e\lt2.7182819$ from its factorial series we have $\alpha\lt1.232063$ and $\beta\lt4.670775$. The function $xy/(x+y)$ increases in each positive variable. Thus (1) gives

```math
 \frac{c(d)}{d^{d+1}}\le 10^{-5}+\frac{\alpha\beta}{\alpha+\beta}
 \lt0.975 .
```

### Powers of two, $d\ge65536$

For $t=k+l\le29$ pair the factors of $d(d-1)\cdots(d-t+1)$ from opposite ends. Each paired product is at least $d(d-28)\ge(d-16)^2$. A possible middle factor is at least $d-14$. Hence

```math
 \frac{S_d}{d^d}\ge
 \left(1-\frac{16}d\right)^d
 \sum_{k=1}^{9}\sum_{l=0}^{20}\frac{(Y_{kl}-X_{kl})_+}{k!\,l!}.
```

The finite sum is $1436175372711818687914363/1683905564741400000$, greater than $852883$. For $0\lt j\lt d$, bounding the logarithm series from the quadratic term on by a geometric series gives

```math
 (1-j/d)^d\ge e^{-j}\left(1-\frac{j^2}{2(d-j)}\right).
```

Using $j=16$ gives $S_d/d^d>0.0957$. Using $j=1$ gives $(1-1/d)^d-(1-2/d)^d>0.2325$. In (3) and (4) this yields

```math
 \begin{aligned}
 A/d^d &\le e-1-0.2325-0.0957+e/2^d\lt1.391,
 \\ B/d^d &\le\frac{29}{36}e^2-e(1-1/(2d))
 +\left(\frac7{36}+\frac1{6(1-4/d)}\right)e^{-4}+\frac{e^4}{2^d}
 \lt3.242.
 \end{aligned}
```

Now $10^{-5}+(65537/65536)(1.391)(3.242)/(1.391+3.242)\lt0.975$, as required by (1).

### The remaining dimensions

For $d=2$, the counts six and eight follow by merging one corner square of side two in the three-grid and one of side three in the four-grid respectively. Seven comes from subdividing one of four squares into four. Further subdivisions add three. For $d=4$ use the stronger published bound of [Hudelson](https://doi.org/10.1006/jcta.1997.2837), also recorded with an improvement to $733$ for the **last exception** by [Prather, `7](https://arxiv.org/abs/1910.06206). Either $809$ or $734$ as a bound for the cutoff suffices here.

For the other finite cases set $g_2=2^d-1$, $g_s=\gcd(g_{s-1},s^d-1)$. Stop at the first $g_m=p$ and use

```math
 T=\sum_{s=3}^m (g_{s-1}/g_s-1)(s^d-1).
```

Indeed, descending from $s=m$ to $3$, subtract between zero and $g_{s-1}/g_s-1$ copies of $s^d-1$ to leave a multiple of $g_{s-1}$. The initial budget $T$ ensures the final multiple of $2^d-1$ is nonnegative. The table bounds $(1+T+pAB/(A+B))/d^{d+1}$ from above by substitution in (2) or (3)–(4).

| $d$ | 6 | 10 | 12 | 16 | 18 | 22 | 28 | 30 | 256 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Upper bound | 0.930 | 0.921 | 0.930 | 0.926 | 0.944 | 0.950 | 0.955 | 0.956 | 0.970 |

The [scope and source audit](two-way-audit.md) records the review and limitations. The [exact check](check_two_way.py) recomputes the constants and the table with rational arithmetic. It separately tests the placement rules on small boards. No search for an optimal dissection is used in the proof.
