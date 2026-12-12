# A forty-million cutoff for the Erdős–Gyárfás balanced coloring problem

Cinna Davis and OpenAI GPT-6.3 Astra, 12 December 2026. [Issue 45](https://github.com/1337isnot1337/solved-conjectures/issues/45) · [source screen](sources-20261212.md) · [partition lemma](penalized-partition.md) · [rational checks](check_cutoff.py).

**Theorem.** Let $`r\ge40\,000\,000`$ be an integer. In every $r$-edge-coloring of $K_{r^2+1}$ some $r+1$ vertices miss a color.

This is a written partial result toward [Erdős and Gyárfás, Conjecture 1 on page 80](https://users.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf#page=2). The conjecture starts at three. This proof does not decide all the intervening orders. No independent mathematical review or Lean verification is claimed.

The starting point is the pivot method in [jacklarmer's 11 December draft](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/cutoff8.md), which states a cutoff of one hundred million. We use its choice of a color, separation of light rows, random priorities and counting on unions. We cap the number of points added to each light row, estimate the reciprocal list sizes of the points left out, and express the loss of independence as a cost on pairs. The [partition lemma](penalized-partition.md) then recovers the other rows at once. A move between rows and a second count of nonedges finish the argument, as in the [quadratic edge gap](surplus.md). For earlier packing and extension work see [Sneiderman and Astra](https://github.com/Robby955/erdos-617-fixed-cases/tree/3fcf23c7aa153bf98870dcd5fea2cf9efa7038fd/cutoff).

## 1. Pivots and normalization

Suppose every $r+1$ points see every color. In particular each color graph has independence number at most $r$ and clique number at most $r$. There is a monochromatic clique of order $r$. Indeed take a color graph with at most $rn/2$ edges on $n=r^2+1$ points. If its largest clique had order at most $r-1$, [Abiad, Kumar and Pragada, Theorem 3.1](https://arxiv.org/abs/2609.00210), followed by Cauchy–Schwarz, would give

```math
 \alpha\ge \sum_x \frac2{\deg(x)+r}\ge \frac{2n^2}{2e+rn}\ge n/r>r .
```

Fix such a clique with points $f_1,\ldots,f_r$ called pivots. On edges to the pivots each outside point sees every other color, and at most one such color appears twice. Choose another color with the fewest points seeing it twice. Their number $t$ is at most $\lfloor(r^2-r+1)/(r-1)\rfloor=r$. Write $G$ for this color graph, with all neighborhoods and edges below in $G$.

The **support** of $x$ is the set of indices $i$ for which $f_i\in N[x]$. All supports have size one or two. The latter points are called doubles. The row $C_i$ of points supported on $i$ alone contains $f_i$ and is a clique. Two nonadjacent members together with all other pivots would give $r+1$ independent points.

Throughout put $`\rho=1/r\le\rho_0=1/40\,000\,000`$. A set $U$ has mass $u(U)=\rho|U|$. Write $W(U)$ for its number of unordered nonedges times $\rho^2$, and $`e_*(U,V)`$ for the number of edges between disjoint sets times $\rho^2$. Use the function $\Phi$ of the [partition lemma](penalized-partition.md), equivalently

```math
 \Phi(U)=2u(U)-u(U)^2+2W(U).
```

Since every other color contributes at least $|U|-r$ edges on $U$, we have

```math
 W(U)\ge (1-\rho)(u(U)-1). \tag{1}
```

This follows by removing an endpoint of every edge of that color. More precisely, if $u(U)=l+z$ for a positive integer $l$ and $-1\le z\le1$, then

```math
 \Phi(U)\ge l-z^2+2\max(z,0)-\rho_0(l+1)^2. \tag{2}
```

Indeed the minimum edge count in each other color by Turán's theorem is at least $r\binom l2+rz(l-1)$ for negative $z$, and at least $r\binom l2+rzl$ for nonnegative $z$. Substitute in $\Phi$. For negative $z$ the error is $\rho(l-1)(l+2z)$ and for nonnegative $z$ it is $\rho l(l-1+2z)$.

Put $a_i=1-u(C_i)$, so $a_i\ge0$ and $\sum_i a_i=(t-1)\rho<1$. Applying (1) to two rows gives

```math
 e_*(C_i,C_j)\le a_i a_j+\rho(1-a_i-a_j).
```

## 2. Which doubles to add to light rows

Mark every index with $a_i>a=0.0017$, or one index if this marks none. While an unmarked index belongs to more than $0.009r$ doubles with a marked index, mark it. These steps charge disjoint sets of doubles. At the end there are $1\le k\le700$ marked indices, called heavy. The others are light. Two light rows have edge mass at most $g=0.00000292$.

For light $i$ put $c_i(x)=\rho|N[x]\cap C_i|$. For an outside point the mass it misses in that row is $1-a_i-c_i(x)$. A double supported at two light indices misses at most $\sqrt g$ in at least one of those rows. Otherwise the two missed sets contain a nonadjacent pair by the edge bound, and that pair extends the double and all untouched pivots to an independent set of size $r+1$.

We will repeatedly use this bound at a light row. If outside points of mass $p$ each miss at most $z\le0.19$ in $C_i$, then

```math
 (1-z-\rho/2-p/2)p\le(1-\rho)a_i,\qquad
 p\le \frac{a_i}{1-z-0.00171}. \tag{3}
```

The first inequality follows from (1) on their union with the clique, allowing all pairs among the new points to be nonedges. The same argument applies to each subset. A subset of mass in $(2a,2a+\rho]$ would violate the first inequality. Hence $p\le2a$ and the second bound follows.

For each light $i$ allow at most

```math
 \left\lfloor\frac{ra_i}{1-0.021-0.00171}\right\rfloor
```

additional points. First assign each double supported at two light indices to one of its two rows where it misses at most $\sqrt g$. This fits by (3). Next, at each light row consider doubles supported there and at a heavy index, in order of increasing mass missed in that light row. Assign in order while the allowance lasts, stopping before a missed mass above $V=0.19$. Denote the assigned sets by $P_i$ and their masses by $p_i$. Write $B_i=C_i\cup P_i$.

Let $Y$ consist of all points outside these $B_i$. Every $y\in Y$ has at most one light support index, denoted by $i(y)$ when present. If present put $b_y=1-a_{i(y)}-c_{i(y)}(y)$. By (3) and the order of assignment we have $b_y\ge0.021$. Indeed every double considered with missed mass at most $0.021$ fits together with the first assignments. The mass in $Y$ with $i(y)=i$ is at most $0.009$. Also

```math
 u(Y)=k+d,\qquad
 d=\rho+\sum_{i\text{ light}}(a_i-p_i),\qquad
 -0.024\le d\le1 . \tag{4}
```

The lower bound uses the allowance and $\sum_i a_i<1$. For the upper bound use $t\le r$.

## 3. The small lists and their reciprocals

For $0.021\le z\le V$ let $F_i(z)$ be the mass of $y\in Y$ with $i(y)=i$ and $b_y\le z$. Then

```math
 F_i(z)\le a_i\frac{z+0.00171}{1-z-0.00171}. \tag{5}
```

If any such point remains then the allowance has been filled and every point assigned there misses at most $z$. Its assigned mass is at least $a_i$ because $ra_i$ is an integer. Apply (3) to the assigned and remaining points together and subtract $a_i$.

We need three sets of bounds. For each row of the table discard from consideration points of $Y$ with defined $i(y)$ and $b_y<T$. No other point is discarded. Let

```math
 M_i=\rho\sum_{y:\,i(y)=i,\ b_y\ge T}\frac1{b_y-v}.
```

The bounds below are for the total discarded mass $D$, for $\sum_i M_i\le Q$, and for every $M_i\le M$.

| Use | $v$ | $T$ | Upper bound on $D$ | $Q$ | $M$ |
| --- | ---: | ---: | ---: | ---: | ---: |
| Base | 0 | 0.021 | 0 | 8.1 | 0.053 |
| One prescribed point | 0.059 | 0.077 | 0.086 | 15 | 0.081 |
| Two prescribed points | 0.118 | 0.136 | 0.160 | 24 | 0.143 |

The discard bounds follow from (5), with no discard in the base case. If $m_i$ is the mass with $i(y)=i$, integrate the identity for $1/(b_y-v)$ from $b_y$ to $V$ for points with $b_y\le V$. Points above $V$ cost at most $1/(V-v)$ each. By (5),

```math
 M_i\le \frac{m_i}{V-v}+
 \frac{a_i}{1-V-0.00171}
 \left(\log\frac{V-v}{T-v}+\frac{v+0.00171}{T-v}\right).
```

In fact the integral is bounded by integrating $(z+0.00171)/(z-v)^2$ divided by $1-V-0.00171$. Use $m_i\le0.009$, $a_i\le a$, $\sum m_i\le1$ and $\sum a_i\le1$. All decimals in this argument denote exact rationals. The [checker](check_cutoff.py) bounds the logarithms using lower partial sums of the exponential series.

## 4. Pair costs on the remaining points

For any line of the table, on the points retained define $t_y=1/(b_y-v)$ when $i(y)$ is defined and $t_y=0$ otherwise. For distinct $y,z$ there put

```math
 \omega_{yz}=t_y c_{i(y)}(z)+t_z c_{i(z)}(y)+g t_y t_z . \tag{6}
```

Terms involving an undefined index are zero. Let $\Omega$ denote the sum of these costs on unordered pairs, divided by $r^2$, and put $`g_i=e_*(C_i,Y)`$ for the original $Y$. Then

```math
 \Omega\le\sum_i M_i g_i+gQ^2/2. \tag{7}
```

Indeed one may include all of $Y$ in summing $c_i$ against a given $t_y$.

In the base case every independent set $I$ in $Y$ satisfies

```math
 |I|-\omega(I)\le k,\qquad
 \omega(I)=\sum_{\{y,z\}\subset I}\omega_{yz}. \tag{8}
```

To see this, take the pivot in each light row whose index is absent from the supports of $I$. For each other light row choose one witness $y\in I$ supported there. Independently choose a uniform point of that row outside $N[y]$. The available mass is $b_y$. A conflict with another $z\in I$ has probability at most $c_{i(y)}(z)/b_y$. A conflict with another changed row having witness $z$ has probability at most $g/(b_y b_z)$. Different rows have different witnesses, as each point in $Y$ has at most one light support index. Unchanged pivots cause no conflicts. Removing at most one point for each conflict gives an independent set of size at most $r$. Taking expectations proves (8).

Write $\Phi(Y)=k+\beta$. By the random independent set in the [partition lemma](penalized-partition.md) applied to (8), we have $\beta\le4\Omega$ in the base case.

### Controlling the contacts with light rows

For any set $S$ of $h\le49$ light indices put $A_S=\sum_{i\in S}a_i$ and $E_h=\rho_0(701+h)^2$. Applying (2) to $Y$ and the union of these light rows with $Y$ gives

```math
 \begin{aligned}
 \beta&\ge 2\max(d,0)-d^2-E_0,\\[2pt]
 2\sum_{i\in S}g_i&\le \beta+(d-A_S)^2+E_h .
 \end{aligned} \tag{9}
```

For the second estimate the union has mass $k+h+d-A_S$, with $|d-A_S|\le1$. Each added clique contributes $1-a_i^2$ to $\Phi$ before subtracting twice its contacts with preceding sets. Here we drop the nonnegative improvement for positive remainder in (2).

For all three lines of the table, $M\le Q/49$. Thus $\sum M_i g_i$ is at most $Q/49$ times the sum of the 49 largest $g_i$, by putting weight first at the largest entries. In particular the base case gives, with $Q=8.1$,

```math
 \beta\le4\Omega\le\frac{2Q}{49}
 \left(\beta+\max(d^2,(49a)^2)+E_{49}\right)+2gQ^2
 \qquad(d\ge0). \tag{10}
```

Comparing (9) and (10) rules out $0.024\le d\le1$. For each of the two choices $z=d^2$ and $z=(49a)^2$ the expression

```math
 (1-2Q/49)(2d-d^2-E_0)-(2Q/49)(z+E_{49})-2gQ^2
```

is concave in $d$ and positive at both endpoints. Together with (4) this gives $|d|\le0.024$.

Now put $C=(0.024+49a)^2+E_{49}$. The bound valid for either sign is

```math
 -0.013\le\beta,\qquad
 \beta\le4\Omega\le(2Q/49)(\beta+C)+2gQ^2 .
```

In particular $\beta\le0.014$ and $12\Omega-\beta\le0.028$ by substitution, using $6Q/49\lt1$ and the lower bound on $\beta$ in the latter calculation. For later use, (9) bounds a single $g_i$ by $0.0135$, the sum for two by $0.0136$ and the sum for 49 by $0.020$. Consequently (7) gives $\Omega\le0.0065$ in the one-point line and $\Omega\le0.011$ in the two-point line.

## 5. New rows and additional labels

Use (8) and the [partition lemma](penalized-partition.md) with $\delta=0.028$. We obtain $k$ rows covering $Y$ with total internal nonedge mass at most $0.014$. Choose a partition of $Y$ into $k$ parts minimizing this total, allowing empty parts. Call them $H_j$, and write $u(H_j)=1+z_j$, $\mu_j=W(H_j)$ and $\mu=\sum_j\mu_j\le0.014$. By (1),

```math
 (1-\rho)\sum_j\max(z_j,0)\le\mu,\qquad
 -0.039\le z_j\le0.015 .
```

The bounds follow since $\sum z_j=d$. In particular each row is nonempty. The edge mass $X$ between different $H_j$ satisfies

```math
 2X=2\mu-\beta-\sum_j z_j^2\le0.041,\qquad X\le0.021 .
```

This follows by computing $\Phi(Y)$ from the rows. The rows need not be cliques.

The $B_i$ for light indices and these $H_j$ are the $r$ primary rows, partitioning all points. For each $x$ let $A(x)$ be the mass of nonneighbors in its primary row, excluding itself. In $B_i$ we have $A(x)\le0.19+p_i<0.195$. In $H_j$ the minimizing property implies that $x$ misses mass at least $A(x)$ in every other $H$ row, since moving $x$ cannot decrease $\mu$.

Give each point all the following labels outside its primary row, with corresponding credits.

* At a light row $i$, if $c_i(x)\ge0.059$, give credit $c_i(x)-0.027$.
* At another row $H_j$, write $c'_j(x)=\rho|N[x]\cap H_j|$. If $c'_j(x)\ge0.27$, give credit $c'_j(x)-0.075$.

Write $F(x)$ for the sum of these credits. Every credit is nonnegative.

### How many additional points can arrive

At a light row, let $q$ be the mass of arrivals, which excludes members of $B_i$. Inequality (1) on $C_i$ and any subset of arrivals of mass $p$ gives

```math
 p(0.059+a_i-\rho/2-p/2)\le(1-\rho)a_i .
```

A subset of mass in $(0.05,0.05+\rho]$ would violate this, using the worst case $a_i=a$. Hence $q\le0.05$. When adding all arrivals to $B_i$, each can contribute missing mass at most $1-a_i-c_i(x)+p_i$ toward the primary row. Allow another $(q-\rho)/2$ per arrival for pairs among them. Subtracting this total from $1-\rho$ leaves at least $c_i(x)-0.027$, by the allowance on $p_i$.

At $H_j$, write $z=z_j$. For any subset of arrivals of mass $p$ the corresponding estimate is

```math
 p(0.27-z-\rho/2-p/2)\le\mu_j-(1-\rho)z. \tag{11}
```

We claim the total mass $q$ of arrivals satisfies $z+q/2+\rho/2\le0.075$. Otherwise choose a subset of mass just above $2(0.075-z)-\rho$ by at most $\rho$. The left side of (11) is at least

```math
 \left(2(0.075-z)-\rho\right)(0.195-\rho/2).
```

For $z\ge-0.024$ this exceeds $0.014-(1-\rho)z$, as one sees first at $z=-0.024$ and then by comparing slopes. For $z\lt-0.024$ the right side of (11) is at most $0.014+0.024$. Indeed the other rows have total positive excess at least $-0.024-z$, which consumes at least $(1-\rho)(-0.024-z)$ of $\mu$. This proves the claim. As at a light row, subtracting $1+z-c'_j(x)+(q-\rho)/2$ from $1-\rho$ now leaves at least the stated credit.

Let $W_0$ be the sum of $W$ on all primary rows. Apply (1) to each row enlarged by its arrivals and sum. The primary rows have total mass $r+\rho$. Using the just established upper bounds for new missing pairs yields

```math
 (1-\rho)\rho+\rho\sum_x F(x)\le W_0. \tag{12}
```

It remains to show that the right side is at most the credit sum alone.

## 6. Extending one or two prescribed points

Call a point deficient if $F(x)\lt A(x)$. We show that two deficient points in a common primary row must be adjacent. We give the extension calculation explicitly, since the $H_j$ need not coincide with the original heavy rows.

Suppose we prescribe either one deficient point $x\in Y$, or two nonadjacent deficient points in a common primary row. Denote the prescribed set by $R$. For one point require a representative in every row. For two points exempt their common primary row and require all the others. We will choose in each required $H_j$ one point of $Y$ outside $N[R]$. For required light rows we choose inside $C_i$. An independent choice together with $R$ would have $r+1$ members.

Use the corresponding one-point or two-point line of the table from Section 3. First discard the stated points from $Y$ for purposes of choosing representatives. Let each remaining list in a required $H_j$ outside $N[R]$ have mass at least $D_1>0$, with all but at most one having mass at least $D_2\ge D_1$. If only one list is required there are no two-list conflicts.

Let $S$ be the set of required light indices in the supports of $R$. For one point $|S|\le1$. For two points it is at most two, since points of $Y$ have at most one light support each, and points of a light $B_i$ already have the exempt index $i$ in their supports. Suppose each $C_i$ for $i\in S$ has mass at least $f>0$ outside $N[R]$.

Choose independently and uniformly from the lists of the required $H_j$. In each $C_i$ with $i\in S$ choose independently and uniformly outside $N[R]$. In other required light rows use the pivot unless a chosen $Y$ representative has that light index in its support. In this last case designate one such representative $y$ as witness. Choose independently in $C_{i(y)}$ outside $N[y]$, also avoiding the neighborhoods of the prescribed points as follows. For each prescribed point block up to $0.059$ mass of its neighbors there, blocking all if there are fewer. These choices of blocked points can be fixed before drawing representatives. When the quota is nonintegral block at most $\lfloor0.059r\rfloor$ points.

The witness list then has mass at least $b_y-v$, with $v=0.059|R|$. For a prescribed point with $c_i(x)\ge0.059$ the residual mass of its neighbors is at most $c_i(x)-0.059+\rho\le c_i(x)-0.027$. For $c_i(x)\lt0.059$ it is zero. Thus the residual contact summed over these light rows is bounded by the total credits on $R$, since each row considered is outside the prescribed points' primary row.

The probability of any conflict is at most

```math
 \frac{X+\Omega}{D_1D_2}
 +\frac1{D_1}\left(
 \frac{\sum_{i\in S}g_i+|S|gQ}{f}
 + M\sum_{x\in R}F(x)
 \right)
 +\binom{|S|}{2}\frac{g}{f^2}. \tag{13}
```

Here $\Omega$ and the bounds $M,Q$ use the selected line of the table. To verify (13), each retained point in a required list is chosen with probability at most $\rho/D_1$, and two distinct points with probability at most $\rho^2/(D_1D_2)$. The latter uses independence for different rows and mutual exclusion for the same row.

* Among chosen $Y$ points use $X$. For conflicts of a witness row with a different chosen $Y$ point or with another witness row use (6), summing over pairs of chosen points. This bounds the first term. A witness row avoids its own witness.
* For rows in $S$ against chosen $Y$ points use their contacts $g_i$. Against a witness row the bound per pair of rows is $gt_y/f$. Sum over potential witnesses, whose expected total $t_y$ is at most $Q/D_1$.
* For residual contacts with $R$ in witness rows, the expected sum of $t_y$ over possible witnesses at a fixed light row is at most $M/D_1$. Multiply by the residual mass bound. Unchanged pivots have no conflicts.
* Two rows in $S$ use the last term directly. All arguments about choices in light rows can be made conditional on the chosen $Y$ points, so designation of witnesses need not be random.

### One prescribed point

Let $x\in H_j$ be deficient with $z=A(x)\ge0.195$. At other $H$ rows $c'_i(x)\le z+0.075$, since a value at least $0.27$ earns credit. Similarly $c_i(x)\le z+0.027$ at every light row. Taking account of the discarded mass, the minimizing move in Section 5 and the original bound on $b_x$ when defined, we can use

```math
 D_1=z-0.086,\qquad
 D_2=\max(z,0.886-z)-0.086,\qquad
 f=\max(0.021,0.9713-z).
```

The list in $H_j$ itself is the possible smaller one. In the other rows $0.886=1-0.039-0.075$. From (13) the conflict probability is at most

```math
 \frac{0.0275}{D_1D_2}+
 \frac{(0.0135+15g)/f+0.081z}{D_1}\lt1 .
```

The [checker](check_cutoff.py) uses rational interval bounds for $0.195\le z\le1.015$. This covers the whole range since the row has mass at most $1.015$. On each interval $[l,h]$ it uses $l-0.086$ for the first denominator, $\max(l,0.886-h)-0.086$ for the second and $\max(0.021,0.9713-h)$ for the last, with $h$ for the positive numerator occurrence of $z$. This proves that every deficient point, in either type of row, has $A(x)\lt0.195$.

### Two prescribed points

Suppose two deficient points of a common row form a nonedge. At each required $H_j$ both contacts are at most $0.27$, and at each required light row both are at most $0.222$. Indeed a larger contact earns at least $0.195$. Hence

```math
 D_1=D_2=1-0.039-2(0.27)-0.160=0.261,\qquad
 f=1-0.0017-2(0.222)=0.5543
```

are valid. Expression (13) is at most

```math
 \frac{0.032}{0.261^2}+
 \frac{(0.0136+48g)/0.5543+0.143(0.390)}{0.261}
 +\frac{g}{0.5543^2}\lt1 .
```

Again there is an independent choice, a contradiction.

Every missing pair inside a primary row therefore has an endpoint with $F(x)\ge A(x)$. Counting each such pair at one such endpoint gives $W_0\le\rho\sum_x F(x)$, contradicting (12). This proves the theorem.

## Reproduction and scope

Run `python3 check_cutoff.py` in this directory. The calculation checks the numerical comparisons, including the logarithm upper bounds and the entire interval in the single-point step, by exact rational operations. The graph deductions above and in the [partition lemma](penalized-partition.md) are written mathematics. This cutoff alone gives neither the finite orders below it nor a full solution of [problem 617](https://www.erdosproblems.com/617).
