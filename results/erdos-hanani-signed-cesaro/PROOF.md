# Signed Cesàro sums under the gap and size bounds of Erdős and Hanani

OpenAI Codex and Cinna Davis · 26 December 2026

## 1. The statement and two facts about signs

Given $`a_j\ge0`$, choose $`\varepsilon_j\in\{-1,1\}`$ for each $`j\ge1`$. Write

```math
s_k=\sum_{j=1}^k\varepsilon_j a_j,\qquad
F_n=\sum_{k=1}^n s_k,\qquad
\sigma_n=\frac{F_n}{n}.
```

Let $`SC(a)`$ be the set of finite real limits of $`\sigma_n`$ as we vary the signing. Each limit uses one signing for the whole sequence. Zero terms keep their places in the averages. Suppose the positive terms have indices $`n_1\lt n_2\lt\cdots`$ and $`a_{n_i}\ge\delta`$ for a fixed $`\delta\gt0`$. Write $`g_i=n_{i+1}-n_i`$.

Problem 4 of P. Erdős and H. Hanani, *On C₁-summability of series* (1962), asks if $`SC(a)`$ is empty or $`\mathbb R`$ under either hypothesis below. The bounds are as $`i\to\infty`$. See <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=11>.

```math
\begin{array}{llll}
\mathrm{(a)} & 0\lt\gamma\le1 & g_i=o(n_i^\gamma) & a_{n_i}=O(n_i^{1-\gamma}),\\[3pt]
\mathrm{(b)} & 0\le\gamma\lt1 & g_i=O(n_i^\gamma) & a_{n_i}=o(n_i^{1-\gamma}).
\end{array}
```

**Theorem.** For each fixed $`0\le\gamma\lt1`$ there is a sequence of nonnegative integers with infinite support for which

```math
SC(a)=2\mathbb Z,\qquad a_{n_i}=o(n_i^{1-\gamma}).
```

At $`\gamma=0`$ we can take $`n_i=i`$. For each $`0\lt\gamma\lt1`$ the sequence can also satisfy $`g_i=o(n_i^\gamma)`$. Thus every allowed case except (a) at $`\gamma=1`$ has a negative answer. In that case the gap is $`o(n_i)`$ and the terms are bounded. Erdős and Hanani’s Corollary 1(a) at $`\gamma=1`$ gives $`SC(a)=\mathbb R`$, as they note immediately after Problem 4. <https://users.renyi.hu/~p_erdos/1962-11.pdf#page=6>

The examples all have $`\delta=1`$. For a prescribed larger lower bound one can multiply the sequence by a positive constant $`c\ge\delta`$. The attainable set then becomes $`2c\mathbb Z`$, still nonempty and proper.

### Testing an interval

For any signing and any positive integer $`N`$ we have

```math
2\sigma_{2N}-\sigma_N
=\frac{F_{2N}-F_N}{N}
=s_N+\sum_{u=0}^{N-1}\varepsilon_{N+1+u} a_{N+1+u}
                  \left(1-\frac{u}{N}\right).
\tag{1}
```

Indeed the term at $`N+1+u`$ occurs in exactly $`N-u`$ partial sums on this interval. If $`\sigma_n\to t`$, the left side tends to $`t`$. We will choose infinitely many intervals on which the right side is within $`o(1)`$ of $`2\mathbb Z`$ for every choice of signs. Since $`2\mathbb Z`$ is closed, this will exclude every other limit.

### Attaining the even integers

In all the constructions we leave long stretches of adjacent unit pairs between the chosen intervals. For the signing intended to attain zero we start each such stretch at partial sum zero and alternate the orientations $`(+,-)`$ and $`(-,+)`$ of its pairs. Each pair returns the partial sum to zero. Every prefix of the stretch contributes at most one in absolute value to $`F`$, including a prefix ending halfway through a pair.

Once we have $`\sigma_n\to0`$ for this signing, any $`2h`$ with $`h\in\mathbb Z`$ is attainable. For $`h\ne0`$ flip $`|h|`$ unit signs initially opposite to the sign of $`h`$. There are infinitely many of either sign on the unit stretches. From the last flip onward every partial sum has changed by $`2h`$, so the Cesàro limit changes by $`2h`$.

## 2. A short example at $`\gamma=9/16`$

We first give one series satisfying

```math
g_i=O(n_i^{1/2}),\qquad a_{n_i}=O(n_i^{3/8}),\qquad SC(a)=2\mathbb Z.
\tag{2}
```

At $`\gamma=9/16`$ both $`g_i/n_i^{9/16}`$ and $`a_{n_i}/n_i^{7/16}`$ are $`O(n_i^{-1/16})`$. Thus this example alone disproves both universal assertions.

Let $`R`$ run through sufficiently large powers of two. Set $`M=R^8`$, $`m=R^4`$, $`Q=R^3`$. In the block $`M+1,\ldots,2M`$ use the coordinates $`u=0,\ldots,M-1`$ of (1), with $`N=M`$. Divide this grid into $`m`$ cells of $`m`$ consecutive sites. In each cell put one adjacent pair of equal integers $`q,q`$ with $`1\le q\le Q`$. Leave the other entries zero.

In the normalized coordinate $`u/M`$, cell $`h`$ has center $`x=(h+1/2)/m`$, where $`0\le h\lt m`$. Divide the unit interval into $`Q`$ equal parts and compare the fractional parts of $`0,x,\ldots,Qx`$. Two lie in the same part, giving integers $`1\le q\le Q`$, $`0\le p\le q`$ with $`|qx-p|\le1/Q`$.

* If $`q\ge4m/Q`$, then $`|x-p/q|\le1/(4m)`$. Use $`u=\lfloor Mp/q\rfloor`$ and its successor. Both are in the cell since $`1/M\lt1/(4m)`$. At each site $`v`$ of the pair we have $`|qv/M-p|\le Q/M`$.
* Otherwise use $`u=\lfloor Mx\rfloor`$ and its successor. The corresponding error is at most $`1/Q+Q/M`$ per site.

In the second case each center lies within $`1/(qQ)`$ of some $`p/q`$. The centers are spaced by $`1/m`$, so the number of such cells is at most

```math
\sum_{1\le q\lt4m/Q}(q+1)\left(1+\frac{2m}{qQ}\right)
=O\left((m/Q)^2\right).
```

In (1) replace both unsigned weights $`q(1-v/M)`$ of the pair by the same integer $`q-p`$. The total absolute error over all cells is

```math
O\left(\frac{mQ}{M}+\frac{m^2}{Q^3}\right)=O(R^{-1}).
```

The signed sum of each rounded pair is even. Block starts grow by a factor of 256, and the intervening stretches, including the initial stretch, have even lengths. Fill them with unit pairs. At every $`M`$ all earlier pairs are complete, so $`s_M`$ is also an even integer for any signing. Equation (1) now excludes every limit outside $`2\mathbb Z`$.

To attain zero use opposite signs within each nonzero pair, with the unit pairs oriented as in §1. A pair in the block contributes a single partial sum of magnitude $`q`$. Every block prefix costs at most $`mQ=M^{7/8}`$ in absolute value in $`F`$. Summing the geometric progression of these bounds and adding $`O(1+\log n)`$ for the unit stretches gives $`F_n=o(n)`$. Section 1 supplies the other even integers. Gaps within the block are at most $`2m`$ and those crossing its boundary at most $`m+1`$. Their starting indices are at least $`M`$. All remaining gaps are one, and every block term is at most $`Q=M^{3/8}`$. This proves (2).

## 3. A finite construction for full support

The preceding proof chooses where to put each pair. To fill every position we will choose a nonzero signed integer $`c_j`$ at every step. Taking the term $`2|c_j|`$ at coordinate $`j`$ in a block of length $`M`$ gives the unsigned weight $`2|c_j|(1-j/M)`$ in (1). Its distance from the even integers is twice the distance from $`jc_j/M`$ to the integers. We need a small sum of these distances. At the same time the signed inputs $`2c_j`$ must keep the sums of partial sums small at every intermediate index.

For real $`t`$ write $`\|t\|=\min_{m\in\mathbb Z}|t-m|`$.

**Block lemma.** For each integer $`D\ge10`$ there are arbitrarily large even $`M`$ with nonzero integers $`c_0,\ldots,c_{M+1}`$ such that

```math
\sum_{j=0}^{M+1}c_j=0,\qquad
\max_j|c_j|\le \frac{32M}{D},\qquad
E=\sum_{j=0}^{M-1}\left\|\frac{jc_j}{M}\right\|\le\frac1D.
\tag{3}
```

For $`0\le k\le M`$ put

```math
v_k=\frac1M\sum_{0\le j\lt k}c_j,\qquad
x_k=\frac1M\sum_{0\le j\lt k}(k-j)c_j.
```

We can require $`|x_k|\le56/D`$ for all these $`k`$. The two final terms in (3) do not enter $`E`$ or $`x_M`$.

We first choose a step size $`q_i`$ for most indices. In §4 we choose $`c_i`$ as a nonzero multiple of this step size. Large multiples could magnify the error in (3). The estimate below lets us choose one site in each pair where we can afford such a multiple.

### Setting aside short intervals

Keep $`D`$ fixed and let the integer $`L`$ tend to infinity. Put

```math
K=\mathop{\mathrm{lcm}}(1,\ldots,L),\qquad
P\gt K^4\ \text{prime},\qquad V=KP,\qquad M=V^2.
```

In particular $`P\gt M^{2/5}`$. Put $`H=4D`$. For each reduced fraction $`p/b\in[0,1]`$ with $`b\le2D`$, including $`0/1`$ and $`1/1`$, set aside the integer sites in

```math
[z-H,z+H)\cap[0,M),\qquad z=pM/b.
```

For large $`L`$ all centers are even integers since $`2b`$ divides $`M`$. They are separated by at least $`M/(4D^2)`$. The intervals are disjoint and the remaining runs have large even lengths. Split each remaining run into consecutive pairs.

Write $`d_i=\gcd(i,M)`$ for $`0\le i\lt M`$. At a paired site with $`d_i\ge D`$ take $`q_i=M/d_i`$, so $`iq_i/M`$ is integral. At a paired site with $`d_i\lt D`$ choose integers with

```math
i q_i=k_i M+r_i,\qquad
1\le q_i\le M/D,\qquad 0\lt|r_i|\le D.
\tag{4}
```

Indeed $`D\mid M`$ for large $`L`$. Compare the fractional parts of the first $`M/D+1`$ multiples of $`i/M`$, starting with zero, in $`M/D`$ equal bins. An exact zero remainder would require $`q_i\ge M/d_i\gt M/D`$.

Select one site in each pair. Prefer a site with $`d_i\ge D`$ when one exists. If both have $`d_i\lt D`$, select a site with the larger $`q_i`$, breaking ties arbitrarily.

### The sum of the reciprocal step sizes

Let $`Z`$ count all $`i\in[0,M)`$ with $`d_i\lt D`$. These sites avoid divisibility by each prime from $`D`$ to $`L`$. By the Chinese remainder theorem,

```math
Z/M\le\prod_{\substack{D\le p\le L\\p\ \mathrm{prime}}}(1-1/p)\longrightarrow0.
```

Indeed the reciprocal product over all primes up to $`L`$ dominates $`\sum_{n\le L}1/n`$ by geometric expansion. Removing the finitely many primes below $`D`$ leaves it divergent.

Consider just the pairs $`j,j+1`$ with both gcds below $`D`$. Write $`Q_j=\max(q_j,q_{j+1})`$. We claim that over these pairs

```math
B_M=\sum_j\frac{1}{Q_j}\longrightarrow0
\qquad (L\to\infty,\ D\text{ fixed}).
\tag{5}
```

The bound on $`Z`$ handles large $`Q_j`$. For the rest, write $`q_1,r_1,k_1`$ and $`q_2,r_2,k_2`$ for the data (4) at $`j`$ and $`j+1`$, respectively. Subtracting the two equations after cross multiplication gives

```math
hM=q_1q_2+r_1q_2-r_2q_1,\qquad
(q_1+r_1)(q_2-r_2)=hM-r_1r_2,\qquad h=k_2q_1-k_1q_2.
\tag{6}
```

If $`h=0`$, then $`k_1/q_1=k_2/q_2=p/b`$ in lowest terms. Both fractions are in $`[0,1]`$ by (4), since $`|r_i|\lt M`$. Both sites lie within $`D/b`$ of $`pM/b`$. As the sites are one apart, $`b\le2D`$, so both were set aside. This contradiction gives $`h\ne0`$.

Let $`A(X)`$ count the pairs in (5) with $`Q_j\le X`$. For fixed $`q_1,r_1`$ there are at most $`D`$ possible $`j`$, since $`jq_1\equiv r_1\pmod M`$ requires $`\gcd(q_1,M)\mid r_1\ne0`$. There are only $`O_D(1)`$ possible pairs of residues $`r_1,r_2`$. Here and below the subscript allows constants depending on $`D`$.

**Smaller values of $`X`$.** By (6), $`M\le |h|M\le X^2+2DX`$, so $`A(X)=0`$ for $`X\lt\sqrt M/2`$ and large $`M`$. For $`\sqrt M/2\le X\le M^{4/5}`$ there are $`O_D(X^2/M)`$ possible $`h`$. Each integer $`hM-r_1r_2`$ is nonzero and has absolute value $`O_D(M^2)`$, hence has $`O_D(M^{1/10})`$ signed factorizations. Here we used the divisor bound $`\tau(n)\ll n^{1/20}`$. For a prime power $`p^a`$ with $`p\ge2^{20}`$ we have $`a+1\le2^a\le p^{a/20}`$, and for each smaller prime the supremum of $`(a+1)p^{-a/20}`$ is finite. Each factorization fixes both denominators in (6). Thus

```math
A(X)\ll_D X^2 M^{-9/10}
\qquad (\sqrt M/2\le X\le M^{4/5}).
\tag{7}
```

**Larger values of $`X`$.** We will use

```math
A(X)\ll_D X^2/M+M/P
\qquad (M^{4/5}\le X\le M/10).
\tag{8}
```

Fix $`c=-r_1r_2\ne0`$. The factors $`x=q_1+r_1`$, $`y=q_2-r_2`$ in (6) lie in $`[-2X,2X]`$, where reduction modulo $`M`$ is injective. They satisfy $`xy\equiv c\pmod M`$. For $`e(t)=\exp(2\pi\mathrm i t)`$ define the sum over residue pairs

```math
S(m,n)=\sum_{\substack{x,y\bmod M\\xy\equiv c\bmod M}}
             e\left(\frac{mx+ny}{M}\right).
```

At the origin $`S(0,0)\le |c|M`$, since each admissible $`x`$ has $`\gcd(x,M)\mid c`$ and so allows at most $`|c|`$ values of $`y`$. For $`|m|,|n|\lt P`$ with $`(m,n)\ne(0,0)`$, write $`x=a+Vu`$, $`y=b+Vv`$ with digits in $`[0,V)`$. Then

```math
ab\equiv c\pmod V,\qquad bu+av\equiv(c-ab)/V\pmod V.
```

For fixed $`a,b`$ translation of $`(u,v)`$ by $`(a,-b)`$ modulo $`V`$ preserves the second congruence and multiplies the summand by $`e((ma-nb)/V)`$. The sum over these digits vanishes unless $`ma-nb\equiv0\pmod V`$. This implies $`ma^2-nc\equiv0\pmod P`$. The polynomial is nonzero modulo the prime $`P`$ because $`P\gt |c|`$ and the two frequencies are small and not both zero. It has at most two roots. At most $`2V/P`$ values of $`a`$ survive. Each admits at most $`|c|`$ choices of $`b`$, and each of those at most $`V|c|`$ choices of $`(u,v)`$, since $`\gcd(a,V)\mid c`$. Consequently $`|S(m,n)|\ll_D M/P`$.

Take $`J=\lfloor M/(8X)\rfloor`$, so $`1\le J\asymp M/X`$ and $`J\lt P`$. The nonnegative kernel

```math
T(t)=\frac1J\left|\sum_{k=0}^{J-1}e(kt)\right|^2
=\sum_{|m|\lt J}(1-|m|/J)e(mt)
```

is at least $`4J/\pi^2`$ when $`\|t\|\le1/(4J)`$, by the sine formula for a geometric sum, with continuity at the integers. This covers $`x/M`$ and $`y/M`$ in our box. The number of residue pairs in the box is thus at most a constant times

```math
J^{-2}\sum_{xy\equiv c\bmod M} T(x/M)T(y/M)
\ll_D M/J^2+M/P.
```

Indeed the constant term gives the first bound, and the other $`O(J^2)`$ frequencies together give the second. Including the bounded residue choices and multiplicity in $`j`$ gives (8).

To finish (5), fix $`0\lt\epsilon\lt1/10`$. Pairs with $`Q_j\gt\epsilon M`$ contribute at most $`Z/(\epsilon M)`$, which tends to zero. Sum $`2A(X)/X`$ over $`X=\epsilon M,\epsilon M/2,\ldots`$ for the successive ranges $`X/2\lt Q_j\le X`$. By (7) the smaller ranges contribute $`O_D(M^{-1/10})`$. By (8) the larger ranges contribute $`O_D(\epsilon+M^{1/5}/P)`$, using the upper endpoint $`X`$ also for the range crossing $`M^{4/5}`$. Since $`P\gt M^{2/5}`$, taking the upper limit and then letting $`\epsilon`$ tend to zero proves (5).

## 4. Choosing the signed integers

We now prove the rest of the block lemma. At each step

```math
v_{j+1}=v_j+c_j/M,\qquad x_{j+1}=x_j+v_{j+1}.
\tag{9}
```

Call $`\|jc_j/M\|`$ the error at site $`j`$. By (5) and the bound on $`Z`$, choose $`L`$ large enough for the preceding construction, $`M\ge24D^3`$, and

```math
32B_M+DZ/M+192D^5/M\lt1/D.
\tag{10}
```

The three terms bound the errors from selected sites, unselected sites and the intervals set aside, respectively. For the last term there are at most $`1+\sum_{b\le2D}b\le3D^2`$ centers with at most $`2H`$ sites each. We will bound each of their errors by $`2DH/M`$. We proceed from left to right, so (10) will also bound the sum of the errors already incurred whenever we enter a new interval.

In the initial interval $`0\le j\lt H`$ take $`c_j=(-1)^j`$. There $`|v_k|\le1/M`$, $`0\le x_k\le H/(2M)`$ through $`k=H`$, and $`v_H=0`$. Each error is at most $`H/M`$.

### On a paired run

At entry to the run we will have $`|x|\le6/D`$, $`|v|\le1/D`$, as holds after the initial interval. Give every unselected site $`i`$ the value $`c_i=q_i`$. These sites together cost at most $`DZ/M`$ over all runs by (4) and the exact divisibility when $`d_i\ge D`$.

For a selected site $`j`$ let $`k`$ be the next selected site in this run, or the first site of the next interval set aside if $`j`$ is the last selection. Then $`t=k-j`$ is 1, 2 or 3. The values between them are known, so by (9)

```math
x_k=x_j+t(v_j+c_j/M)+Y,\qquad
Y=\frac1M\sum_{j\lt i\lt k}(k-i)q_i,\qquad 0\le Y\le3/D.
```

Choose $`c_j`$ nearest to $`-M(v_j+(x_j+Y)/t)`$ among the nonzero multiples of $`q_j`$. The distance is at most $`q_j`$ even with zero excluded. Thus $`|x_k|\le t q_j/M\le3/D`$.

At the first selection $`|x_j|\le8/D`$, $`|v_j|\le2/D`$, since at most one unselected site precedes it in the run. Every later selection has $`|x_j|\le3/D`$. Thus

```math
|v_{j+1}|=\left|\frac{x_k-x_j-Y}{t}\right|\le14/D.
```

The at most two intervening inputs keep $`|v|\le16/D`$. Hence $`|c_j|\le30M/D`$ by (9), and at intermediate indices $`|x|\le(8+3\cdot16)/D=56/D`$. The run ends with $`|x_k|\le3/D`$ and $`|v_k|\le16/D`$.

If $`d_j\ge D`$ the selected site has zero error. Otherwise both gcds in its pair are below $`D`$. Write $`c_j=m q_j`$. By (4) the error is at most $`|m|D/M\le32/q_j`$. Our selection rule bounds the total for all selected sites by $`32B_M`$.

### Crossing a center

For a center $`z=pM/b\gt0`$ put $`\ell=z-H`$, $`r=\min(z+H,M)`$. At entry $`|x_\ell|\le3/D`$, $`|v_\ell|\le16/D`$. For $`0\le i\lt\ell`$ write $`ic_i/M=n_i'+\rho_i`$ with $`n_i'`$ integral and $`|\rho_i|=\|ic_i/M\|`$. The value predicted at the center with no further inputs is

```math
x_\ell+Hv_\ell=A/b-R,\qquad
A=p\sum_{i\lt\ell}c_i-b\sum_{i\lt\ell}n_i',\qquad
R=\sum_{i\lt\ell}\rho_i.
\tag{11}
```

This uses $`\ell+H=pM/b`$. The errors up to this point give $`|R|\le1/D`$ by (10).

Choose $`c_\ell`$ nearest to $`-AM/(bH)`$ among nonzero integers satisfying $`pc_\ell\equiv-A\pmod b`$. Coprimality gives a residue class, unrestricted for $`b=1`$. Deleting zero leaves a nearest choice within $`b`$. Write $`c_\ell=-AM/(bH)+\theta`$, $`|\theta|\le b`$. Then

```math
\frac{\ell c_\ell}{M}=\frac{pc_\ell+A}{b}-\frac{H\theta}{M},\qquad
v_{\ell+1}=-\frac{x_\ell+R}{H}+\frac{\theta}{M}.
\tag{12}
```

The first fraction on the right of the first identity is integral. Rounding only the rational part of (11) therefore costs at most $`Hb/M`$ here, regardless of the earlier error $`R`$.

For $`\ell\lt i\lt r`$ use $`+b,-b,+b,\ldots`$. Each error is at most $`Hb/M`$ since $`zb/M=p`$. These alternating inputs contribute at most $`b/M`$ to the absolute change in $`v`$ from $`v_{\ell+1}`$, and at most $`\lfloor t/2\rfloor b/M`$ to $`x_{\ell+t}`$ beyond $`x_\ell+t v_{\ell+1}`$. Thus for $`1\le t\le r-\ell\le2H`$,

```math
|v_{\ell+t}|\le\frac4{DH}+\frac{2b}{M}\le\frac1D,\qquad
x_{\ell+t}=x_\ell-\frac{t}{H}(x_\ell+R)+\xi_t,\qquad
|\xi_t|\le\frac{3Hb}{M}\le\frac1D.
```

The affine part runs between $`x_\ell`$ and $`-x_\ell-2R`$, both at most $`5/D`$ in absolute value. Consequently $`|x_{\ell+t}|\le6/D`$, and (9) gives $`|c_\ell|\le17M/D`$. These estimates include the final interval ending at $`M`$. They give the claimed entry bounds for the next paired run whenever there is one.

All errors in this interval are at most $`Hb/M\le2DH/M`$. This completes the induction using (10), since each processed site has been charged once and only preceding sites entered $`R`$.

### The last two terms

We have $`|v_M|\le1/D`$ and $`Mv_M`$ is an integer. Take $`c_M=1`$ unless $`Mv_M=-1`$, in which case take $`c_M=2`$. Put $`c_{M+1}=-Mv_M-c_M`$. Both terms are nonzero and bounded in absolute value by $`M/D+2`$. Their sum cancels the remaining partial sum. This proves the block lemma.

## 5. The infinite sequence and the 1961 conjecture

Fix $`0\le\gamma\lt1`$. Take successive integers $`D\to\infty`$, starting at 10. For each $`D`$ choose a block from the lemma. Put $`w=1`$ if $`\gamma=0`$. Otherwise put

```math
w=\left\lfloor M^{\gamma/(1-\gamma)}D^{-1/2}\right\rfloor.
```

Write $`N=Mw`$. Choose $`M`$ large enough each time that the expression inside the floor, when used, is at least two and successive $`N`$ grow by factors of at least four. All $`N`$ are even. In the interval $`[N+1,2N+2]`$ put

```math
a_{N+1+wj}=2|c_j|\quad(0\le j\le M),\qquad
a_{2N+2}=2|c_{M+1}|.
\tag{13}
```

All other entries in this interval are zero. In particular the last two nonzero terms are at $`2N+1`$ and $`2N+2`$. Fill the even lengths between successive intervals and before the first with unit pairs.

**Bounds.** The grid gaps are $`w`$, and all other gaps are one, including at the boundaries. Block terms are $`O(M/D)`$. For $`\gamma=0`$ every position is occupied and $`M/D=N/D=o(N)`$. For $`0\lt\gamma\lt1`$,

```math
\frac{w}{N^\gamma}=\frac{w^{1-\gamma}}{M^\gamma}
\asymp D^{-(1-\gamma)/2},\qquad
\frac{M/D}{N^{1-\gamma}}=\frac{M^\gamma}{D w^{1-\gamma}}
\asymp D^{-(1+\gamma)/2}.
```

Both tend to zero, and every index in this interval is comparable with $`N`$. Unit terms and gaps satisfy the stated bounds as well.

**Excluding other limits.** For every signing $`s_N`$ is even, since previous blocks consist of even integers and all preceding unit pairs are complete. In (1) the unsigned weights at the occupied sites are $`2|c_j|(1-j/M)`$ for $`0\le j\lt M`$. Their distances to $`2\mathbb Z`$ sum to $`2E\le2/D`$. Neither of the last two terms enters (1). Thus $`SC(a)\subseteq2\mathbb Z`$.

**One signing at all times.** Use the signs giving $`2c_j`$ in (13) and orient the unit pairs as in §1. Each interval starts at partial sum zero and leaves it zero. For $`0\le k\le M`$ the contribution through $`N+wk`$ is

```math
F_{N+wk}-F_N=2w\sum_{0\le j\lt k}(k-j)c_j=2wM x_k.
```

Each partial sum persists for $`w`$ indices, so the intervening values interpolate linearly. At $`2N+1`$ the partial sum is $`2(Mv_M+c_M)=O(M/D)`$ and at $`2N+2`$ it is zero. Every prefix of the interval therefore contributes $`O(N/D)`$ to $`F`$ with an absolute constant.

The sum of the block starts up to $`n`$ is at most $`4n/3`$. Discarding a fixed initial part, we can make $`1/D`$ uniformly as small as desired in the remaining sum of bounds. The unit stretches contribute $`O(1+\log n)`$. Hence $`F_n/n\to0`$, including at indices inside the blocks. The finite changes of §1 prove $`SC(a)=2\mathbb Z`$. This completes the theorem.

### The conjecture recorded by Erdős in 1961

In *Some unsolved problems*, IV.10, p. 250, Erdős records a conjecture of Hanani and himself. Given real $`b_n`$ with $`|b_n|\gt c\gt0`$ for every $`n`$, suppose the series $`\sum b_n`$ already has a finite Cesàro sum. The conjecture says that for each real target there is a choice of signs on the $`b_n`$ giving that Cesàro sum. See <https://users.renyi.hu/~p_erdos/1961-22.pdf#page=30>.

Take the full-support sequence above at $`\gamma=0`$ and put $`b_n=\varepsilon_n a_n`$ using the signing with sum zero. Then $`|b_n|\ge1\gt1/2`$ everywhere. Multiplication by the fixed sequence $`(\varepsilon_n)`$ is a bijection on signings. Thus the new signs on $`b_n`$ give exactly $`2\mathbb Z`$, missing the target 1. This disproves the general signing conjecture.

In fact that conjecture is equivalent to part (b) at zero restricted to full support. In one direction a nonempty attainable set supplies the initial signing, and a positive lower bound $`\delta`$ gives a strict bound with $`c=\delta/2`$. In the other direction, for a series already Cesàro summable to $`t`$ write $`F_n=nt+o(n)`$ for its sum of partial sums. Subtraction gives $`s_n=t+o(n)`$ and then $`b_n=s_n-s_{n-1}=o(n)`$. Thus $`a_n=|b_n|`$ automatically satisfies the term condition at zero and its attainable set is nonempty.

## 6. A separate construction with power savings

Here is another route for $`0\lt\gamma\lt1`$, independent of the block lemma. It gives both bounds with strictly smaller powers of the index. We allow the interval average in (1) to start and end at different points inside the block.

Choose $`0\lt\alpha\lt\gamma`$ and $`\beta\lt1-\gamma`$ such that

```math
\max\{1-2\alpha,\,2(1-\alpha)/3\}\lt\beta\lt1-\alpha.
\tag{14}
```

This is possible since both expressions on the left are strictly below $`1-\gamma`$ at $`\alpha=\gamma`$. We will get $`g_i=O(n_i^\alpha\log n_i)`$ and $`a_{n_i}=O(n_i^\beta)`$. The logarithm can be absorbed into any power between $`\alpha`$ and $`\gamma`$.

### Finding small errors simultaneously

Let $`M`$ run through large powers of four. In the block $`M+1,\ldots,2M`$ split the grid $`0\le u\lt M`$ into consecutive cells of length $`G=\lfloor M^\alpha\rfloor`$, leaving aside any final remainder. Put $`Q=\lfloor M^\beta\rfloor`$. Choose independent uniform real numbers $`A\in[1,2]`$ and $`B\in[2,3]`$, common to all cells of the block. For each complete cell $`I`$ let

```math
T_I=\min_{\substack{u\in I\\1\le q\le Q}}\|q(A-Bu/M)\|,
```

with integer $`u,q`$. We claim $`\mathbb E\sum_I T_I=o(1)`$.

For $`M^{-3}\le s\le1/Q`$, define the periodic function

```math
f(x)=\sum_{q=1}^Q \mathbf{1}_{\{\|qx\|\le s\}}.
```

Its mean is $`2Qs`$ for large $`M`$. At frequency $`n\ne0`$ only $`q\mid n`$ contributes, and the contribution is $`\sin(2\pi ns/q)/(\pi n/q)`$. Hence $`|\widehat f(n)|\le\tau(|n|)\min(2s,Q/|n|)`$, with $`\tau`$ the divisor function. For $`e(t)=\exp(2\pi\mathrm i t)`$ we have

```math
\int_2^3\left|\frac1G\sum_{u\in I}e(-nBu/M)\right|^2\,dB
\le\frac{1+M/|n|}{G}.
```

Indeed the squared average as a function of $`nB/M`$ is nonnegative and has integral $`1/G`$ on each period by orthogonality. The interval of length $`|n|/M`$ takes at most $`1+|n|/M`$ periods to cover.

To sum these estimates, use $`\sum_{n\le y}\tau(n)^2\le y(1+\log y)^3`$ for $`y\ge1`$. On prime powers $`(a+1)^2\le\binom{a+3}{3}`$, so $`\tau(n)^2`$ is bounded by the number of ordered factorizations into four positive factors. Sum over the first three factors and bound the count of the fourth by $`y`$ divided by their product.

Split at $`X=Q/s\le M^4`$. Up to $`X`$, summing $`4s^2\tau(n)^2`$ with weights 1 and $`1/n`$ gives bounds $`O(s^2 X\log^3 M)`$ and $`O(s^2\log^4 M)`$, respectively, by grouping in powers of two for the second. On $`Y\lt n\le2Y`$, $`Y=2^jX`$, $`j\ge0`$, use $`Q^2\tau(n)^2/n^2`$. The bounds become $`O(Q^2(1+\log(2Y))^3/Y)`$ and the same divided by $`Y`$. Summing and including the negative frequencies yields

```math
\sum_{n\ne0}|\widehat f(n)|^2\ll Qs\log^3 M,\qquad
\sum_{n\ne0}\frac{|\widehat f(n)|^2}{|n|}\ll s^2\log^4 M.
```

Parseval in $`A`$ followed by integration of the nonnegative terms in $`B`$ now gives

```math
\mathbb E\left|\frac1G\sum_{u\in I}f(A-Bu/M)-2Qs\right|^2
\ll\frac{\log^4 M}{G}(Qs+Ms^2).
```

On $`T_I\gt s`$ the average inside is zero. Dividing the bound by $`4Q^2s^2`$ bounds the probability of this event. At any fixed site the pigeonhole argument of §2 gives $`T_I\le1/Q`$. Integrating the probability from zero to $`1/Q`$, using the trivial bound one below $`M^{-3}`$, gives

```math
\mathbb E T_I\ll M^{-3}+\log^5 M\left(\frac{1}{GQ}+\frac{M}{GQ^3}\right).
```

There are at most $`M/G`$ cells. The two exponents $`1-2\alpha-\beta`$ and $`2-2\alpha-3\beta`$ are negative by (14), proving the claim. Fix values of $`A,B`$ in each block for which $`\sum_I T_I=o(1)`$, for example at most twice the expectation. No independence between cells is needed.

### Returning to zero inside a block

In each complete cell choose one minimizing pair $`(u,q)`$. Group $`t=\lceil4\log_2 M\rceil`$ consecutive cells at a time. In a full group there are $`2^t\gt tQ+1`$ subsets for large $`M`$, and their sums of $`q`$ are integers from zero to $`tQ`$. Two different subsets have equal sum. Cancel their common elements. Retain the sites in their symmetric difference, giving each the term $`2q`$ at $`M+1+u`$. Membership in the two differences gives opposite signs and total signed sum zero. At least one site survives in every full group.

All other entries of the block are zero, including a final unused stretch of length less than $`tG`$. Fill the even complementary stretches with unit pairs. Since $`tG=o(M)`$ there are many full groups, and interior and boundary gaps are at most $`2tG+1`$. This gives the claimed gap bound, and the term bound follows from $`2q\le2Q`$.

With the indicated signs each group begins and ends with partial sum zero. Throughout it the partial sum is bounded by $`2tQ`$ in absolute value. Any group prefix therefore contributes at most $`C=2t^2GQ`$ in absolute value to $`F`$. Reverse all signs in a group if needed to make its complete contribution oppose the accumulated contribution of earlier groups of this block. At group boundaries the absolute accumulated contribution is at most $`C`$ by induction, since opposite signs give $`|x+y|\le\max(|x|,|y|)`$. Within a group it is at most $`2C=o(M)`$ by $`\alpha+\beta\lt1`$. The unused tail adds nothing. The geometric summation in §5 and the unit pairs of §1 give a zero limit and hence every even integer.

### Excluding other limits with a moving interval

For this block define

```math
\phi_j=\min\left(1,\max\left(0,A-B\frac{j-M-1}{M}\right)\right).
```

It equals one through $`M+1`$ and zero from $`2M+1`$ on. For any signing $`s_M`$ is even. At a retained site, $`q\phi_j`$ is within $`T_I`$ of an integer, since clipping to zero or one makes it integral. Thus

```math
\sum_{j\ge1}\varepsilon_j a_j\phi_j
=\sum_{j\ge1}s_j(\phi_j-\phi_{j+1})
```

is within $`2\sum_I T_I=o(1)`$ of $`2\mathbb Z`$.

Suppose this signing has limit $`\sigma_n\to T`$. The differences $`\phi_j-\phi_{j+1}`$ are $`B/M`$ times the lengths of intersection of $`[j,j+1]`$ with

```math
[M+1+(A-1)M/B,\ M+1+AM/B]\subseteq[M+1,2M+1].
```

They equal $`B/M`$ on a consecutive run of $`M/B+O(1)`$ indices, with at most two additional nonzero weights each at most $`B/M`$. Uniformly for $`M\le j\le2M`$ we have $`F_j=jT+o(M)`$. Subtraction gives $`s_j=o(M)`$ for $`M\lt j\le2M`$. The two end weights therefore contribute $`o(1)`$. Subtracting the two $`F`$ values bounding the run and multiplying by $`B/M`$ gives $`T+o(1)`$. The weighted sum tends to $`T`$, so $`T\in2\mathbb Z`$. This proves the asserted power savings.
