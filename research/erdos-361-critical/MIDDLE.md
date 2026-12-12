# All limits through two sevenths

Write $F(N,t)$ for the largest size of a set in $[1,N]$ with no subset of sum $t$. Let $q(t)$ be the least positive integer not dividing $t$. Take $N/t\to c$ with $t\to\infty$.

**Theorem 1.** For $1/4\le c\le2/7$ and $420\mid t$,

```math
F(N,t)/t=\max(1/20,c-13/56)+o(1).
\tag{1}
```

Together with [the small nondivisors](THREE.md), this determines all subsequential limits in this band. For $q(t)\le4$ the value is $c/q(t)$, for $q(t)=5$ it is $(2c-1/4)/5$, and for $q(t)=7$ it is $\max(c-1/4,(2c-1/6)/7,1/20)$. Multiples of 420 are exactly the remaining targets. All the cases occur infinitely often. Combined with [the outer quarters](FOUR.md) and reflection this gives explicit finite lists for $0<c\le2/7$ and $5/7\le c<1$ in [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15).

The envelope on the right of (1) and its attainment in the limit when $q(t)\to\infty$ are due to ChanTinPing. See [the main paper](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) and [supplement S4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=12). We need an upper bound valid even with $q(t)$ fixed, starting at eight. The proof selects the same crossing as S4. We give a finite argument for the possible residue obstructions, then derive the estimates needed to use the final part of S4. We also give the residue reduction at the next two crossings, leaving a question about the distribution of the small elements there.

The two terms in (1) are attained up to $o(1)$ by taking the integers in $(t/5,t/4)$ or in the union of $(t/8,t/7)$ and $(t/4,2t/7)$, cutting off at $N$. In the second example a sum has size strictly between $it/8$ and $it/7$, with integer $i$ counting the upper elements twice.

## 1. Three cuts

Assume $420\mid t$. Use the [transfer](PROOF.md) from an avoiding set to an additive monoid $S$ containing zero and missing $t$, losing $o(t)$ elements. In each row we use cutoff $`E=\lfloor c_*t\rfloor`$ and compare the count of positive elements through $E$ with $zt$. The constants $`Q=c_*/z`$, $`x=1/c_*`$ describe the cutoff in units of $zt$ and the target in units of $E$ respectively.

| Cut | $`c_*`$ | $z$ | $Q$ | $x$ |
| --- | --- | --- | --- | --- |
| I | $79/280$ | $1/20$ | $79/14$ | $280/79$ |
| II | $921/3080$ | $3/56$ | $307/55$ | $3080/921$ |
| III | $67/220$ | $3/55$ | $67/12$ | $220/67$ |

In each case suppose that the limiting count divided by $E$ is $\rho>1/Q$, passing to subsequences throughout to take limits and fix bounded discrete data. In I this follows from any fixed excess in (1). Below the crossing use monotonicity on increasing the cutoff to $E$. Above the crossing at most $N-E$ points are lost. Rounding changes this argument by $o(t)$.

We use the conventions of [Section 1 of the fourth band](FOUR.md). Until Section 4 the unit is $E$. The full gcd through $E$ is one by the prefix estimate, since it is below $Q$ and hence divides $t$, while $\phi_x(1)/2\le1/8$. Let $A$ be the support of $S$ through $E$, including zero, modulo a bounded $d\nmid t$. It generates the group. Write $m=|A|$ and $\alpha_i$ for the limiting minimum in class $i\in A$. In particular $\alpha_0=0$. Write $W_i$ for one minus $d$ times the occupied mass of class $i$, **including** $W_0=\lambda$. Thus

```math
0\le\alpha_i\le W_i\le1,\qquad
\sum_{i\in A}W_i=m-d\rho\lt m-d/Q .
\tag{2}
```

**Lemma 2.** In I the sum $3A$ reaches the target residue in every bounded order. In II and III the same conclusion holds unless there is one of the following supports after multiplication by a unit, with target $-1$ and $\lambda<1/2$ in the indicated order.

| Cut | Order | Support |
| --- | --- | --- |
| II or III | 11 | $`\{0,1,2\}`$ or $`\{0,1,2,3\}`$ |
| III | 13 | $`\{0,1,2,3\}`$ |

Sections 2 and 3 prove the lemma. Section 4 bounds the contribution of the exceptions at the original cutoff. Sections 5–7 finish I.

## 2. Reducing an obstruction

Suppose $3A$ misses the target and choose the **least** obstructing order $d$. Thus $3A$ is aperiodic. Use the paired prefixes in [Section 3 of the fourth band](FOUR.md). Namely take two supports $B,C$ at complementary heights through $E$ with $|B|+|C|>2d/Q$. Such a pair exists by integrating the support sizes, and $P=B+C\subseteq A$ by closure. Write $h$ for the size of the period of $3P$ and $D=d/h$. Project to order $D$ using bars and set $s=|\bar B|+|\bar C|-2$. Then $D\nmid t$ and

```math
3s+2\le D\lt (s+2)Q/2,\qquad |\bar P|\ge s+1
\tag{3}
```

by Kneser. Since $D\ge8$, this gives $1\le s\le20$. The two supports $B,C$ together miss fewer than $(s+2-2D/Q)h$ points from their occupied cosets.

First suppose $2D<(s+1)Q$. The only possibilities are $(s,D)=(2,8),(3,11)$, with fewer than $3h/2$ missing points. If every coset in $\bar P$ contains more than $h/2$ points of $P$, then $2P$ fills every coset of $2\bar P$. Thus $2\bar P+\bar A$ misses the target. Otherwise take a pair of cosets giving at most $h/2$ points of $P$ in one coset. Each input coset is missing at least $h/2$ points. Every other pair is missing fewer than $h$ points in total, so sums onto a full coset. Thus at least $s$ cosets are full and their images plus $2\bar A$ miss the target.

In the first alternative Kneser gives $|\bar A|\le s+1$, as the projected sum contains zero and every proper divisor of $D$ divides $t$. In the second let $L$ be the images of the full cosets. If $|\bar A|\ge s+2$, then $L+2\bar A$ must have a nontrivial period, since the aperiodic bound is at least $s+2(s+1)=D$. This leaves $D=8$ with $0\notin L$. A period of index two is impossible by generation. At index four, $\bar A$ projects to at most two classes, since otherwise its double projects onto everything. Thus $`\bar A=\{0,4,u,u+4\}`$ with $u$ odd. The target is four modulo eight, so $`\bar P=\{0,u,u+4\}`$.

Here the deficient coset is the zero coset $H$, the period of $3P$. Write $B_0=B\cap H$, $C_0=C\cap H$. We have $P\cap H=B_0+C_0$, of size at most $h/2$, while

```math
|B_0|+|C_0|\gt (16/Q-2)h\ge(66/79)h\gt 5h/6 .
```

Kneser in $H$ gives a period of size greater than $h/3$, hence of size $h/2$. Therefore $P\cap H$ is a subgroup of size $h/2$, since it contains zero. But any sum of three members of $P$ landing in $H$ uses only $P\cap H$, by reducing modulo four. This contradicts $H\subseteq3P$. Thus in all cases $|\bar A|=s+1$. We have $\bar A=\bar P$ and $3\bar A$ misses. By minimality $d=D$ and $h=1$.

Now suppose $2D\ge(s+1)Q$. The total deficit is below $h$, so $P$ fills all its occupied cosets. If $|A|=(s+1)h$, then $\bar A=\bar P$ and again $h=1$. With more points, $d\ge3(s+1)h+2$ by aperiodicity of $3A$, so $D>3s+3$. By (3) these choices are

```math
(s,D)=(1,8),(2,11),(3,13),(4,16),(5,19),(6,22),(7,25),(9,31),
```

possibly fewer for II and III. Consider $\bar P+2\bar A$, which misses the target. A proper period can only have index eight at sixteen or eleven at twenty-two. At these indices the projection of $\bar P$ has at least three or four elements respectively. Kneser in the quotient then forces the projected $\bar A$ to have at most three or four respectively. Thus their images coincide and three copies still miss in this smaller order, contrary to minimality.

In the aperiodic case $|\bar P|+2(|\bar A|-1)\le D-1$. We have $|\bar P|\ge s+1$ and $|\bar A|\ge s+2$, and $D\le3s+5$, so $|\bar A|=s+2$. If $\bar A=\bar P$, then $d=D$ by minimality, $D=3s+5$ and $|A|=s+2$. This is already one of the ordinary cases in (3) with $s$ increased by one. Otherwise $`\bar A=\bar P\cup\{e\}`$ with $e\notin\bar P$. For $h=1$ the same ordinary case applies. For $h>1$ only $3e$ can give the target modulo $D$, and it must do so by minimality. If $v$ lifts of $e$ occur in $A$, then

```math
3((s+1)h+v-1)+2\le Dh .
```

Hence $v/h\le1/2$ for $D=3s+4$, and $v/h\le3/4$ for $D=3s+5$ by integrality, checking $h=2,3$ separately. These are the additional cases tested in order $D$.

## 3. The residue certificate

[The checker](middle.py) uses [a small exact linear solver](linear.py). Run `python3 middle.py` with assertions enabled. Here is the algorithm and its mathematical justification.

### Enumerating the supports

For the ordinary cases enumerate (3) with $D\nmid420$, and test generating supports of size $s+1$ in order $D$ with zero present and $3A$ aperiodic and missing a nonzero target divisible by $\gcd(420,D)$. The order 22 cases set aside in II and III project to failures in order eleven and hence are excluded by minimality.

Each ordinary order has at most two distinct prime factors. A generating support containing zero has an ordered pair of unit difference. Indeed for two primes, if no letter is a unit, take letters nonzero modulo the first and second primes respectively. Translate and rescale a pair to $0,1$, minimizing the transformed target $T$ over the choices of pair. Translation by $-b$ changes the target by $-3b$ before scaling. Necessarily $4\le T\le(D+3)/2$ by reversing the pair.

The function `failures` grows this transformed support, maintaining the mask of residues $T-i$ for chosen letters $i$. When adding $j$, remove all candidates $k$ with $j+k$ in the updated mask. Remove $k$ also if $j+2k=T$, if $3k=T$, or if the pair $j,k$ in either order would give a smaller transformed target. The initial mask and exclusions use both $0,1$. These tests remove no required example. At a leaf check aperiodicity by testing shifts $D/p$ for primes $p\mid D$. Translate each possible original zero back to zero and keep one representative up to unit scaling.

In the additional cases translate the special letter $e$ to zero. Since only $3e$ gives the target, the other $s+1$ letters have no sum of one, two or three terms equal to zero, with repetitions allowed. The function `extra` enumerates them by these same exclusions, checks generation and restores each possible zero and its target up to unit scaling.

### Constraints in a candidate support

Use (2) in the order being tested. Extend both $\alpha,W$ by one off the support. For nonzero letters $i,j$ use

```math
\alpha_{i+j}\le\alpha_i+\alpha_j,\qquad W_{i+j}\le W_i+W_j.
\tag{4}
```

The first follows by closure. For the second add the occupied sets in the two classes as sets of integers. Their sum has size at least the sum of their sizes minus one and at most one class unit can fall above the cutoff. In an additional case put $f=4$ at eight and eleven, $f=2$ otherwise. At most a fraction $1-1/f$ of the lifts is used, so $fW_e\ge1+(f-1)\alpha_e$.

Split into $\lambda<1/2$ and $\lambda\ge1/2$. In the former case relax the strict inequality to a weak one, retaining for each tested word giving the target residue the necessary condition

```math
\sum\alpha_i+2\lambda\ge x .
\tag{5}
```

Indeed the remaining multiple would otherwise be present by [the dense multiples argument](RANGE.md). We take words of nonzero letters up to length eight for $m\le6$, five for $7\le m\le10$ and four for larger supports. For the exceptions retained in Lemma 2 test just the second case $\lambda\ge1/2$.

In either case a further test is available for words of length four giving the target. Write $H_i=W_i-\alpha_i$ on the nonzero letters. Over the word put $w=\sum W_i$ and $H'=\sum H_i$, counting repetitions. Split the word into two pairs. If both pair intervals have length $2-\alpha_i-\alpha_j>H'$, then every integer in the target class in

```math
(w,4-H')
```

with positive margins is represented. This is the two-part interval argument in [Section 3 of the third band](THREE.md). It gives a contradiction if $w<x$ and either $4-H'>x$ or $4-H'-w>\lambda$. We use this test only after verifying $\lambda<1$, so in the second alternative we can subtract copies of the least positive multiple of the order in $S$, of size at most $\lambda$ in the limit.

The function `width` tests the alternatives that could prevent the contradiction. It separately rules out $w\ge x$, the conjunction $4-H'\le x$ and $4-H'-w\le\lambda$, and failure of either pair length inequality. The two pair tests use $H'=\sum W_i-\sum\alpha_i$ and cancel the $\alpha$ terms of the tested pair.

### Exact arithmetic

The solver tests whether the weak inequalities together with nonnegativity imply that $\sum W_i$ is at least $m-d/Q$, contradicting (2). It works with rows $gB=h-v\cdot N$, where $g>0$, $B$ is a basic variable and $N$ lists the nonbasic variables. Apart from the last row, all variables are nonnegative. Initially the basic variables are slacks and the last row has $B=-\sum W_i$. The last coefficient vector stays nonnegative, so $-h/g$ there is a lower bound on the objective.

If a constraint has $h<0$ and no negative coefficient it is impossible. Otherwise solve it for a variable with negative coefficient, exchanging this variable with the basic variable in that row, and substitute into every other row. The choice minimizes the ratio of the objective coefficient to the absolute pivot coefficient. In detail if the chosen equation is $aB=b-v\cdot N$ with $v_j=-p<0$, its new form is $pN_j=-b+aB+\sum_{i\ne j}v_iN_i$. In another row multiply by $p$, adding its old coefficient at $j$ times $b$ to the scaled constant and adjusting coefficients by this equation. The implementation divides rows only by common positive factors. All operations after clearing denominators use integers. A failed search or a pivot limit cannot certify a case.

| Cut | Ordinary | Additional | Branches needing the word test | Set aside including reductions to smaller order |
| --- | ---: | ---: | ---: | ---: |
| I | 263 | 33 | 12 | 0 |
| II | 192 | 23 | 10 | 5 |
| III | 192 | 23 | 12 | 6 |

This proves Lemma 2.

## 4. What the exceptions contribute

This section concerns II and III. Here use $t$ as the unit, rescaling $\alpha_i$ and $\lambda$ accordingly. Suppose the actual cutoff ratio tends to $c\in[2/7,3/10]$ in II or $c\in[3/10,1/3]$ in III. For an exceptional support of Lemma 2 of order $d$, the count in $S$ through the actual cutoff, divided by $t$, has upper limit at most

```math
V_d(c)=\frac1d\sum_{i=0}^{d-1}\left(c-\frac i{d-1}\right)_+ .
\tag{6}
```

The corresponding lower bound for $F(N,t)/t$ holds whenever $d\nmid t$. Indeed take the multiples of $d$ and class $-it$ above $it/(d-1)$ for the positive indices with positive contribution. The indices in a representation of $t$ must sum to at least $d-1$.

Write $a_i$ for the rescaled $\alpha_i$ through the crossing cutoff and $L$ for the rescaled $\lambda$. We have

```math
\sum_{i=1}^{m-1}a_i+L\lt mc_*-dz,\qquad L\lt c_*/2 .
\tag{7}
```

All multiples above $2L$ by a positive margin are present. Consequently at least $\min(L,c-L)$ of deficit remains in class zero at the actual cutoff, counting in class units as before. A word giving $-1$ using any available members, even above the crossing, has cost at least $1-2L$.

In any one class $i$ with $ji=-1$ in the group and $j\ge3$, the mass in class units at the actual cutoff is bounded by

```math
\max(1/j-a_i,c-1/j)
\tag{8}
```

when nonempty and $i$ occurred at the crossing. Translate the class and divide by the order, then use [ChanTinPing, Lemma 4.4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). The lower endpoint $a_i$ remains valid at either cutoff since a later addition cannot reduce the minimum.

### Eleven

Always $L<67/440$. Five twos give $a_2\ge(1-2L)/5$. For $m=4$, two twos and two threes give $a_2+a_3\ge1/2-L$. Using (7) for $m=3,4$ therefore gives

```math
a_1\lt 13/110,\qquad a_1\ge(1-2L)/10 .
\tag{9}
```

No new class $v\ge4$ appears at the actual cutoff. Indeed write $\gamma$ for the position of such a point, with $`c_*\le\gamma\le1/3`$. If $v=5$, take two copies. For $7\le v\le10$ take one copy with $10-v$ ones. In each case the cost is below $1-2L$ by (9).

For $v=4$ take two copies and for $v=6$ take one. The missing remainder has class two or four respectively. In class one through the crossing, its deficit $W$ in the current class units satisfies $W<13/110$ by the same argument as for $a_1$ in (9), using (2) to include holes. Its holes above $a_1$ have mass $H=W-a_1<1/20$. Two copies therefore cover the interior of $`(2W,2c_*-2H)`$ with fixed margins, by reflection. Indeed $`c_*-a_1>2H`$. For $v=4$ the remainder $1-2\gamma$ lies strictly inside. For $v=6$ half the remainder $(1-\gamma)/2$ lies strictly inside, so two such pairs give the remainder, splitting it into two integers in class two within bounded distance of half. This excludes both cases.

By (8) at ten and five terms, classes one and two contribute at most $c-1/10$ and $c-1/5$. The latter uses $a_2\ge(1-2L)/5$ and $c\ge2/7$. These bounds already suffice if class three is absent. If class three occurs, write $b_3$ for its minimum at the actual cutoff. We have $a_2+b_3\ge1/2-L$ and $3b_3+a_1\ge1-2L$. If $2L\le c$, the total deficit of the four classes is at least $1/10+a_2+b_3+L\ge3/5$. If $2L>c$, then $b_3\ge(1-2L-a_1)/3>L$, so the contribution of class three is bounded by the deficit $c-L$ available in class zero. Either way the count in class units is at most $\max(3c-3/10,4c-3/5)$ as asserted.

### Thirteen

Here $m=4$ in III. The prime-order minimum bound (3) of [the fourth band](FOUR.md) gives $`\sum a_i\ge 3c_*/2`$. Thus (7) implies $L<23/440$ and $\sum a_i+L<28/55$. Each $a_i\ge i(1-2L)/12$ by repetition. Hence $a_1<61/660$ and $a_2<29/165$. A new point in class five with two copies and a two, in class six with two copies, or in any higher class $v$ with one copy and $12-v$ ones would have cost below $1-2L$. Only a four is possible, with minimum at least $(1-2L)/3$ by tripling. Thus the extra contribution is at most $2L/3$, covered by the deficit $L$ in class zero. In each original nonzero class apply (8) with $j=12/i$. The bounds on $a_i$ and $L$ give $1/j-a_i\le c-1/j$ throughout. This proves (6).

## 5. Small elements at cut I

For the rest of the proof we work at I, using $t/20$ as the unit. The target is $X=20$, the cutoff $C=79/14$ and $U=X-3C=43/14$. Let $f(y)$ count the monoid through $y$ in the limit in these units, and be zero for $y\le0$. Write $a$ for the limiting least positive member. We have $f(C)>1$. By Lemma 2 we have threefold coverage in every bounded order.

For any $0<y\le C$,

```math
f(y)\le\max(\phi_X(y),\phi_U(y)/8),\qquad
\phi_T(y)=\max_{j\ge1}\frac{2jy-T}{j(j+1)} .
\tag{10}
```

For positive mass the prefix gcd $g$ is bounded. When $g\mid t$, this is [the prefix estimate](RANGE.md). Otherwise $g\ge8$. Choose three representatives through the full cutoff giving the target modulo $g$, and apply the prefix estimate to the remaining target, divisible by $g$ and of size at least $U$. This also shows that $f(y)>\phi_U(y)/8$ forces $g\mid t$.

Here is the interval calculation in [middle-windows.py](middle-windows.py). It is a shorter version of [the fourth-band calculation](FOUR.md), Section 5. Let $b$ be the limiting position of actual monoid members with $0<b_0\le b\le B$. We use $a\ge a_0$ and

```math
n=\lceil(C-a_0)/b_0\rceil,\quad y_i=C-ib_0,\quad z_i=(C-ib)_+,\quad
R_i=f(z_i)-f(z_i-b)\quad(0\le i\lt n).
```

These are residue counts modulo the selected member, so $R_0\ge\cdots\ge R_{n-1}\ge0$. They sum to $f(C)>1$. For nonnegative integer coefficients $c_i$ with $J=\sum c_i\ge2$ and $\sum c_i y_i\le X+b_0$, we have

```math
\sum c_iR_i\le B
\tag{11}
```

unless there is an obstruction in a bounded order $d\nmid t$ by (4) and (5) of [the fourth band](FOUR.md). The supports through $z_i$ for the active indices $c_i>0$ would have sizes $p_i+1$ with their sum, using the indicated multiplicities, aperiodic and omitting the target. In this case

```math
2+\sum c_i p_i\le d,\qquad
\sum c_iR_i\le B(1+(J-2)/d).
\tag{12}
```

A zero threshold retains zero. For a sharp budget trim positive nonfull thresholds by $o(t)$ as needed, retaining all full copies. Three full copies alone have slack. No obstruction is possible with three full copies by Lemma 2, so in particular $R_0\le B/3$.

### Support bounds

Use current bounds $L_i\le R_i\le H_i$, with positive lower bounds strict. Put

```math
m_i=\max\left(\sum_{j\ge i}L_j,1-\sum_{j\lt i}H_j\right),\quad
s_i=y_i-a_0,\quad w_i=\min(B,s_i).
```

When $m_i>0$ we have $f(z_i)>m_i$. We also have $f(z_i)\le s_i$ and $R_i\le w_i$ by lengths. For an active summand in an obstruction, by counting within each class in these two intervals,

```math
p_i\ge\lfloor d\sigma_i\rfloor,\qquad
\sigma_i=\max(m_i/s_i,L_i/w_i).
\tag{13}
```

We can require $p_i\ge1$ if $m_i\ge\phi_U(y_i)/8$, by (10). When $m_i>0$, also require

```math
(2+p_i)y_i\gt 2dm_i+\max(2a_0,\min(U,y_i))
\tag{14}
```

unless there exists an integer $h$ with

```math
3\le h\le p_i,\quad h\mid d,\quad d/h\nmid420,\quad
h\lfloor(p_i+2)/h\rfloor\le p_i .
```

Indeed use the proof of (10)–(11) of [the third band](THREE.md) at height $z_i$, then increase the height to $y_i$. The nonzero minima sum to at least $p_iz_i/2$ unless such a period is possible. The missing mass of multiples in class units is at least $a_0$ and at least $\min(z_i,U)/2$, since three full representatives leave a multiple of size at least $U$. These are tests only on active summands.

For $8\le d<45$ with $d\nmid420$, start at the lower bounds in (13) and from the gcd test. Increase the candidate $p_i$ until the period is possible or (14) holds when required, stopping also at $d$ which rules out (12). For the tail $d\ge45$, (13) suffices to exclude (12) if

```math
45\left(\sum c_i\sigma_i-1\right)>J-2 .
```

If an obstruction has not been excluded, increase the right side of (11) as in (12), using the first possible order, or 45 if none smaller remains.

### The check

Run `python3 middle-windows.py` with assertions enabled. [The program](middle-windows.py) uses integers in units of $1/5040000$. It rounds upper bounds up and lower bounds down. For (10) the maximizing index is $\lceil T/y\rceil$. The function `rows` selects admissible coefficient vectors of length at most seven counting repetitions. We do not need all admissible vectors.

The initial lower bounds are zero and upper bounds are $\min(w_i,B/3)$. The function `verify` enforces monotonicity and compares $m_i$ with the upper bounds on $f(z_i)$. It uses these upper bounds minus the sum of later lower bounds to bound $R_i$ above. It bounds $R_i$ below by one minus all the other upper bounds. For a row with right side $K$ after any increase, substitute lower bounds into the row, optionally replacing a consecutive group ending at $i$ by $R_i$ using monotonicity. This gives upper bounds on $R_i$. It also subtracts one or two copies of $\sum R_i>1$ to give

```math
\sum (c_i-k)R_i\lt K-k,\qquad k=1,2 .
```

Substitute the appropriate lower or upper bounds to minimize the left side. This either contradicts the inequality or bounds each term by the remaining slack. At any stage an empty interval, an insufficient total upper bound or a contradiction to one of these inequalities discharges the box. If necessary split a longest remaining coordinate at a grid point, assigning equality to the lower half. An unresolved box fails the check.

| Choice of $b$ | Range | Lower bound $a_0$ | Intervals | Boxes |
| --- | --- | --- | ---: | ---: |
| Any member | $[1,3/2]$ | 0 | 31 | 305 |
| Least member | $[3/4,1]$ | $b_0$ | 15 | 119 |
| Least member | $[3/2,23/14]$ | $b_0$ | 2 | 6 |

The first line forces $a>1/2$ by taking multiples, also when $a=0$ by taking the first multiple at least one. Doubling excludes $1/2<a\le3/4$. The three lines therefore give $a>23/14$.

## 6. Two longer prefixes

For $23/14\le a\le18/7$, use the least member as modulus. Set $\rho'=f(C)>1$, $w=f(C-a)$, $v=f(C-2a)$, $R=\rho'-w$ and $T=w-v$. Three full copies and one copy through $C-a$ are admissible as $4C-a\le X+a$. By Lemma 2,

```math
3R+T\le a,\qquad 2w>3-a+v .
\tag{15}
```

Throughout this range the mass of the shorter prefix divided by its available length is at least

```math
\frac{w}{C-2a}\gt\frac{3-a}{2(C-2a)}\ge\frac{19}{66}.
```

Both supports in any bounded order $d\nmid t$ therefore have size minus one at least $\lfloor19d/66\rfloor$. Since $5\lfloor19d/66\rfloor+2>d$ for $d\ge8$, (12) gives the following rows without a loss. The weights are those of [supplement S4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=13).

- Through $a=115/56$ use $R+4T\le a$ since $5C-4a\le X+a$. Together with (15) this gives $\rho'\le5(a+v)/11$. For $a\ge C/3$ we have $v=0$. Below $C/3$, (10) at $C-2a\le33/14$ gives $v\le 13/50$. Either way $a+v\le11/5$, a contradiction.
- For $115/56\le a\le7/3$ we have $v=0$. Use $2R+3T\le a$ since $5C-3a\le X+a$. Twice this row plus (15) gives $7\rho'\le3a$, impossible.

For $a\ge18/7$ the four full copies themselves fit. Thus $4R\le a$ with $R=f(C)-f(C-a)$, again by Lemma 2. Through $C/2$ the seven-term endpoint estimate on $[a,C-a]$ gives $w\le20/7-a$ since $C<40/7$. Thus $\rho'\le20/7-3a/4<1$. From $C/2$ to four, $w=0$ suffices. For $a\ge4$ apply the four-term endpoint estimate at center five to the whole positive part, giving $\rho'\le\max(5-a,C-5)\le1$.

## 7. The final interval

It remains that $7/3\le a\le18/7$. Here (15) gives $w>(3-a)/2$. We have reached the hypotheses of [ChanTinPing's supplement S4, Section 2, equations (3)–(5) and the parity argument](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=13). The rest of that argument is independent of the least nondivisor. We include the details of the application to limiting counts.

The positive prefix through $C-a$ has span $L\le C-2a$ and difference gcd $g\le2$, since $L<3w$. By [Lev's interval theorem as in the range proof](RANGE.md), take $1\le\kappa\le L/(gw)$ and put

```math
B=\kappa(2L-(\kappa+1)gw),\qquad h=a+L .
```

Sums of $j\ge2\kappa$ elements cover the interior of $[ja+B,jh-B]$ with positive margins in the residue of $j$ times the least member modulo $g$.

For $g=1$, if $\kappa=2$ the sevenfold interval contains 20 strictly, since the left endpoint is below $2a+4C-9<20$ and the right is at least $7a+12w>20$. Thus $\kappa=1$. The left endpoint for seven is still below 20 and the right endpoint for eight is above 20, using $w>(3-a)/2$. Therefore

```math
7a+5L+2w\le20,\qquad 8a+2L-2w\ge20.
\tag{16}
```

These imply $7w\le13a-30$, hence $a>27/11$. We have $w\le5/14$, using this inequality up to $5/2$ and the seven-term endpoint estimate $w\le20/7-a$ thereafter.

An upper point $b$ above $C-a$ cannot be in either of the open intervals

```math
\left(\frac{20-5h+B}2,\frac{20-5a-B}2\right),\qquad
(20-6h+B,20-6a-B),
```

by using two copies with five lower terms or one copy with six. These intervals cover from $C-a$ to $61/14$, ignoring endpoints of zero mass. Indeed $5h-B+2(C-a)\ge3a+5w+2C>20$ and $12h-5a-3B\ge7a+12w>20$. By (16) the right end of the second is at least $12-16a/5+14w/5>61/14$. The four-term endpoint bound on $[61/14,C]$ now gives mass at most $9/14$, contradicting $w\le5/14$ and $\rho'>1$.

For $g=2$, $\kappa=1$ and $B\le37/7-2a$. If the least member is even, the sevenfold interval reaches the even target with room since $7a+B<20$ and $7h-B\ge7a+14w>20$. Otherwise every even upper point below $61/14$ is excluded by six lower terms. Indeed $6a+B\le109/7<20-61/14$ and $6h-B\ge6a+12w>18$. Divide the surviving even points by two and apply the four-term endpoint bound. Their mass is at most $9/28$.

For odd upper points the forbidden intervals from $j$ lower terms and $6-j$ copies of the upper point have endpoints

```math
\frac{20-jh+B}{6-j},\qquad \frac{20-ja-B}{6-j},\qquad j=3,4,5 .
```

The left endpoints are at most $11/3,4,5$ respectively by $jh-B\ge ja+2jw$. The first and last right endpoints are at least four and seven by the bound on $B$. The possible gap from the second to the third has length at most

```math
(10-3a-2L-6w)_+\le(2a-5)_+
```

by $L\ge2w$. Thus odd upper points at or above $11/3$ have mass at most $(2a-5)_+/2$. For the remaining ones the interval $[C-a,11/3]$ has both endpoints within $1/3$ of $10/3$. Translate the odd class and divide by two, then apply the six-term endpoint bound at that center, giving mass at most $1/6$. In total

```math
\rho'\le(C-2a)/2+9/28+1/6+(2a-5)_+/2\le41/42.
```

This final contradiction proves Theorem 1.
