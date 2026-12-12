# All limits from two sevenths through one third

Let $F(N,t)$ be the maximum size of a subset of $[1,N]$ having no subset of sum $t$. Suppose $t\to\infty$ and $N/t\to c$. Define

```math
B(c)=
\begin{cases}
\max(3/56,c-27/110)&2/7\le c\le3/10,
\\ \max(3/55,c-1/4)&3/10\le c\le1/3,
\end{cases}
\qquad
V_d(c)=\frac1d\sum_{i=0}^{d-1}\left(c-\frac{i}{d-1}\right)_+.
```

**Theorem.** For $2/7\le c\le1/3$ and $420\mid t$ we have

```math
\frac{F(N,t)}t=
\max\big(\{B(c)\}\cup\{V_d(c): d\in\{11,13\},\ d\nmid t\}\big)+o(1).
\tag{1}
```

The condition on $d$ is evaluated at each target. At $c=67/220$ even targets with **the same** least nondivisor eight can give three different limits. In order of decreasing value these are $34/605$ if $11\nmid t$, $79/1430$ if $11\mid t$ and $13\nmid t$, and $3/55$ if $143\mid t$. Each pattern occurs infinitely often by the Chinese remainder theorem.

Equations (1) here and in [the first crossing](MIDDLE.md), together with [the small nondivisors](THREE.md), [the outer quarters](FOUR.md) and reflection, give finite lists of all limits in [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15) for $0<c\le1/3$ and $2/3\le c<1$. For reflection replace $c\le1/2$ by $1-c$ and add $1/2-c$ to each limit.

The function $B$, its constructions and the limit as the least nondivisor tends to infinity are due to ChanTinPing. We use the [main paper](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf) and [supplement S5 and S6](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=15). In particular the choices of crossings, adjustable modulus, and the final arguments with two or three layers are from there. The issue here is to handle the bounded orders even when they persist along the entire sequence. We use [the residue reduction](MIDDLE.md) and supply the additional bounds needed for the small members, the gap and the early mass. Sections 5 and 6 give the details of the application of S5 and S6, including the constants for both cuts.

## 1. The two cuts

For the lower bound take the integers up to $N$ in the union over $j\ge1$ of

```math
\left(\frac{jt}{s+1},\frac{jt}{s}\right),\qquad s=7,\ 10\ \text{or}\ 3,
```

using one $s$ at a time. In a sum equal to $t$ the sum of the indices would lie strictly between $s$ and $s+1$. Counting the intervals gives $B(c)$ by choosing the best $s$ on each piece. The lower bounds $V_d$ are [the modular constructions in Section 4](MIDDLE.md).

For the upper bound take a sequence with fixed positive excess over the maximum in (1). Transfer to an additive monoid $S$ missing $t$, losing $o(t)$ members through $N$, as in [the critical proof](PROOF.md). Use these two rows from [Section 1 of the first crossing](MIDDLE.md), measuring lengths and counts in units of $zt$.

| Cut | Range | $`c_*`$ | $z$ | Target $X$ | Cutoff $C$ |
| --- | --- | --- | --- | --- | --- |
| II | $[2/7,3/10]$ | $921/3080$ | $3/56$ | $56/3$ | $307/55$ |
| III | $[3/10,1/3]$ | $67/220$ | $3/55$ | $55/3$ | $67/12$ |

Pass to subsequences to take limits and fix bounded data. Let $f(y)$ count the positive members through $y$ in these units in the limit, with $f(y)=0$ for $y\le0$. Write $a$ for the limiting least positive member. By monotonicity and the unit Lipschitz bound, moving the cutoff to $`\lfloor c_*t\rfloor`$ gives $\rho=f(C)>1$. Indeed $`B(c)=z+(c-c_*)_+`$ on each row. The gcd through this cutoff is one, as shown in the first crossing proof.

In **every bounded order** the support through $C$, including zero, reaches the target residue in three summands. Otherwise [Lemma 2 and Section 4](MIDDLE.md) give the upper bound $V_{11}$ or $V_{13}$ at the **original** cutoff with the relevant order not dividing $t$. This contradicts the excess.

We use the following interval observation throughout. In a fixed residue modulo $d$, measure the missing mass in an interval by multiplying the scaled count of missing elements of that residue by $d$. This is its hole length. For a list of nonempty sets so measured, the sum misses at most the sum of their hole lengths in the sum of the intervals, in its own residue. This follows from the integer sumset bound, absorbing rounding in the limit. Split the list in two. If the two interval lengths each exceed the total hole length $H$, then the sum covers all points of its residue in the sum interval trimmed by $H$ at each end, with any fixed positive extra margin. Indeed reflection in the desired sum gives overlap greater than $H$. This argument also applies when sets repeat. An interval of coverage of width greater than $b$ can be used up to any target above its lower end by a positive margin if we can pad with a positive member divisible by $d$ of limiting length at most $b$. Take the least number of subtractions needed to enter a slightly smaller interval.

## 2. Small supports at the full cutoff

Suppose $d\nmid t$, and the full support $A$ in order $d$ is aperiodic and omits the target. In particular $d\nmid420$. We need these lower bounds.

| $d$ | 8, 9 | 11, 13 | 16, 17 | 18, 19 |
| --- | ---: | ---: | ---: | ---: |
| $\lvert A\rvert-1$ at least | 3 | 4 | 5 | 6 |

For this section only use the cutoff as unit. Then $x=X/C\ge220/67$ and the mass exceeds $r=12/67$. Put $m=|A|$, and let $\alpha_i$ be the minimum in class $i$, taking zero in class zero. Write $W_i$ for one minus the mass in class units, $\lambda=W_0$, $M=\sum\alpha_i$, $Z=\max\alpha_i$, and $U'=\sum_{i\ne0}W_i$ on $A$. We have

```math
(m-1)/2\le M\le U'\lt m-dr-\lambda .
\tag{2}
```

The first inequality is [Section 4 of the third band](THREE.md), equations (10)–(11) and the minimum bound there. No listed order has a divisor $h\ge3$ with $d/h\nmid420$. In the five residual cases listed below we also have $mZ\le2M$, and $m\max_{i\ne0}W_i\le2U'$. To see this, extend either list by one off $A$, resetting $W_0$ to zero. Both lists are subadditive by [Section 2 of the fourth band](FOUR.md). For a list sorted on $A$ as $u_0,\ldots,u_{m-1}$, take the first $i+1$ and first $m-i$ letters. If their sum stays inside $A$, it has size at least $m$ by Kneser in the aperiodic case. A nontrivial period would have index not dividing 420, since the sum contains zero and misses the target. Only period size two at eighteen is possible. When used there $m=6$, so the size is again at least six by counting in the quotient. Thus $u_i+u_{m-1-i}\ge u_{m-1}$ in all uses, as required.

If $\lambda<1/2$, the [dense multiples argument](RANGE.md) and threefold coverage give $x\le3Z+2\lambda$. Test $\lambda<(m+1)/2-dr$ from (2). Generation excludes $m=1$. Among violations of the table only

```math
(m,d)=(3,8),(3,9),(4,11),(4,13),(6,18)
```

survive $x\le3+2\lambda$ when applicable. In the cases at nine, thirteen and eighteen we have $\lambda<1/2$ and $6M/m+2\lambda<x$, impossible. These scalar comparisons and the enumeration below are in [transitions.py](transitions.py).

At eight the target is four. If either nonzero letter is even, two copies give four. If both are odd, threefold coverage gives a pair by parity. Thus $\lambda\ge1/2$, since otherwise $x\le2+2\lambda$. We get

```math
\lambda\lt0.568,\quad U'\lt1.068,\quad U'-M\lt0.068,\quad W_i\lt0.712\quad(i\ne0).
```

Four copies of an odd letter give four. In $[\alpha_i,1]$ each copy has hole length $H_i=W_i-\alpha_i<0.068$. In a two plus two split the shorter interval has length at least $2(1-0.712)>4H_i$. The resulting coverage starts at $4W_i<x$ and has width $4(1-W_i-H_i)>\lambda$. Pad by the least positive multiple of eight in $S$, of limiting length at most $\lambda$, a contradiction.

At eleven, $\lambda\le0.47$ would imply

```math
x\le 3Z+2\lambda\lt1.5(4-11r)+0.5\lambda\lt220/67 .
```

Thus $U'<2.03-\lambda$, $U'-M<0.53-\lambda$, and $W_i\le U'/2<0.78$ for nonzero letters. With three nonzero letters and threefold coverage including zero, the missing target has a word of length $j=3$ or $4$ using **only nonzero letters**. The function `small` checks all triples and all such targets in order eleven. In a balanced split each interval has length at least $0.22\lfloor j/2\rfloor>0.06j$, exceeding the total holes. The resulting coverage starts at $\sum W_i<0.78j<x$ and has width greater than

```math
j\big(1-(2.03-\lambda)/2-(0.53-\lambda)\big)\gt\lambda
```

because $\lambda>0.47$. Again padding gives the target, proving the table.

## 3. Small members

We return to the units of Section 1. We prove $a>5/3$ in II and $a>8/5$ in III. Here are the details for reproducing the finite part of this proof with [transitions.cpp](transitions.cpp).

### The inequalities

Use [Section 5 of the first crossing](MIDDLE.md), with $U=X-3C$. That argument only needs threefold coverage and $420\mid t$ for (10)–(14). In particular we may use

```math
f(y)\le G(y)=\max(\phi_X(y),\phi_U(y)/8),\qquad
\phi_T(y)=\max_{j\ge1}\frac{2jy-T}{j(j+1)}
\qquad(0\lt y\le C).
\tag{3}
```

Take any actual member tending to $b\in[b_0,B]$, where $b_0>0$, and a lower bound $a_0$ on $a$. Use

```math
n=\lceil(C-a_0)/b_0\rceil,\quad y_i=C-ib_0,\quad z_i=(C-ib)_+,\quad
R_i=f(z_i)-f(z_i-b)\quad(0\le i\lt n).
```

The $R_i$ are nonincreasing nonnegative residue counts modulo this member, with sum $\rho>1$. Threefold coverage gives $3R_0\le b$. For nonnegative integer coefficients $c_i$ of sum $J\ge2$ with $\sum c_i y_i\le X+b_0$ use

```math
\sum c_iR_i\le B
\tag{4}
```

unless there is a bounded order $d\nmid t$ dividing the selected integer member, with supports $A_i$ at the active thresholds $z_i$ including zero, such that the indicated sum is aperiodic and misses the target. Each active support is then aperiodic and misses the target. In this case, writing $p_i=|A_i|-1$, we have

```math
\sum c_ip_i+2\le d,\qquad \sum c_iR_i\le B(1+(J-2)/d).
\tag{5}
```

Use zero at a zero threshold. As in the first crossing proof, trim positive nonfull thresholds by $o(t)$ when needed for strictness at integer level. Keep all copies of the full cutoff. Three full copies alone have slack, and the checker uses at most three. Thus $c_0\ge3$ rules out (5). Positive nonfull thresholds are separated by $b>0$, so the supports remain nested.

Take current bounds $L_i\le R_i\le H_i$, with positive lower bounds strict. Write

```math
m_i=\max\left(\sum_{j\ge i} L_j,1-\sum_{j\lt i} H_j\right).
```

If $m_i>0$ then $f(z_i)>m_i$. Let $l(u,v)$ be the length remaining in $[u,v]$ after deleting everything below $a_0$ and any previously proved gaps. Use $s_i=l(a_0,y_i)$ and $w_i=\min(B,l(C-(i+1)B,y_i))$. Then $R_i\le w_i$ and $f(z_i)$ is at most the minimum of

- $s_i$ and $G(y_i)$,
- $G(v)+l(v,y_i)$ at any left endpoint $v$ of a gap with $0<v<y_i$,
- $\max(y_i-X/j,X/j-a_0)$ for $3\le j\le20$, by [ChanTinPing, Lemma 4.4](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf).

For active indices use (13) and (14) of the first crossing proof with these lengths. The capacity ratios $m_i/s_i,L_i/w_i$ still apply since only a bounded number of intervals is used. Zero over zero gives zero. In particular start $p_i$ at least at the floors of $d$ times these ratios, and require $p_i\ge1$ if $m_i>0$ and $m_i\ge\phi_U(y_i)/8$. Also use Section 2 at $i=0$. For $m_i>0$ the paired-prefix argument in [the third band, equation (9)](THREE.md) gives

```math
p_i\ge\min\left(
\left\lfloor\frac{2dm_i}{y_i}\right\rfloor-1,
\min_{\substack{e\mid d,\ e\lt d\\e\nmid420}}
\frac de\left\lfloor\frac{2em_i}{y_i}\right\rfloor\right).
\tag{6}
```

Here an empty inner minimum is ignored. Apply the minimum bound (14) of the first crossing proof by increasing the candidate $p_i$ while $m_i>0$ and

```math
(p_i+2)y_i\le 2dm_i+\max(2a_0,\min(U,y_i)),
```

stopping if some $3\le h\le p_i$ divides $d$ with $d/h\nmid420$ and $h\lfloor(p_i+2)/h\rfloor\le p_i$, or when $p_i=d$ excludes (5).

### Dense windows

Here is an additional exclusion in `support`. Suppose $L_i>0$ and test a candidate $p=p_i>0$. The true window ending at $z_i$ has length $b$, possibly extending below zero. Its occupied mass in the $p+1$ classes is $R_i$. The total hole length, summed over the classes, is less than

```math
H=(p+1)B-dL_i .
```

For $2H<b_0$ every one of these classes has positive mass in the window. Choose an integer $j\ge2$ satisfying

```math
jp+1\ge d,\qquad
j\max\left(\left\lfloor\frac p{d/e}\right\rfloor,
\left\lfloor\frac{eL_i}B\right\rfloor\right)+1\ge e
\quad(e\mid d,\ e\lt d,\ e\nmid420).
\tag{7}
```

Then $jA_i$ reaches the target. Otherwise factor out its period. At a proper index $e$ the two lower bounds on projected size minus one follow by counting lifts and counting the occupied mass in the window. The index cannot divide 420 since the sum contains zero. Thus (7) contradicts Kneser.

If also $j(b_0-2H)>b_0$ and $j(y_i-b_0+H)<X$, take the $j$ classes of such a representation, with repetitions. Their total hole length is at most $jH$. A balanced split has shorter length $\lfloor j/2\rfloor b>jH$ since $jH<(j-1)b/2$. The interval argument in Section 1 gives coverage starting below $X$ and of width at least $j(b-2H)>b$. Padding by the chosen member gives the target. So we may increase $p$ and repeat the test. The program tries only $j<30$.

At eight any nonzero letter reaches four in at most four repetitions. At nine any nonzero letter reaches either possible target, three or six, in at most six repetitions. Thus if $p_i\ge1$ for an active support, these orders are excluded when $\sum_{k\le i}c_k$ is at least four or six respectively.

### Finite enclosure

For $8\le d<80$ with $d\nmid420$, test (5) as above. We can terminate early or treat the whole tail by using $p_i\ge d\sigma_i-1$, with

```math
\sigma_i=\max\left\{m_i/s_i,L_i/w_i,
\min\left(2m_i/y_i-1/40,
\min_{\substack{8\le e\lt40\\ e\nmid420}}
\frac{\lfloor2em_i/y_i\rfloor}{e}\right)\right\}.
```

This follows from (6) by rounding down, losing at most $1/40$ in the ratio for an intermediate order at least 40. If $d(\sum c_i\sigma_i-1)>J-2$, then (5) fails from this $d$ onward. Use the first possible order in the right side of (5), or 80 if only the tail remains.

Run `c++ -O2 -std=c++17 transitions.cpp -o transitions` and `./transitions`. The grid unit is $1/5544000$. Upper bounds round up, lower bounds down. The function `generate` selects rows satisfying the budget with $4\le J\le8$. Use the propagation and bisection in [the first crossing proof, Section 5](MIDDLE.md). In brief, start the upper bounds at $\min(w_i,B/3)$. Apply monotonicity, the prefix upper bounds and the total lower bound. Bound each coordinate in each row by substituting lower bounds elsewhere, also replacing blocks ending at that coordinate by the coordinate itself. Subtract one or two copies of $\sum R_i>1$ from the row and minimize the remaining terms using their bounds of the appropriate sign. Split a widest remaining interval if necessary, keeping equality in the lower piece. A failed exclusion, node limit or depth limit terminates with an error.

In each segment in `verify` the pair gives the right endpoint and an integer $k$. For $k=0$ exclude an arbitrary member in this segment. For $k>0$ assume the least member lies in the segment $[l_0,h_0]$, set $a_0=l_0$ and take $b=ka$. For $k=-1$ the entire segment has already been excluded. Each proved gap $[l,u]$ yields $[l/j,u/j]$ by closure, used for $1\le j\le12$ with endpoints rounded inward. When testing a least member we can also exclude $[l-jl_0,u-jh_0]$ using any of these gaps, by adding $j$ copies of the least member. Use positive nonempty intervals with $1\le j\le10$.

A gap $[l,u]$ with $l\le ju/(j+1)$ implies $a>u/j$ by considering all inverse dilates from $j$ onward. This includes the exclusion of $a=0$ by taking the first multiple reaching $l$.

- In II exclude $[0.82,1.08]$ with $a_0=0$, giving $a>1.08/4$. Then exclude every least member from $0.27$ through $5/3$.
- In III exclude $[1,1.05]$ with $a_0=0$, giving $a>1.05/20$. With this lower bound exclude $[0.96,1]$. The combined gap gives $a>1.05/11$. With that bound exclude $[0.8,0.91]$ and $[0.68,0.75]$. Now $a>0.91/9$. Exclude all least members from there through $1.30$.
- Still in III discard the gaps and assume $a\ge1.30$. With this lower bound exclude successively $[1.38,1.56]$, $[1.34,1.58]$, $[1.60,1.63]$ and $[1.31,1.64]$. Finally exclude least members in $[1.30,1.31]$.

This covers 397 closed intervals, 75 by earlier gaps. The other intervals use 91,012 boxes in total.

## 4. A gap and the mass of the earliest layer

The gap argument adapts [S5, Section 2](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=16) by examining a possible period at the adjustable modulus.

**Gap.** No positive member can have limiting position in $[D,4]$, where

```math
D=(X-4a)/3.
\tag{8}
```

Indeed, such a member $b$ satisfies $b\ge a$ so $b\ge X/7$. Use the cutoff $Y=\min(C,(X+b)/4)\le a+b$. The positive prefix through $Y$ has mass $f(Y)$ in a window $[Y-b,Y]$, and $D_b(Y)=f(Y)-f(Y-b)=f(Y)$. For $Y=C$ four full copies reach in every bounded order by Section 1. At an exact budget equality keep three full copies and trim just the fourth by $o(t)$. Thus $4\rho\le b\le4$, impossible.

For $Y<C$ we have $f(Y)\ge\rho-C+Y>b/4$ since $C-X/4\le1$. Apply (4) to four copies through $Y$, trimming all four identically if needed. In the resulting obstruction (5) write $A$ for the support of size $p+1$. Counting in the window gives $p\ge\lfloor d/4\rfloor$, and $4p+2\le d$. Thus $d=4p+2$ or $4p+3$, with $p\ge2$. The total hole length of the classes in this window is less than

```math
(p+1-d/4)b=
\begin{cases}b/2&d=4p+2,\\ b/4&d=4p+3.\end{cases}
```

This counts the zero class too, whether or not zero itself lies in the window. Each of the classes has positive mass.

By aperiodicity $4A$ misses at most one or two residues respectively, so $5A$ reaches the target. We can choose a five-letter representation with total hole length, counting repetitions, below $2b$. This is immediate for $4p+3$. For $4p+2$ any word with at least two distinct letters works since each occurs at most four times. If there is no such word, every nonzero letter can be the fifth letter, as $4A$ misses only the target. Choose the lesser hole length among two nonzero letters and take the resulting constant word.

Split the word two plus three. The interval observation gives the target since

```math
5(Y-b)+2b\le X\le5Y-2b
```

by $X/7\le b\le4$. This proves (8).

**Consequences.** For $a\ge4$ the four-term endpoint bound gives $\rho\le\max(X/4-a,C-X/4)\le1$. The gap excludes $X/7\le a\le4$ using the least member and $X/10\le a\le2$ by doubling it. Set

```math
w=f(C-a),\quad v=f(C-2a),\quad R=\rho-w,\quad T=w-v .
```

We have $3R\le a$ by threefold coverage. When $4C-2a\le X$, three full copies with one shorter copy give

```math
3R+T\le a,\qquad 2w>3-a-v.
\tag{9}
```

**Earliest layer.** Suppose $a<X/10$. We claim

```math
v>1-a/2.
\tag{10}
```

In this range $4C-3a\le X$, by the lower bounds from Section 3. If $5C-5a<X$, which is possible only in II, (9) applies. Assuming $v\le1-a/2$ gives $w>1-a/4\ge5(C-2a)/18$. Both supports through $C$ and $C-a$ then have size minus one at least $\lfloor5d/18\rfloor$ by capacity. Since $4\lfloor5d/18\rfloor+2>d$ for $d\nmid420$, there is no obstruction to $2R+2T\le a$. This gives (10).

Assume now $5C-5a\ge X$. Suppose $2R+2T>a$, and take the obstruction to this row. Denote the full and shorter supports in order $d$ by $A,B$, of sizes $p+1,q+1$ respectively. Counting in the two windows $[C-a,C]$ and $[C-2a,C-a]$, and using (5), gives

```math
d/2-2\lt p+q\le(d-2)/2 .
```

Consequently $p+q=\lfloor(d-2)/2\rfloor$. Also $w>1-a/3\ge 2(C-2a)/11$ gives $q\ge\lfloor2d/11\rfloor$. At eight and nine we have $p\ge3$ by Section 2, impossible. Thus $q\ge2$.

The total hole length in the two windows, using the classes of $A$ and $B$ respectively, is below $(p+q+2-d/2)a$, which is $a$ for even $d$ and $a/2$ for odd $d$. Again every class used has positive mass. The aperiodic $2A+2B$ misses at most one or two residues respectively, so $2A+3B$ reaches. We can arrange total hole length below $2a$ counting repetitions. For odd $d$ even three times the total suffices. For even $d$ it suffices to have two distinct letters among the three from $B$, since no class in its own window is then used more than twice. Otherwise every nonzero letter of $B$ can be the fifth letter. Choose the lesser hole length among two of them, so three times this hole length is at most twice the total in the shorter window.

Now the two plus three split gives the target since

```math
5C-8a+2a\le X\le5C-3a-2a
```

by Section 3 and the case assumption. This proves $2R+2T\le a$, hence (10).

## 5. Two layers

Here we give the last two-layer argument of [S5, Section 2, and S6, Section 0.8](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=16) in the present notation. Let $2<a<X/7$. We have $v=0$, so (9) yields $w>(3-a)/2\ge0.30(C-2a)$. Thus the two supports have size minus one at least $\lfloor0.30d\rfloor$, and $5\lfloor0.30d\rfloor+2>d$ for $d\ge8$. We obtain $R+4T\le a$ since $5C-5a\le X$. Twice this row plus three times (9) gives $11\rho\le5a$, so $a>11/5$.

The positive prefix $P$ through $C-a$ is in $[a,D]$ by (8), since $D<C-a<4$. The rest of the counted points are in $[4,C]$. By the seven-term endpoint bound on $P$,

```math
(3-a)/2\lt w\le\max(X/7-a,D-X/7)=4(X/7-a)/3.
```

Therefore $a<(8X/7-9)/5$, which is $37/15$ in II and $251/105$ in III.

Write $L$ for the limiting span of $P$ and $g$ for its difference gcd. Since $gw\le L\le D-a<3w$, $g\le2$. We use [Lev's interval theorem as in the range proof](RANGE.md). For some integer $1\le\kappa\le L/(gw)$, set

```math
h=a+L,\qquad B=\kappa(2L-(\kappa+1)gw).
\tag{11}
```

The sum $jP$ covers the interior of $[ja+B,jh-B]$ with fixed margins in the residue of $j$ times the least member modulo $g$ for $j>2\kappa$. This also holds for a full progression with $\kappa=1$.

- If $g=1$ and $\kappa=2$, seven terms suffice. The left end is below $6a+4D-9<X$ and the right is at least $7a+12w>X$.
- If $g=\kappa=1$, the seven-term left end is below $6a+2D-3<X$ and the eight-term right end is at least $8a+8w>X$. The seven-term right end is at least $7a+7w$, so we must have $a<2X/7-3$. Avoiding both intervals requires

```math
7a+5L+2w\le X,\qquad 8a+2L-2w\ge X .
```

These imply $7w\le13a-3X/2$ and hence $a>(X+7)/11\ge2X/7-3$, impossible.

- If $g=2$ and the least member is even, seven terms reach the even target. The left end is below $7a+2D-6<X$ and the right is at least $7a+14w>X$. For an odd least member with $a\le9/4$ use eight terms, since $8a+2D-6<X$ and $8a+16w>X$.
- For $g=2$, odd least member and $a\ge9/4$, the five-term interval in the odd class has left end below $5a+2D-6<X-C$ and right end at least $5a+10w>15>X-4$. Thus every upper point must be even. Divide by two and use the four-term endpoint bound. The total mass is at most

```math
(D-a)/2+\max(X/4-4,C-X/4)/2\lt1.
```

This completes the two-layer case. The scalar comparisons here and in Sections 4 and 6 are included in `endpoints` of [transitions.py](transitions.py), using the endpoints of the indicated intervals for affine functions. For the two floor inequalities used in Sections 4 and 5 it suffices to test $d<100$, since dropping each floor by one suffices above that.

## 6. Three layers

Let $a<X/10$. By (10) the positive prefix $P$ through $C-2a$ has mass $v>1-a/2$. We apply [S5, Sections 3–4, and S6, Section 0.9](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/supplement.pdf#page=17).

### Large values of the least member

First take $a\ge K=(2X-18)/11$, which is $58/33$ in II and $56/33$ in III. Since $C-a<4$, adding the least member to any element of $P$ and using (8) puts that element at most at $D-a$. Doubling puts $P$ in

```math
[a,D/2]\cup[2,D-a].
```

If there are no high points, the ten-term endpoint bound gives $v\le\max(X/10-a,D/2-X/10)\le1-a/2$. Otherwise let $h,H$ be the limiting minimum and maximum of the high points. The low points miss the interior of $[D-H,4-h]$, by adding either extreme, since $H-h\le D-a-2\le4-D$. Counting the remaining lengths, using $H\le D-a$ and $h\ge2$, gives

```math
v\le D-H-a+(D/2+h-4)_++H-h\le D-a-2\le1-a/2.
```

Both are impossible.

### Ten and eleven terms

For $a<K$ write $L,g$ for the span and difference gcd of this $P$. We have $gv\le L\le C-3a<4v$. Use (11) with $v$ in place of $w$. Then $g\le3$, and $\kappa=1$ unless $g=1$. These bounds on the two endpoints of $jP$ put the target strictly inside in the indicated cases. At $g=2,3$ both the number of terms and the target are divisible by $g$.

| $g$ | $\kappa$ | $j$ | Left end at most | Right end at least |
| --- | --- | --- | --- | --- |
| 2 | 1 | 10 | $6a+2C-4$ | $10a+20v$ |
| 3 | 1 | 9 | $6a+2C-6$ | $9a+27v$ |
| 1 | 2 | 10 | $4C-6+a$ | $10a+12v$ |
| 1 | 3 | 10 | $6C-12-2a$ | $10a+16v$ |

These follow by using $L\le C-3a$ at the left, $L\ge gv$ at the right and $v>1-a/2$. For $g=\kappa=1$, the ten-term left end is below $5a+2C-2<X$, while the eleven-term right end is at least $11a+11v>X$. Thus

```math
10a+8L+2v\le X,\qquad 11a+2L-2v\ge X.
\tag{12}
```

Using $L\ge v$ in the first gives $10a+10v\le X$. Eliminating $L$ between the two gives $10v\le34a-3X$. Consequently

```math
(10+3X)/39\lt a\lt(X-10)/5.
```

In III both endpoints equal $5/3$. This leaves only II.

### The three remaining intervals in II

We spell out the final rigidity argument from S5. Set $B=2(L-v)$. For a further point $b$, taking $k$ copies with $j$ points from $P$ rules out

```math
I(j,k)=\left(\frac{X-j(a+L)+B}k,\frac{X-ja-B}k\right).
```

For $j=2$ this follows by reflection with the $L-v$ holes in each copy. Use the chains

```math
I(9,1), I(7,2), I(5,3)
\qquad\text{and}\qquad
I(4,3), I(8,1), I(5,2), I(2,3).
```

Consecutive intervals overlap strictly, and the first starts below $C-2a$. Let $A_1$ be the right end of $I(5,3)$, $A_2$ the left end of $I(4,3)$ and $A_3$ the right end of $I(2,3)$. Thus apart from $P$ the points contributing positive mass are in a middle set $M$ in $[A_1,A_2]$ and a high set $H$ in $[A_3,C]$, in limiting coordinates. We have

```math
\begin{aligned}
A_1&\ge33/10,& A_2&\le34/9,& A_3&\ge76/15,
\\ A_2-A_1&\le2/5,& C-A_3&\le17/33,
\\ v&\le34/195,& L-v&\le1/39,& a+v&\ge24/13.
\end{aligned}
```

For these comparisons run `python3 transitions.py` with assertions enabled. The function `polytope` uses (12), $v\ge1-a/2$ and $L\ge v$. This is bounded by the two bounds on $a$ just proved, now weak, and the first inequality in (12). It intersects every triple of boundary planes, retaining the four feasible vertices. All the tests, including overlap in both directions, are affine and hold at each vertex.

Let $m,u$ denote the masses of $M,H$. Since $v+m+u>1$, we have $m>1-34/195-17/33>31/100$ and $u>1-34/195-2/5>17/40$. Each has fewer than $9/100$ holes within its span. In particular each has difference gcd and Lev parameter one, taking parameter one also for a full interval.

For each of $P,M,H$ trim half its hole length from each end of its span, giving intervals with endpoints $p_\pm,m_\pm,h_\pm$ and lengths $v,m,u$. Four or more copies of one set cover the interior of the corresponding sum of trimmed intervals since the loss at either end in (11) is twice the hole length. Thus $p_+\le X/10$ by (12), $m_+\le X/5$ since $m_-\le34/9-31/100<X/5$, and $h_+\le C$.

Three mixed sums also cover the interiors of the corresponding sums of trimmed intervals.

- For $4M+H$ and $5P+2H$ begin with the interval in $4M$ or $5P$. It is longer than every gap of $H$, so adding $H$ by translations extends the interval by the full span. Repeat for the second copy when needed.
- For $P+2M+2H$ start from two copies of whichever of $M,H$ has fewer holes. Write $\delta_Q$ for the hole length of $Q$. By reflection the endpoint loss is at most $2\min(\delta_M,\delta_H)$, and the covered interval has length at least $2(31/100-9/100)$ up to a vanishing error. This exceeds every remaining gap. Add each further set by translations. The initial loss is at most $(\delta_P+2\delta_M+2\delta_H)/2$, as required.

In all three cases the right endpoint exceeds $X$, using $p_+\ge24/13$, $m_+>33/10+31/100$ and $h_+>76/15+17/40$. The left endpoints must therefore satisfy

```math
4m_-+h_-\ge X,\qquad p_-+2m_-+2h_-\ge X,\qquad 5p_-+2h_-\ge X.
```

Multiply by $2/22,7/22,3/22$ respectively and add. This gives $p_-+m_-+h_-\ge6X/11$. Hence

```math
\rho=v+m+u\le C+3X/10-6X/11=1,
```

the last contradiction. This proves (1).
