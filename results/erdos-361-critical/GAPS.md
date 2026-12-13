# Two windows and a gap in the forbidden-sum problem

This supplement extends [Theorem B of the range proof](RANGE.md) in [Matijasevick, Problem 9.3](https://arxiv.org/pdf/2611.17205v1#page=15). We retain its notation for $F(N,t)$, $q(t)$, $B$ and $V_d$.

**Theorem.** If $t/N\to x\ge7$ as $N\to\infty$, and $k=\lfloor x\rfloor$, then

```math
\frac{F(N,t)}N=\max\left\{B(x),\ \frac1{q(t)},
\ \max_{\substack{d\text{ prime},\ d\le 2(k+3)\\ d\nmid t}} V_d(x)\right\}+o(1).
```

Thus the finite residue recipe in Theorem B gives **all** the limit points for $`0<c\le1/7`$ and $`6/7\le c<1`$, including each endpoint. The extension uses two Apéry windows, one reading the last small element and the other reading the next element. If the first window has too many elements left over at its lower end, the second forces a gap. We then bound the mass on the far side of that gap using repeated sums. The finite inequalities below have [an exact rational certificate](gaps.py).

The [sixth-band supplement](SIX.md) extends the formula to $x\ge6$.

## 1. Setup

Only the upper bound for $`7\le k\le22`$ is new. Pass to a sequence violating it by a fixed margin, and use the transfer in [the integer proof, Section 3](PROOF.md) to get an additive monoid $S$ missing $t$. Throughout, positions and counts are divided by $N$. Write $f(z)$ for the limiting count through $z$ in $[0,1]$ and $\rho=f(1)$. These limits exist on a subsequence by the unit Lipschitz bound on normalized counts up to rounding. We may always pass to further subsequences to fix bounded data or take limits. Use the same letter for an integer cutoff in a subscript and its normalized limit when the meaning is clear.

The case $q(t)\le k+1$ follows directly from (4) of [the range proof](RANGE.md). The gcd through $N$ would be smaller than $q(t)$, hence divide $t$, and $\rho>1/q(t)$ makes the sum in that inequality strictly less than $(q(t)-1)/2$. Put

```math
q=\min(q(t),k+3)\in\{k+2,k+3\},\qquad
r=\max(B(x),1/q),\qquad Q=1/r.
```

Thus $k+1\le Q\le k+3$, every positive integer smaller than $Q$ divides $t$, and $\rho>r$. For later use put

```math
\phi(z)=\max_{j\ge1}\frac{2jz-x}{j(j+1)}\quad(z>0),\qquad \phi(0)=0.
```

The maximum occurs at $j=\lceil x/z\rceil$ by consecutive comparison. For a positive-mass prefix through $z$ with gcd $g$ dividing $t$, the same prefix estimate gives $gf(z)\le\phi(z)\le z^2/(x+7z/8)$. In particular the gcd through $N$ is one. If $g$ does not divide $t$ then $g\ge q$, and counting multiples gives $`f(z)\le (z-a)/q`$, where $a$ is the limiting least positive element.

## 2. A large least element

We exclude $a\ge1/2$. We give the changes needed in [Section 5 of the range proof](RANGE.md). Keep its $b,D,g,v,\kappa,C$, with $g$ now the gcd of differences. To justify the choice of fold count $j$ there, retain the linear term in the bound

```math
2\kappa a+C
\le 2\kappa-\kappa(\kappa+1)g/Q
\le 3Q/(4g)-1/2.
```

Indeed $\kappa<Q/(2g)$ and the quadratic increases through that endpoint. For $g=1$ this gives a strict margin below $x$ since $\kappa<Q/(2g)$ and $3(k+3)/4-1/2\le k$. For $g\ge2$ the round-up costs at most $Q/4$ as before. Hence (9) there holds.

For $v\ge2$ the resulting upper bound on $x$ is

```math
L(v)=Q/v-1+(2-v/Q)(v-7/8).
```

On $[2,Q/2]$ the maximum is at an endpoint. The derivative first increases and then decreases, allowing empty pieces, and is positive at the right endpoint. At $2$ the value is $Q/2+5/4-9/(4Q)<k$. At $Q/2$ it is $3Q/4-5/16<k$ for $k\ge8$. For $k=7$ use $x\ge8-8/Q$ instead. This is larger than $3Q/4-5/16$ throughout $[8,10]$ by concavity and endpoint comparison. For $v<2$ the argument giving (10) there applies unchanged since $x\ge7$. It contradicts $\rho>B(x)$.

## 3. A bounded quotient

Suppose the full support through $N$ projects to $C$ modulo some bounded integer with $kC$ missing the target residue. Reduce by its period and denote the new order by $d$, so $kC$ is aperiodic. We first bound $m=|C|$. The paired prefixes in [Section 3 of the range proof](RANGE.md) give (6) there with $h=k$, namely

```math
ks+2\le D<(s+2)Q/2,\qquad D\ge Q,
```

where $D=d/w$ and $w$ is the order of the period of $k(X+Z)$. Here $1\le s\le3$, since $4k+2\ge3(k+3)$. For $s=1$ use $D\ge Q$ and for $s=2,3$ use $ks+2\ge(s+1)Q/2$. As in that proof the total holes are less than one coset, and $C$ contains at least $s+1$ full cosets. Any further point gives $|kC|\ge k(s+1)w+1$ by Kneser. This exceeds $d$ since $D\le k(s+1)$ by the displayed bounds and integrality (for $s=1$, $k=7,8$ give $D\le14,16$ respectively). Thus $w=1$ by aperiodicity and

```math
m=s+1,\qquad (m-1)k+2\le d<(m+1)Q/2.
\tag{1}
```

We will also use the same analysis with $h=k-1$ when **given** an aperiodic $hC$ missing the target, with $`d< k(k+3)/(k-3)`$, $d<2Q$ and $m\le3$. In that application the multiples of $d$ will already be dense when $m=3$.

### Two classes

For $m=2$ use the two-class argument in the range proof. It gives $d<3Q/2$ and $x<j(2-d/Q)$ with $1\le j<d$ the coefficient taking the nonzero class to the target. If $d$ is composite its largest proper divisor $e$ divides $t$ and $j\le d-e$. For $e\ge4$ we obtain

```math
x<(d-4)(2-d/Q)\le Q-4+4/Q\lt k .
```

The only remaining composite possibility with $d\ge8$ is $9$, for which $j\le6$ and $2-d/Q\le1$. Thus $d$ is prime and $\rho\le V_d(x)$, a contradiction.

### Three and four classes

Here is the finite enumeration. For $h=k$ use (1), and for $h=k-1$ use $m=3$, $2h+2\le d<2Q$ and the extra bound just given. Generate all $m$-element sets $C$ containing zero and generating the group, up to multiplication by a unit. Keep only aperiodic $hC$. Try each missing residue $t$ divisible by $`\gcd(d,\mathop{\mathrm{lcm}}(1,\ldots,\lfloor 2d/(m+1)\rfloor))`$. This loses no cases, by $2d/(m+1)<Q$. The function `support` in [the certificate](gaps.py) implements precisely this enumeration. The support and scalar checks below use only integers and rational numbers.

Let $\lambda$ be $d$ times the normalized number of missing positive multiples of $d$ up to $N$. Write $\alpha_i$ for the limiting minimum in each nonzero class and $M$ for their sum. The class capacities give

```math
M+\lambda\le m-d\rho\lt m-d/(k+3).
\tag{2}
```

Use the term **cost** of a word of residue classes for the sum of their minima. If the word gives a class outside $C$, its cost is at least one by closure. For a class inside $C$ the cost is at least that class's minimum, even if it exceeds one. Once $\lambda<1/2$, a word for the target with cost plus $2\lambda$ strictly below $x$ is impossible by the dense multiples argument of the range proof.

For $m=3$ the enumeration gives the following possibilities, writing just the two nonzero classes.

- For odd $d$ they are $1,2$ or $1,-1$. In the first case $\alpha_1+\alpha_2\ge1$ and $\alpha_2\le 2\alpha_1$. In the second case both minima are at least $1/2$.
- For even $d$ they are $1,-1$ or $1,1+d/2$, with target $d/2$. Again both minima are at least $1/2$.

Thus $M\ge1$, so $\lambda<1/2$ by (2) for $h=k$, and by hypothesis for $h=k-1$. Put $U=3-d/(k+3)$. For odd $d$ and classes $1,2$, use as many twos as possible in the ordinary representative of the target. The cost is at most $(d-1)M/3$ since $\alpha_2\le 2M/3$ and an odd representative is at most $d-2$. For the opposite pair the shorter direction costs at most $\lfloor d/2\rfloor(M-1/2)$. For even $d$ use $d/2$ copies of the cheaper class, costing at most $dM/4$. In the latter case $d/2$ is even for the second pair: if $d/2$ were odd then $2$ and $d/2$ both divide $t$, contrary to $d\nmid t$.

The certificate checks $(d-1)U/3\le k$ and $\lfloor d/2\rfloor(U-1/2)\le k$ in the odd cases, and $dU/4\le k$ in the even cases. Each coefficient of $M$ is at least two. Thus (2) gives cost plus $2\lambda$ strictly below $k$.

For $m=4$ the seven cases are as follows.

1. For $(k,d)=(7,23),(9,29)$ the set of nonzero classes can be $1,2,3$ with target $d-1$. Then $\alpha_1+\alpha_3\ge1$, $\alpha_2\ge1/2$, and $\alpha_3\le\alpha_1+\alpha_2$. Take $k$ threes and one one. The cost is at most $(k-1)M/2+M-1/2$.
2. For $(k,d)=(7,23),(8,27),(9,29)$ the nonzero classes can be $1,2,-1$ with target $-(k+1)$. Then $\alpha_1+\alpha_2\ge1$, $\alpha_{-1}\ge1/2$, and $k+1$ copies of $-1$ cost at most $(k+1)(M-1)$.
3. For $(k,d)=(8,27)$ the nonzero classes can be $1,10,19$ with target $9$ or $18$. All minima are at least $1/2$. Eight ones and either a one or a ten cost at most $9(M-1)$.

In all three rows $M\ge3/2$ and $M+\lambda<17/10$ by (2). Substitution shows $\lambda<1/2$ and cost plus $2\lambda<k$ in each case. This excludes all the bounded quotients described above.

## 4. Two windows

It remains to treat sets with a positive element at or below $N/2$. For $z\in S$ of positive limiting size at most one, again using normalized positions, the Apéry identity of [the range proof, Section 4](RANGE.md) counts the residues through a cutoff $v$ modulo that element by

```math
D_z(v)=f(v)-f(v-z),
```

taking $f$ to be zero on negative arguments. Write $u=x-k$. For $0\le v\le1$ with $v\le u+z$ one has

```math
kD_z(1)+D_z(v)\le z.
\tag{3}
```

Indeed add $k$ copies of the full residue set and one through $v$. Lower the latter threshold by $o(N)$ if needed so that the total is strictly below the integer target plus the modulus. This costs $o(N)$ residues and the sumset omits the target by padding. A strict violation of (3) forces a bounded stabilizer index by Kneser, since the excess in unnormalized counts is at most $k$ times the stabilizer size. Reduction gives a bounded quotient in which even $k$ copies of the full support miss the target, excluded above. The same reasoning with just the $k$ full sets gives $kD_z(1)\le z$.

Take $b$ the last element at or below $N/2$, so $1/4\le b\le1/2$ by taking multiples. Put $y=1-b$, $p_0=f(b)$ and $w_0=f(y)$. The first window gives

```math
w_0\ge\rho-b/k>r-b/k>0.
\tag{4}
```

If the prefix through $y$ has gcd $g$ not dividing $t$, then

```math
Q\le g<\frac{y}{r-b/k}\le\frac{kQ}{2k-Q}
\le\frac{k(k+3)}{k-3}<2(k+3).
```

In fact $g<2Q$ since $2Q<3k$. Its normalized hole count in units of $g$ satisfies $y-gw_0<b(Q/k-1)\le3/(2k)<1/4$. All larger multiples than the prefix cutoff are therefore present. Thus $k-1$ members cannot reach the target residue modulo $g$, since the remaining multiple would be at least $N-o(N)$. Quotient by the period of that sumset. Its index $d$ is at most $g$, so the projected support has at most three elements by Kneser and $g<3(k-1)+2$. Three elements require $d\ge 2k$, hence $g=d$ as $g<4k$. The multiples are then dense through $N$ with $\lambda<1/4$. Section 3 rules out both two and three classes, and one class is impossible by density. This proves $w_0\le\phi(y)$.

Let $b'$ be the next element after $b$. It exists through $N$ since $a+b$ is available. Apply (3) with $z=b'$ and $v=1-b'$. At the finite level $b'>1/2$ and all elements through $1-b'$ are at or below $b$, even when the limiting endpoints coalesce. Hence

```math
a+b\ge b'\ge\max(1/2,kr-(k-1)p_0).
```

If the prefix through $b$ has positive mass and gcd not dividing $t$, then $q p_0\le b-a\le 2b-kr+(k-1)p_0$. Consequently

```math
p_0\le P=\max\left(\phi(b),\frac{2b-kr}{q-k+1}\right),\qquad
b'\ge H=\max(1/2,kr-(k-1)P).
\tag{5}
```

## 5. Certifying the remaining inequalities

Define

```math
U(z)=\max\big(\phi(z),(z+b-H)/q\big),\qquad
T=\max(0,u+b-H),\qquad L=\max(0,1-2b-u).
```

We have $f(z)\le U(z)$ since $a\ge H-b$, and also $f(u)\le T$ by interval capacity. To bound $w_0-p_0$, use either

```math
V=\max(0,y-H)
\quad\text{or}\quad
V=\max(0,m-H,y-m),\qquad m=(x-i b)/j
```

for integers $i\ge0$, $j\ge3$. Indeed the intervening points lie from $b'$ to $y$ and no $j$ of them, allowing repetitions, can sum to the target minus $i$ copies of $b$. The second bound follows by the repeated-sum endpoint inequality [ChanTinPing, Lemma 4.4, equation (4.7)](https://github.com/ChanTinPing/Erdos-361/blob/a38a1eef97dee85f04db2d99a90a4cf3857c71c7/paper/main.pdf). When the adjusted target is nonpositive the interval bound suffices. Hence either $W=\phi(y)$ or $W=P+V$ bounds $w_0$.

We claim that

```math
k\rho\le b+(k-1)W+Z
\tag{6}
```

for **each** of the following choices:

```math
Z=W,\quad U(u)+V,\quad U(u)+L,\quad U(1-2b)+L,\quad T+V,\quad T+L.
```

The first is (4). For the rest apply (3) with $z=b$ and $v=\min(y,b+u)$. We need to bound $w_0-D_b(v)$. Since $b\le v\le y$, the loss $f(y)-f(v)$ is bounded by both $V$ and $L$. The other term $f(v-b)$ is bounded by all of $U(u),T,U(1-2b)$. This proves (6).

Finally, [`gaps.py`](gaps.py) certifies over the full range that at least one choice has

```math
b+(k-1)W+Z\le kr,
```

contradicting $\rho>r$. Here is why this is a finite rational proof. For each $k,q$ split $[k,k+1]$ at $(k+1)(q-1)/q$. On each part $r$ is affine: for $q=k+2$ the constant $1/q$ takes over from the decreasing line there, and for $q=k+3$ it is the crossing of the two lines of $B$. Take the product with $[1/4,1/2]$ for $b$. On each such rectangle $P,\phi(y),V,U(u),U(1-2b),T,L$ are convex and $H$ is concave as functions of $(x,b)$, by the affine supremum defining $\phi$ and the signs in (5). Thus each proposed upper bound minus $kr$ is convex. The function `cover` either finds **one common choice** passing at all four corners, sufficient by convexity, or bisects the rectangle and proves both halves. The endpoint shifts tested are a finite menu. Failure to find a certificate within the recursion bound would fail the check. With the supplied constants it succeeds on 117 terminal rectangles. This finishes the proof.
