# Fewer visits to a dyadic interval on any one orbit

**Partial theorem.** Every orbit of $\sigma$, uniformly in its starting integer at least 2, visits $[X,2X]$ at most
```math
O\!\left(X^{1/7}\log(2X)\right)
```
times. Consequently one can choose $X^{6/7-o(1)}$ starts in $[X/2,X]$ whose orbits through the growing delay in the [entry-time theorem](longer-entry-times.md) each avoid all the other chosen full orbits. The previous [two-prime counting argument](orbit-packing.md) gave exponents $1/6$ and $5/6$, respectively. Here we bound the length of a run of consecutive odd squares.

Put $H=10(2X)^{1/7}$ and call an odd square $b^2$ rough if every prime divisor of $b$ exceeds $H$. We work with sufficiently large $X$ throughout. Strict increase gives $O(1)$ even terms in the interval, since each is followed by an increase by a factor at least $3/2$. There are $O(1)$ odd nonsquares, since each has an even successor, with at most one exit from the interval. Each remaining term with a prime divisor $p\le H$ increases by at least $X/H$, since $n/p$ is a proper divisor. The interiors of these step intervals are disjoint, hence such terms number $O(H)$ including any final exit. It remains to bound each of the $O(H+1)$ runs of rough odd squares by $O(\log(2X))$ terms.

The roots $b$ in a run have at most three prime factors with multiplicity, as $H^4>\sqrt{2X}$. In a root with exactly three factors each prime is at most
```math
W=\sqrt{2X}/H^2=10^{-7/2}H^{3/2}.
```
Write $F(t)=t^2+t+1$. If both a root $b$ and the next root $c$ have exactly three factors, then for each prime $p$ occurring just once in $b$, the factor $F(p)$ of $c^2$ has exactly two prime factors with multiplicity. Indeed $F(p)>H^2>W$, so it cannot be a single prime, and $F(p)\le F(W)\lt H^3$, so it cannot contain three. These two primes are distinct because $F(p)$ lies strictly between consecutive squares.

A pure prime-power root $b=p^e$ with $1\le e\le3$ terminates the run. To verify this uniformly for large $p$, the square roots of $\sigma(p^{2e})$ for $e=1,2,3$ respectively are
```math
p+1/2+O(1/p),\quad
p^2+p/2+3/8+O(1/p),\quad
p^3+p^2/2+3p/8+5/16+O(1/p).
```
These follow by squaring the polynomials shown. Their distances from the nearest integer before the error term are at least $1/16$ for odd $p$.

## A root with two factors cannot return to three

Let $b=pq$ with primes $H\lt p\lt q$ and suppose $\sigma(b^2)=c^2$ is another rough square in the interval. There are a squarefree integer $d>1$ and integers $v>u\ge1$ such that
```math
F(p)=du^2,\qquad F(q)=dv^2,\qquad c=duv .
```
Define $J=(2q+1)u-(2p+1)v$. Difference of squares gives
```math
0\lt J=\frac{3(v^2-u^2)}{(2q+1)u+(2p+1)v}
   \lt \frac{3v}{2(2p+1)} .
```
If $u>1$ and $c$ has three factors then $d,u,v$ must each be primes in $(H,W]$. But $p+1>u\sqrt d$ and the positive integer $J$ gives $v>2(2p+1)/3$. These imply $v>W$, a contradiction.

If $u=1$, then $v\mid J^2+3$ because $J\equiv2q+1\pmod v$ and $(2q+1)^2+3=4dv^2$. The preceding bound on $J$ shows
```math
v\le J^2+3\lt \frac{9v^2}{4(2p+1)^2}+3 .
```
As $v>2(2p+1)/3>6$, it follows that $v>2(2p+1)^2/9$. If $c$ had three factors, $d=F(p)>W$ would have at least two prime factors and $v$ would be a single prime at most $W$. This contradicts the quadratic lower bound. Thus the run can never move from a two-factor root to a three-factor root.

In a transition from $pq$ to another two-factor root, $d>1$ and $v>1$ force $u=1$ and $d,v$ both prime. Both are greater than $2p$ for large $X$ by $d=F(p)$ and the quadratic bound. The least prime thus more than doubles on every such step. There are $O(\log(2X))$ terms after the first two-factor root, also allowing a terminating pure power.

## Three-factor roots and the spread of their primes

Suppose first that $b=p_1p_2p_3$ with distinct primes and that $c$ also has three prime factors. Each $F(p_i)$ is a distinct product of two different primes of $c$. This requires three different primes of $c$, and all three possible pairs occur. Thus a squarefree three-factor root cannot move to a repeated three-factor root. Taking the ratio of the largest product to the smallest cancels the middle prime of $c$. Hence
```math
\log\frac{P_{\max}(c)}{P_{\min}(c)}
=\log\frac{F(P_{\max}(b))}{F(P_{\min}(b))}
\ge\frac32\log\frac{P_{\max}(b)}{P_{\min}(b)}.
```
Indeed $tF'(t)/F(t)\ge3/2$ for $t\ge3$. Here $P_{\max}$ and $P_{\min}$ denote the largest and smallest prime factors.

The remaining nonterminal three-factor roots are $b=p^2q$ for distinct odd primes. For a transition to $c=r^2s$ with $r\ne s$, the two distinct prime factors of $F(q)$ must be $r,s$, so
```math
F(q)=rs,\qquad \sigma(p^4)=r^3s,\qquad
|\log(r/s)|=4\left|\log\big(\sigma(p^4)^{1/4}\big)-\log\big(F(q)^{1/2}\big)\right|.
```
The two arguments of these logarithms lie in $[p,p+1]$ and $[q,q+1]$ respectively, by expansion of the corresponding powers. Write $a=\min(p,q)$, $b'=\max(p,q)\ge a+2$. The absolute difference of logarithms is at least $\log(b'/a)-\log(1+1/a)$. For large $a$, $\log(1+1/a)/\log(1+2/a)\le5/8$, so each repeated-to-repeated transition also multiplies the logarithmic prime spread by at least $3/2$.

Any positive spread starts at least $1/(2\sqrt{2X})$, since distinct integer primes through $\sqrt{2X}$ differ by at least 1. It is at most $\log(2X)$. Each stretch of either of the two three-factor types therefore has $O(\log(2X))$ terms. Within a run the repeated type can precede the squarefree type, and both can precede the two-factor type. The reverse transitions were excluded above. A pure power can occur only at the end. This proves the run bound and the claimed visit bound.

For the packing conclusion, summing over dyadic intervals gives $O(Y^{1/7}\log(2Y))$ possible target points through height $Y$ on a prescribed orbit. At $Y=X^{1+o(1)}$ each admits $X^{o(1)}$ good histories by the entry-time bound. The conflict graph from the [packing proof](orbit-packing.md) therefore has $O(X^{8/7+o(1)})$ edges on a positive proportion of $X$ starts, giving the claimed independent set. Eventual meetings after the stated delay remain possible.
