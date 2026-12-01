# Visits to a dyadic interval and packing of delayed mergers

**Partial theorem.** Uniformly over all starting integers $m\ge2$ and $X\ge2$, the full divisor-sum orbit $O(m)$ visits $[X,2X]$ at most $O(X^{1/6}(\log(2X))^2)$ times. Consequently the large family in the [entry-time theorem](longer-entry-times.md) can be taken to have size $X^{5/6-o(1)}$. For each of its starts, none of the points through step $h$ lies anywhere on any other member's full orbit. This is a finite-delay assertion for the original coalescence problem.

## Reducing to square roots with two prime factors

The orbit is strictly increasing. Even terms at least multiply by $3/2$ at the next step, so at most $O(1)$ of them lie in $[X,2X]$. Odd nonsquares have even successors. At most one step leaves the interval through its upper endpoint, giving $O(1)$ odd nonsquares in the interval too. The same reasoning counts $O(1)$ odd squares followed by a nonsquare, since their successors are odd. It suffices to count odd squares $n=b^2$ with square successor.

Let $H=(2X)^{1/6}$. If $n$ has a prime divisor $p\le H$, then $\sigma(n)-n\ge n/p\ge X/H$. The corresponding step intervals with both endpoints in $[X,2X]$ have disjoint interiors, so there are $O(H)$ such steps, including a possible final step that exits. When $b$ has at least three prime factors counted with multiplicity it has such a divisor.

If $b=p$ is prime, $\sigma(n)=p^2+p+1$ lies strictly between successive squares. For $b=p^2$ with $p$ an odd prime, the square root candidates bracketing $\sigma(p^4)$ are the consecutive integers $p^2+(p-1)/2$ and $p^2+(p+1)/2$. Four times their squared differences from $\sigma(p^4)$ are respectively $-7p^2-6p-3$ and $(p-3)(p+1)$. Only $p=3$ gives equality. The remaining square roots have the form $b=pq$ with distinct primes $H\lt p\lt q$.

## Two values of the quadratic with the same squarefree part

Write $F(t)=t^2+t+1$. For $\sigma((pq)^2)=F(p)F(q)$ to be a square there must be a squarefree $d$ and positive integers $u,v$ with $F(p)=du^2$ and $F(q)=dv^2$. In fact $d\ge2$, since $F(t)$ lies strictly between successive squares for $t\ge1$.

For each $t$ with $F(t)=dz^2$, put $\alpha_t=2t+1+2z\sqrt d$. This algebraic integer has norm $-3$ and is comparable in size to $t$ with absolute constants. For two such values $s\lt t$, the quotient $R=\alpha_t/\alpha_s$ exceeds 1, has norm 1, and has the form $(a+b\sqrt d)/3$ with integers $a,b$. Conjugating gives $1/R$, so $R-1/R=2b\sqrt d/3$. In particular $b\ge1$. The ratios between successive values are bounded below by an absolute constant greater than 1. Thus for each $d$ there are $O(\log(2X))$ possible arguments up to $2X$. Also $\sqrt d\ll q/p$ for the pair under consideration.

Take $p\in[P,2P)$ in a dyadic partition starting at $H$. Since $pq\le\sqrt{2X}$, we have $d\ll X/P^4$ and hence $u\gg P^3/\sqrt X$. Write $Z=\max(1,cP^3/\sqrt X)$ with a sufficiently small absolute $c$, and split at $U=P^{2/3}$.

For $Z\le u\le U$, the congruence $F(p)\equiv0\pmod{u^2}$ occupies at most $2^{\omega(u)}$ residue classes. Indeed there are no roots modulo 2 or 9, and at primes above 3 each root is simple since the discriminant is $-3$. Lifting and the Chinese remainder theorem give the bound. Since $2^{\omega(u)}\le\tau(u)$ and $\sum_{u\le t}\tau(u)\ll t\log(2t)$ by counting divisor pairs, partial summation yields

```math
\sum_{Z\le u\le U}2^{\omega(u)}(P/u^2+1)
    \ll (P/Z+P^{2/3})\log(2X).
```

For $u>U$ we instead have $d=F(p)/u^2\ll P^{2/3}$. The ratio bound gives at most $O(P^{2/3}\log(2X))$ choices of $p$ in this case. Each admissible $p$ determines $d$ and has at most $O(\log(2X))$ possible partners $q$. Dropping the requirement that the arguments be primes only enlarges these upper bounds.

Finally, $P/Z\ll\sqrt X/P^2$ and $P\le (2X)^{1/4}$. Summed over the dyadic $P$, the decreasing geometric series of $\sqrt X/P^2$ and the increasing geometric series of $P^{2/3}$ are both $O(X^{1/6})$. This bounds all exceptional pairs by $O(X^{1/6}(\log(2X))^2)$ and proves the orbit estimate.

## Consequence for entry into other orbits

Summing the dyadic bound gives $\lvert O(m)\cap[2,Y]\rvert\ll Y^{1/6}(\log(2Y))^2$. In the [longer entry-time proof](longer-entry-times.md), each good endpoint admits $X^{o(1)}$ histories and $Y=X^{1+o(1)}$. Thus at most $X^{1/6+o(1)}$ good starts can hit any one prescribed orbit by step $h$. The conflict graph on good starts consequently has at most $X^{7/6+o(1)}$ edges. The same independent-set bound now yields the asserted family of size $X^{5/6-o(1)}$. Subsequent meetings of these trajectories remain possible.
