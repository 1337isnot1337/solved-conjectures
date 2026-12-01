# An old path reaching a typical even square has a long final run of multiples of four

Write $h(n)=n+\tau(n)$. Call an arrival at $s^2$ old if the path started strictly below $(s-1)^2$. For a particular such path ending at an even square, let $R$ count the edges in its final uninterrupted segment of multiples of four. Thus $R=0$ if the last edge enters the square directly from outside that residue class. This is the age condition in Li's propagated square frontier, expressed through the earliest possible ancestor. [Li, Definitions 5.1 and 5.7 and Proposition 12.3](https://arxiv.org/abs/2606.17926)

**Theorem.** Fix $0<\delta<1$. Uniformly for $Y^\delta\le H\le Y/4$, apart from $O(H+1)$ even roots $Y<s\le2Y$, every old arrival at $s^2$ has

```math
 R\gg_\delta H/(\log Y)^B,\qquad
 B=\min_{q>1}\frac{2^q-1}{q-1}.
```

The exceptional set depends only on the roots and $H$. With $H=Y/\log\log Y$, the bound applies at a density-one set of even roots. In particular, for any fixed number of steps $r$ and any $\epsilon>0$, at most $O_{r,\epsilon}(Y^\epsilon)$ even roots in this dyadic interval admit an old arrival with $R\le r$.

**Entry sources.** An edge into a multiple of four from a different residue class starts either at an odd square or at twice an odd square. In the odd case the divisor count must be odd. In the even case write the source as $2u$ with $u$ odd. The exact identity $h(2u)=2h(u)$ shows the target is a multiple of four precisely when $\tau(u)$ is odd. This is Szczupak's modulo-four observation. [Szczupak, §1](https://doi.org/10.5281/zenodo.22757690)

**Spacing.** Discard roots $s$ for which $1\le s^2-2u^2\le2H$ for some positive integer $u$. There are $O(H+1)$ such roots. Indeed $s/\sqrt2-u$ belongs to an interval of length $O(H/Y)$. The fractional parts $s/\sqrt2$ for $Y<s\le2Y$ have pairwise circular separation $\gg1/Y$. For a positive difference $a\le Y$ and the nearest integer $b$ to $a/\sqrt2$, rationalizing with the nonzero integer $a^2-2b^2$ gives this lower bound. Counting separated points proves the estimate. Odd squares are automatically absent in the same interval below $s^2$, since the previous square has distance $2s-1$.

For a remaining root, the divisor bound gives $\max_{n\le4Y^2}\tau(n)<H/4$ for all sufficiently large $Y$. The first multiple of four in the terminal segment lies below $s^2-3H/2$. If it is the path's start, this follows from the age condition. Otherwise the preceding vertex is an entry source, lies below $s^2-2H$, and its step is smaller than $H/4$. On this terminal segment let $a$ be the first vertex at or above $s^2-H$. It is below $s^2-3H/4$. The [uniform orbit passage bound](orbit-passage.md) from $a$ across $\lfloor H/2\rfloor$ takes $\gg_\delta H/(\log Y)^B$ steps, all before or at the terminal arrival. Its length hypothesis holds with any sufficiently small fixed exponent, for instance $\delta/3$ since $a\asymp Y^2$. This proves the theorem. For fixed $r$ take $H=Y^\delta$ with $0<\delta<\min(1,\epsilon)$.

## What the short arrivals would require

If an old arrival has $R\le r$ for fixed $r$ at a sufficiently large even root, the last edge entering the class of multiples of four must start at $2u^2$ for odd $u$. The entire distance from that source is at most $(r+1)\max_{n\le s^2}\tau(n)=s^{o(1)}$. This excludes the previous odd square and also excludes a terminal segment that began at the old start. In the case $R=0$ the required equation is exactly

```math
 s^2-2u^2=2\tau(u^2).
```

For even $s$, reduction of $2(s/2)^2=u^2+\tau(u^2)$ modulo 8 forces $\tau(u^2)\equiv1$ or $7\pmod8$. In particular $u$ cannot be prime. The indefinitely long multiple-of-four runs allowed by the theorem are a separate way an old trajectory could reach the even square.

## Check of the age distinction

For even roots $4096<s\le8192$, 1429 of the 2048 squares had a direct predecessor, and none had an ancestor strictly below $(s-1)^2$. For odd roots in the same range the corresponding counts were 1268 and 325. These counts concern all ancestors of each square. They can be reproduced by initializing $a(n)=n$, scanning $n\le8192^2$ in increasing order, and updating $a(h(n))$ to the smaller of its previous value and $a(n)$ whenever $h(n)$ is in range. Count direct edges to each square separately. Exhaustive forward trajectories from every possible ancestor agreed with this recurrence on both quantities for the first 40 roots. Prior work also computed earliest ancestors through $10^9$ and measured the rarity of even-square visits on the orbit of 1. [Earlier census and method](https://research.muzz.in/n-plus-tau/)

## An exact reduction to even starts and one recurrence condition

The full conjecture holds if and only if all pairs of even starts coalesce and the orbit of 2 visits multiples of four infinitely often. Under the even-pair hypothesis there are only two possibilities: one component, or exactly two components whose tails are an odd path and its double. This uses the doubling identity above. A related earlier reduction asks whether every odd seed without a same-parity predecessor reaches a square and whether every even seed of this type joins a smaller even seed. [Earlier seed reduction](https://github.com/lefttosolve2/open-math-agents/pull/116318)

Indeed, doubling gives a bijection between components with an eventually odd path and components with an eventually $2\pmod4$ path. On an odd tail the identity intertwines the forward steps. Conversely, halving a tail in the second class gives an odd path. Choosing a later tail in either construction gives the same component, and the two types are disjoint. A path visiting multiples of four only finitely often must eventually have one of these two types. After its last such visit, entry into $2\pmod4$ prevents any return to odd until a multiple of four has been visited. In a connected graph neither type is possible, since its paired component would be distinct. This proves necessity of the recurrence condition.

Suppose now that all even starts share a component $C$. Every other component consists entirely of odd values; its doubled path lies in $C$ and stays $2\pmod4$. Two such odd components would have merging doubles, so the originals would merge as well. Thus there is at most one other component. If the orbit of 2 visits multiples of four infinitely often it cannot share a tail with those doubles, so no other component exists. Conversely, if the recurrence condition fails, the orbit of 2 cannot eventually be odd: its odd tail's double is an even start in $C$ with disjoint tail. It must then eventually stay $2\pmod4$. Its halved tail gives the second component.

**Remaining gap.** The spacing bound limits short final runs. No upper bound on the length of an arbitrary multiple-of-four run is proved, and the exceptional square levels may still be infinite.
