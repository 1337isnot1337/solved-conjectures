# Frames that pass all colours

Use the [seven-point frame](README.md) on 37 ordinary points. For a given matching, contract the ten triples and leave the root as a singleton. We must exclude connected components disjoint from the seven-set $Y$. Such a component has $j$ triples for some $1\le j\le10$ and contains the root exactly for odd $j$. For $j=1$ it gives a member of $H$. For $j=2$ it gives an ordinary six-set closed by the matching. Conversely either kind of closed set disjoint from $Y$ made of whole blocks forces a failure.

Call the frame **short-free** when neither event occurs for any colour. We first bound the probability of this event from below. We then bound the expected number of longer missed components on short-free frames from above. Their difference bounds the probability $P$ of passing, by the union bound.

## Short components

Write $J$ for the distinct ordinary closed six-sets. They have $L=37\binom{18}3=30192$ labels. For $S\in J$ let $u(S)$ count its unordered splits into two triples outside $H$. Put

```math
D'=L-\lvert J\rvert,\qquad X=10L-\sum_{S\in J}u(S),\qquad I=79m-9990 .
```

The symbol $D'$ here concerns six-sets, independently of the endpoint correction in the square.

* A triple in $H$ with $f$ labels belongs to $31+f$ labelled six-sets via three crossing edges, and to $16(3-f)$ via an internal edge. There are three colours with the root mate in the triple. Of the other 34, exactly $3-f$ have an internal edge, then a choice of 16 remaining ordinary edges completes the six-set. Summation gives $I$ incidences.
* Each excess label is accounted for by at least one pair of labels, hence by an ordinary alternating six-cycle. There are at most five such cycles per unordered pair of colours, since at least four vertices are on the root cycle. Thus $0\le D'\le3330$.
* If $a$ members of $H$ lie in $S$, they spoil between $a/2$ and $a$ splits. A six-set with $t$ labels has $t\le5$ since it uses $3t$ of its 15 edges. When $t\ge2$ it contains at most $15-3t\le9$ forbidden triples. Each such triple needs an internal edge whose colour has its root mate in $S$, unavailable among the $3t$ edges. Each edge determines a unique third point as the root mate. Erasing excess six-set labels therefore loses at most $9D'$ incidences and retains at least $I/5$ incidences.

Consequently

```math
10D'+\max\{\lceil I/10\rceil,\lceil(I-9D')/2\rceil\}
\le X\le 10D'+I.
```

The [driver](short.cpp) covers every integer $X$ from $\lceil I/2\rceil$ through $33300+I$ in contiguous intervals. In an interval ending at $b$ it allows all $D'$ from zero through

```math
\min\{3330,\lfloor(b-\lceil I/10\rceil)/10\rfloor,\lfloor(2b-I)/11\rfloor\}.
```

For each box the lower endpoint of the [pinned forest sieve](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/forest/forest_bounds.hpp) with seven reserved points is a lower bound on short-free probability. Take the smallest such value at each $m$ to get $B_m$.

### Application of the forest sieve

We specify the inputs and why this change of order and reservation works. We use the [forest inequalities](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/forest-sieve.md), [edge-type bounds](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/forest-edge-types.md), [grouped regional bounds](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/grouped-socket-regions.md) and [rooted avoidance recurrence](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/avoidance.cpp) as prior results.

In a region of $q$ points retaining the seven-set there are $t_q=(q-7)/3$ ordinary triple slots. The probability of seeing $h$ specified disjoint triples as blocks is

```math
p_h(q)=\prod_{i=0}^{h-1}\frac{t_q-i}{\binom{q-3i}3}.
```

After planting them, the remainder is uniform with the seven-set still reserved. These are exactly the factors in the reserved versions of both recurrences. In particular $p_1$ and $p_2$ below mean $p_1(37)$ and $p_2(37)$. All counting bounds for the families $H,J$ on a fixed region precede the choice of its blocks and are unchanged by reserving seven points.

First compute the two-sided probability bounds for avoiding $H$ as a function of the regional size and distinct count, taking the full global range $222\le m\le666$. They use the alternating sums of sets of disjoint forbidden blocks. At depth $i$, planting the next triple has factor $p_1(q)/(i+1)$, the divisor removing the orders of the selected triples. The recurrence uses bounds for the mean number of remaining forbidden triples, checking the affine bounds on every feasible child count. Odd and even truncations through the available slots give lower and upper bounds. The arithmetic here is directed in units of $10^{-8}$.

On a partition avoiding $H$, join two exterior blocks if their union lies in $J$. Fix a total edge order. Omit edge sets containing a cycle with its largest edge removed. If the graph is nonempty, toggling its largest edge preserves admissibility, so the alternating count through any odd degree is nonpositive. On an empty graph it is one. Admissible edge sets are forests. For a forest of separate edges, inserting a new edge uses $p_2(q)/(i+1)$ at depth $i$, weighted by $u(S)$ for its six-set. For larger trees the sieve bounds ordered paths of length two, extends them by leaves and accounts for the possible component sizes through five edges. The refinements for triangles and four-vertex trees use three internal-edge colours of a clean triple, at most $37-6=31$ transversal neighbours and at most $\lfloor(q-4)/2\rfloor$ candidates per internal-edge colour. On extending a planted three-vertex path the region at its attachment point has $q=31$, so the latter bound is 13. A previously used internal-edge colour loses its entire group. These are the substitutions in the cited edge-type inequalities.

The grouped bounds split the ordinary matching edges by membership of the root mate in the region. Regional affine coefficients from [the price file](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/forest/socket-region-prices.txt) are rechecked at order 37 on every relevant matching profile. The global cycle census is recomputed for 38 vertices. The number of ordered pairs of closing colours on the same ordinary six-set summed over six-sets lies between $2D'$ and $5D'$. The corresponding count of ordered pairs for rooted triples lies between $2(666-m)$ and $3(666-m)$. These give the ranges in the cycle estimates.

The driver reuses regional bounds for batches of at most ten successive $m$ values. In a batch $[a,b]$ use $0\le D'\le3330$ and $\lceil I(a)/10\rceil\le X-10D'\le I(b)$. The model for small $X$ only needs the range through $\lceil I(b)/2\rceil+9600$ and uses interval width at most 64. The full model covers the rest with width at most 192. Both models include every child region needed for their boxes. The sieve uses 48 bins for subdivision counts, takes the best lower bound from odd degrees 1, 3 and 5, and rounds outwards in units of $10^{-12}$.

## Longer components

Fix $3\le j\le10$. Consider occurrences of a colour and one of its connected components consisting of $j$ exterior triples, together with the root precisely for odd $j$. Count each such occurrence with the probability of its frame. Let $h$ be the number of forbidden blocks among the $j$. Let $q=37-3j$ and let $v$ count members of $H$ in the remaining region $Q$ of size $q$. Let $y$ count forbidden exterior blocks in $Q$.

Condition on the component, its triples, colour and underlying vertices. The remaining frame on $Q$ is uniform, since the component event imposes no conditions on its subdivision. If $U_q(v)$ is the upper bound for rooted avoidance already computed, the conditional chance of being short-free is at most $[h=0]U_q(v)$. We allow all possible two-block obstructions here. The only information about the remaining subdivision needed for the estimate is

```math
\mu=\mathbb E y=p_1(q)v,\qquad
\mathbb E[y(y-1)]=p_2(q)R ,
```

where $R$ counts ordered disjoint pairs of forbidden triples in $Q$.

### Regional counts

The labelled triples form a design of point degree 54 and pair degree three. For a fixed pair, one label arises from its own edge colour and one from each colour matching a point of the pair to the root. For $z'=37-q$, let $B$ count labels on triples inside $Q$ and put $b=666-54z'+3\binom{z'}2$. Inclusion-exclusion gives $B=b$ minus the number of labels wholly outside $Q$. Also $B$ is the number of internal matching edges summed over colours with root mate in $Q$. In each of these $q$ colours the number of such edges is between $\max(0,q-19)$ and $\lfloor(q-1)/2\rfloor$. In each remaining colour it is between $\max(0,q-18)$ and $\lfloor q/2\rfloor$. Thus $B$ lies in $[l,u]$ with

```math
\begin{aligned}
l&=\max\{0,q\max(0,q-19),\binom q2-z'\lfloor q/2\rfloor,b-z'\lfloor(z'-1)/2\rfloor\},
\\ u&=\min\{q\lfloor(q-1)/2\rfloor,b,\binom q2-z'\max(0,q-18)\}.
\end{aligned}
```

Count the missing labels as well as the included ones. Since each triple has at most three labels and at most $666-m$ excess labels can occur inside $Q$, we use

```math
\max\{0,\lceil l/3\rceil,l-666+m,m-54z'\}\le v
\le\min\{\binom q3,u,m-\lceil(666-u)/3\rceil\}.
```

Let $d_i,g_e$ be the point and pair degrees of the **distinct** triples in $Q$, and $G=\sum_e g_e^2$. At least $l$ pairs occur, since each of the $B$ labels uses three pairs and a pair has at most three labels. Thus $G\le\min(9v,12v-3l)$ by $g^2\le4g-3$ for $1\le g\le3$.

The point-pair incidence matrix $M$ satisfies $Mg=2d$ and $MM^\mathsf T=(q-2)I+\mathbf1\mathbf1^\mathsf T$. Splitting off the constant part of $g$ gives $4\sum d_i^2\le(q-2)G+18v^2/(q-1)$. By inclusion-exclusion,

```math
R=v(v-1)-\sum_i d_i^2+G
\ge R_0=\max\left(0,v(v-1)-\frac{9v^2}{2(q-1)}
-\frac{q-6}4\min(9v,12v-3l)\right).
```

### A joint moment bound

For each $j$ the [certificate](long_components.py) gives rational numbers $a,b,c,d,e$ with $e\ge0$. Use the smallest $K_j$ rounded upward to a multiple of $10^{-12}$ for which

```math
[h=0]U_q(v)
\le K_j+ah+b\mu+ch(h-1)+2dh\mu+e\,p_2(q)R_0
```

holds for every $0\le h\le j$ and every allowed $v$ with a feasible rooted avoidance interval. This is a finite maximum. By the preceding inequalities we may replace the right side in summation by the conditional mean of

```math
K_j+ah+by+ch(h-1)+2dhy+ey(y-1).
```

We now sum this polynomial exactly up to a bound on the common counts of ordered pairs of forbidden triples. The same pair counts occur for all eight component sizes.

### Counting planted triples

Plant $s=0,1,2$ ordered disjoint members of $H$ as exterior blocks. The probability of this is $p_s(37)$, with $p_0=1$. For the currently counted colour record the matching edges between and within the $s$ blocks and the root. We use the [matching signatures](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/marked_components.py) and [connected matching recurrence](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/one-extra/piece-moments/check.py) of the pinned project.

Join the planted blocks and root according to these edges. Each resulting group has some number of unmatched ends. If there are $g$ ends in total and $u$ unplanted points, the number of residual matchings with that exact exposed pattern is

```math
F(g,u)=(u)_g (u-g-1)!! ,
```

zero unless $u\ge g$ and $u-g$ is even. Here $(u)_g$ is a falling factorial and $(-1)!!=1$. The ends must match injectively to the unplanted points. Uniformly placing the unplanted points of the fixed matching in the free slots gives the uniform distribution on these completions by permutation symmetry.

For a signature $\sigma$, let $A_\sigma(j,i)$ be the conditional expected number of missed connected components of size $j$ containing exactly $i$ of the planted blocks. Select whole groups, with the root selected exactly for odd $j$. Choose $j-i$ of the $10-s$ free triple slots. For the selected groups with end counts $\gamma$, use the number of connected completions on them and $j-i$ free triples. It is computed from $F$ by subtracting all proper possibilities for the component of one distinguished group, or of the first free triple if there are no groups. Each subtraction multiplies its connected count by the unrestricted completion count on the complement, with a binomial coefficient choosing the free triples. This also handles groups with no ends. Multiply the connected count by

```math
F(g-\textstyle\sum\gamma,37-3s-3(j-i))
```

for the outside, including the seven-set. Sum over the choices and divide by $F(g,37-3s)$. The unplanted signature has only the root and gives $A_\varnothing(j,0)$.

For $s=1$ let $A=(r,i)$ indicate whether the root mate is present and whether there is an internal edge. Write $F_A$ for the number of choices of a forbidden triple and a colour with these flags. Since each triple contains three root mates and three internal edges as the colour varies, summing their overlap gives

```math
F_{11}=666,\qquad F_{10}=F_{01}=3m-666,\qquad F_{00}=31m+666.
```

The constant and linear part of the polynomial summed over occurrences for a given $j$ is therefore

```math
37 K_j A_\varnothing(j,0)+p_1\sum_A F_A
\left(a A_A(j,1)+b A_A(j,0)\right).
```

For $s=2$ let $N_\sigma$ count ordered disjoint forbidden triples and a colour of signature $\sigma=(A,B,u)$, with $A=(r,i)$ and $B=(s',k)$ the two pairs of flags and $u$ the number of edges between the triples. In the code the tuple is $(0,r,s',i,u,k)$, with the leading zero the root's loop count. The quadratic contribution over all $j$ is $\sum N_\sigma Q_\sigma$, with

```math
Q_\sigma=p_2\sum_{j=3}^{10}
\left(c_j A_\sigma(j,2)+d_j A_\sigma(j,1)+e_j A_\sigma(j,0)\right).
```

The middle term counts both orders, as required for $2hy$.

### Bounding the pair sum

Use $\langle f\rangle=\sum_\sigma N_\sigma f(\sigma)$, and write $[A=00]$ etc. for indicators. We have

```math
\begin{aligned}
\langle 1\rangle&\le37m(m+8)-9m^2,
\\ \langle 37r-3\rangle&=\langle37u-9\rangle=\langle[A=01]-[A=10]\rangle=0,
\\ \langle ri\rangle&=513m-666.
\end{aligned}
```

For the first bound use the formula for $R$ at $q=37$, with $\sum d_i^2\ge9m^2/37$ and $G\le9m$, and multiply by 37. For each ordered disjoint pair the first triple contains the root mate three times, has an internal edge three times and has nine cross edges over the colours. Finally a fixed second triple $T$ of multiplicity $g(T)$ leaves $666-3\cdot54+3\cdot3-g(T)=513-g(T)$ disjoint labels for the first. Summing over $T$ gives the last identity.

Put $x=31m+666$ and $y'=3m-666$. The eight inequalities used by the certificate, in order, are

```math
\begin{aligned}
\langle [A=00]\binom u2\rangle&\le9x,&
\langle [A=00][B=11]\rangle&\le15x,
\\ \langle [A=01]u\rangle&\le54y',&
\langle [A=01]u s'\rangle&\le3y',
\\ \langle [A=01][B=01]\rangle&\le32y',&
\langle [A=10]u\rangle&\le108y',
\\ \langle [A=10]\binom u2\rangle&\le3y',&
\langle [A=10][B=01]\rangle&\le32y'.
\end{aligned}
```

Fix the first triple and colour. The numbers of ordinary images outside it are respectively 3, 1 and 2 for types 00, 01 and 10. Each image is in at most 54 forbidden triples and each pair of images is in at most three. Requiring the root mate together with the unique image for type 01 also leaves at most three. For type 00 there are only 15 ordinary matching edges left disjoint from the first triple, each yielding one possibility of type 11. For types 01 and 10 there are 16 such edges. Each belongs to at most three forbidden triples, of which the one containing the root mate cannot be of type 01. This proves all eight bounds.

The first eight prices of each certificate are nonnegative multipliers for these inequalities. Four further prices multiply the four identities, in the order displayed. All twelve are divided by $1410832200000000$. Subtract the priced left sides from $Q_\sigma$ coefficient by coefficient. Average each residual with the residual for the swapped signature since the two counts agree. Bound the sum of the residuals with weights $N_\sigma$ by the largest such average or zero, whichever is larger, times the bound on $\langle1\rangle$. Add the priced right sides and the constant and linear terms. The latter terms excluding $K_j$ are affine in $m$ and the checker evaluates that part by its values at 0 and 1.

Taking the smaller of the two upper bounds, rounded up to units of $10^{-12}$, gives $L_m$. This proves $P\ge B_m-L_m$ as used in the [concluding inequality](README.md#numerical-conclusion).
